"""Fresh compilation and kernel replay of the pinned project and statement checks."""
import argparse
import concurrent.futures as cf
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import time
from graph import source, check
from inputs import ROOT, WORK, SRC, OBJ, PROJECT, LEAN, MATH, inputs, fetch, git

LOGS = WORK / "logs"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def setup(pins, packages):
    math = WORK / "mathlib"
    fetch(math, pins["mathlib"]["url"], MATH)
    deps = json.loads((math / "lake-manifest.json").read_bytes())["packages"]
    check(len(deps) == 8, "Unexpected number of mathlib dependencies")
    paths = [math]
    for p in deps:
        check(pins[p["name"]]["rev"] == p["rev"] and re.fullmatch(r"\w+", p["name"]), p["name"])
        dest = math / ".lake/packages" / p["name"]
        fetch(dest, p["url"], p["rev"])
        paths.append(dest)
    cache = WORK / "mathlibCache"
    os.environ["MATHLIB_CACHE_DIR"] = str(cache)
    modules = PROJECT["mathlib_imports"]
    targets = ["Mathlib"] if "Mathlib" in modules else modules
    for attempt in range(3):
        if sp.run(["lake", "exe", "cache", "get", *targets], cwd=math).returncode == 0:
            break
        check(attempt < 2, "mathlib cache download failed")
    if cache.exists():
        shutil.rmtree(cache)
    for folder in paths:
        check(git(folder, "status", "--porcelain", "--untracked-files=no") == "", str(folder))
    libs = [p / ".lake/build/lib/lean" for p in paths]
    for m in set(packages) | set(modules):
        if m.split(".")[0] in {"Init", "Lean", "Std"}:
            continue
        check(any((p / source(m).with_suffix(".olean")).is_file() for p in libs), "Missing " + m)
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [OBJ, *libs]))
    print("PASS mathlib dependencies", flush=True)


def compile_file(name, folder):
    cmd = ["lean", "-j1"]
    if "." not in name or name.startswith(("OAI.", "PrimeNumberTheoremAnd.")):
        cmd.append("-DautoImplicit=false")
    if name in {"Target970", "Review970"}:
        cmd.extend(["-DrelaxedAutoImplicit=false", "-DwarningAsError=true"])
    obj = OBJ / source(name).with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    proc = sp.run([*cmd, "-o", obj, source(name)], cwd=folder, stdout=sp.PIPE, stderr=sp.STDOUT,
                  text=True, encoding="utf-8")
    (LOGS / f"{name}.log").write_text(proc.stdout, encoding="utf-8")
    if proc.returncode or not obj.is_file():
        raise RuntimeError(f"Compilation failed in {name} (exit {proc.returncode})\n{proc.stdout[-18000:]}")
    check("declaration uses 'sorry'" not in proc.stdout, "Placeholder in " + name)
    return proc.stdout


def build(deps, jobs, completed=()):
    # Traverse the longest remaining dependency chains first.
    check(OBJ.is_dir(), "Missing object directory")
    rank = {name: 0 for name in deps}
    for name in reversed(deps):
        for dep in deps[name]:
            rank[dep] = max(rank[dep], rank[name] + 1)
    finished = set(completed)
    check(finished <= deps.keys(), "Unexpected prebuilt modules")
    check(all((OBJ / source(m).with_suffix(".olean")).is_file() for m in finished),
          "Missing first-stage object")
    pending = set(deps) - finished
    running = {}
    start = time.monotonic()
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            ready = [n for n in pending if deps[n] <= finished]
            for name in sorted(ready, key=lambda n: (-rank[n], n))[:jobs - len(running)]:
                pending.remove(name)
                job = pool.submit(compile_file, name, SRC)
                running[job] = name
            check(running, "No buildable module")
            for job in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
                name = running.pop(job)
                job.result()
                finished.add(name)
                print(f"{len(finished):4}/{len(deps)}  {time.monotonic()-start:6.1f}s  {name}", flush=True)
    check(finished == set(deps), "Incomplete build")
    check(not (OBJ / "ComparatorChallenges").exists(), "Imported a comparator stub")
    print("PASS source compilation", len(finished), "modules", flush=True)


def audit(text, expected):
    found = {}
    pattern = r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    for name, body in re.findall(pattern, text):
        check(name not in found, "Repeated axiom report for " + name)
        found[name] = {a.strip() for a in body.split(",") if a.strip()}
    check(found.keys() == set(expected), f"Unexpected reports {found.keys() ^ set(expected)}")
    for name, axioms in found.items():
        check(axioms <= STANDARD, f"{name} uses {axioms}")
        if name.startswith(("OAI.", "LogGain.", "Erdos970.erdos_970")):
            check(axioms == STANDARD, f"Unexpected dependencies for {name}: {axioms}")



def negative_controls(folder):
    """Compile altered signatures against the Mathlib-only target in isolation."""
    text = (ROOT / "Controls.lean.in").read_text(encoding="utf-8")
    expected = [n for n, line in enumerate(text.splitlines(), 1) if line.endswith("-- reject")]
    (folder / "Negative.lean").write_text(text, encoding="utf-8")
    result = sp.run(["lean", "-j1", "-DautoImplicit=false", "Negative.lean"], cwd=folder,
                    text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
    errors = re.findall(r"Negative\.lean:(\d+):\d+: error(?:\([^)]+\))?: (.*)", result.stdout)
    check(result.returncode == 1 and len(errors) == len(expected) == 5 and
          [int(n) for n, msg in errors if msg.lower().startswith("type mismatch")] == expected,
          "Unexpected signature diagnostics:\n" + result.stdout)
    print("PASS five altered signatures rejected as type mismatches.", flush=True)
    (folder / "Hole.lean").write_text("theorem testHole : False := by sorry\n"
                                     "#print axioms testHole\n", encoding="utf-8")
    report = sp.check_output(["lean", "-j1", "Hole.lean"], cwd=folder, text=True)
    check("'testHole' depends on axioms: [sorryAx]" in report, "Missing control report")
    try:
        audit(report, ["testHole"])
    except ValueError as exc:
        check("sorryAx" in str(exc), "Unexpected audit control failure")
    else:
        raise RuntimeError("Proof placeholder accepted")
    print("PASS a real sorryAx dependency rejected in an isolated control.", flush=True)


def check_endpoint(name):
    manifest = json.loads((ROOT / "reports.json").read_text())
    check(name in PROJECT["adapters"], name)
    report = compile_file(name, ROOT)
    print(report, flush=True)
    audit(report, manifest[name])
    for bad in ["", report.replace("propext", "sorryAx", 1)]:
        try:
            audit(bad, manifest[name])
        except ValueError:
            continue
        raise RuntimeError("Bad audit accepted for " + name)
    print("PASS", name, "reports", len(manifest[name]), "and negative controls", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, help="concurrent lean -j1 processes")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true", help="stop before building Lean")
    mode.add_argument("--finite", action="store_true",
                      help="check the ten-module elementary part and both equivalences")
    args = parser.parse_args()
    check(args.jobs > 0, "Invalid number of workers")
    os.environ.pop("LEAN_PATH", None)
    os.environ.update(LEAN_NUM_THREADS="1", MATHLIB_NO_CACHE_ON_UPDATE="1", OMP_NUM_THREADS="1")
    sp.run([sys.executable, "-B", "compare_targets.py"], cwd=ROOT, check=True)
    pins, graph, packages = inputs()
    if args.sources_only:
        print("Source and statement checks only. Lean was not run.")
        return
    version = sp.check_output(["lean", "--version"], cwd=ROOT, text=True)
    print(version)
    check("version 4.34.1," in version and LEAN in version, "Incorrect Lean toolchain")
    LOGS.mkdir()
    setup(pins, packages)
    OBJ.mkdir(exist_ok=False)
    print(compile_file("Target970", ROOT), flush=True)
    print("PASS Mathlib-only catalogue declarations compiled before proof imports.", flush=True)
    negative_controls(WORK)
    pending = list(PROJECT["finite_roots"])
    selected = set()
    while pending:
        mod = pending.pop()
        if mod not in selected:
            selected.add(mod)
            pending.extend(graph[mod])
    finite = {m: v for m, v in graph.items() if m in selected}
    check(len(finite) == 10 and {PROJECT["entry"], *PROJECT["extra"]} <= graph.keys(),
          "Unexpected source stages")
    build(finite, args.jobs)
    check_endpoint("Bridge970")
    if args.finite:
        sp.run(["leanchecker", "-v", "Bridge970"], cwd=ROOT, check=True)
        print("PASS elementary results and equivalences only. The analytic proofs were not built.")
        return
    build(graph, args.jobs, completed=finite)
    last = PROJECT["adapters"][-1]
    check_endpoint(last)
    print("Kernel replay from a fresh environment", last, flush=True)
    sp.run(["leanchecker", "--fresh", "-v", last], cwd=ROOT, check=True)
    print("PASS fresh kernel replay", last, "and all imports.", flush=True)


if __name__ == "__main__":
    main()
