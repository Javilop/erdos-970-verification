"""Generate the Formal Conjectures definitions and all three propositions from one pin."""
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess as sp
from graph import check

ROOT = Path(__file__).resolve().parent
REV = "5f2098d5aa4410777edbbc2d49b5b8671eec7835"
DIGEST = "6a6c4c1cc6ad7c2b22bb5f83791340d33b9e06f6965a44db1b3fa29d7cc711b7"
NAMES = ["erdos_970", "erdos_970.variants.iterated_log", "erdos_970.variants.logarithmic_gain"]
LABELS = ["Quadratic", "IteratedLog", "LogarithmicGain"]


def declaration(text, start):
    matches = re.findall("^" + re.escape(start) + r".*?(?=\n\n)", text, re.M | re.S)
    check(len(matches) == 1, f"Missing or duplicate declaration {start}")
    return matches[0]


def extract(data):
    check(sha256(data).hexdigest() == DIGEST, "Catalogue digest mismatch")
    src = data.decode()
    check(re.findall(r"^theorem ([\w.]+) :", src, re.M) == NAMES, "Unexpected theorem list")
    height = declaration(src, "noncomputable def jacobsthalFunction ")
    predicate = declaration(src, "def IsJacobsthalBound ")
    target = src[:src.index("\nmodule")] + """
-- Modified for the audit. Retain two definitions and three proposition bodies.
-- Use only the Mathlib imports required to state them.
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Int.Basic

set_option autoImplicit false
namespace Erdos970

""" + predicate + "\n\n" + height + "\n\n"
    for theorem, name in zip(NAMES, LABELS):
        start = "theorem " + theorem + " :\n"
        text = declaration(src, start)
        check(text.endswith(" := by\n  sorry"), f"Unexpected layout in {theorem}")
        body = text.removeprefix(start).removesuffix(" := by\n  sorry")
        target += f"def {name} : Prop :=\n{body}\n\n"
    check("sorry" not in target and "axiom " not in target, "Unexpected placeholder or assumption")
    return target + "end Erdos970\n"


def comparison(tree, target):
    """Match the two OpenAI comparators and check that all interval conventions coincide."""
    def read(rel):
        return (tree / rel).read_text(encoding="utf-8")
    def condensed(s):
        return "".join(s.split())
    expected = condensed(declaration(target, "def IsJacobsthalBound "))
    jacob = "OAI/NumberTheory/Jacobsthal/"
    model = read(jacob + "Model.lean")
    improved = read(jacob + "Conclusions/IteratedLogModel.lean")
    signed = read("SignedIntervals.lean")
    for item in (model, signed):
        check(condensed(declaration(item, "def IsJacobsthalBound ")) == expected,
              "Interval convention changed")
    check(condensed(declaration(signed, "noncomputable def jacobsthalFunction ")) ==
          condensed(declaration(target, "noncomputable def jacobsthalFunction ")),
          "Banthia uses a different minimum")
    for title, source, tag, endpoint, goal in [
        ("Jacobsthal", model, "JacobsthalQuadratic", "QuadraticBound", "erdos_970_quadratic"),
        ("JacobsthalImproved", improved, "JacobsthalIteratedLog", "IteratedLogBound",
         "erdos_970_iterated_log"),
    ]:
        path = "ComparatorChallenges/" + title
        config = json.loads(read(path + ".json"))
        check(config["challenge_module"] == "ComparatorChallenges." + title and
              config["solution_module"] == "OAI.NumberTheory.Jacobsthal.Main" and
              config["theorem_names"] == ["OAI.Erdos970.Erdos970Final." + goal] and
              set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
              "Wrong comparator manifest " + title)
        challenge = read(path + ".lean")
        check(condensed(declaration(challenge, "def IsJacobsthalBound ")) == expected,
              "Comparator interval mismatch " + title)
        check(declaration(challenge, "def " + tag + " ") == declaration(source, "def " + tag + " "),
              "Comparator proposition mismatch " + title)
        for text in [challenge, read(jacob + "Conclusions/" + endpoint + ".lean")]:
            check(text.count("theorem " + goal + " : NumberTheoryLean.Targets." + tag + " :=") == 1,
                  "Wrong conclusion " + title)
    print("PASS both OpenAI comparator declarations and all three signed interval definitions.")


def main():
    url = ("https://raw.githubusercontent.com/google-deepmind/formal-conjectures/"
           f"{REV}/FormalConjectures/ErdosProblems/970.lean")
    data = sp.check_output(["curl", "--max-time", "120", "--retry", "4", "-fsSL", url])
    target = extract(data)
    for old, new in [(b"i < m", b"i <= m"), (b".card", b".sum"), (b"1 / 8", b"1 / 7")]:
        try:
            extract(data.replace(old, new, 1))
        except ValueError:
            continue
        raise RuntimeError("Failed catalogue mutation test")
    out = ROOT / "Target970.lean"
    if out.exists():
        check(out.read_text() == target, "Pre-existing target differs from the catalogue")
    out.write_text(target, encoding="utf-8")
    print("PASS catalogue file, both definitions, three propositions and source controls.")


if __name__ == "__main__":
    main()
