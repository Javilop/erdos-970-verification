# Erdős #970 · Jacobsthal's function in Lean

**Yes, $h(k)\ll k^2$. The exact order of growth remains open.** This repository checks the specific quadratic question in [Thomas Bloom's catalogue](https://www.erdosproblems.com/970) and both stronger statements in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/970.lean).

**OpenAI** proved the quadratic and iterated-log bounds. **Rahil Banthia** subsequently proved a fixed logarithmic saving. The [October review by Erdős Problem a Day](https://erdosproblemaday.com/day/970-openai-jacobsthal-quadratic-refereed) already replayed both OpenAI proofs and transferred them to the two catalogue statements then available.

## Which interval must work?

Fix $k$. The same length $m$ must work for every positive integer $n$ with at most $k$ **distinct** prime divisors and every integer start $a$. The successful offset may depend on both $n$ and $a$. It satisfies $0\le i<m$ and $\gcd(|a+i|,n)=1$. The least such length is $h(k)$.

[Bridge970.lean](Bridge970.lean) checks that the OpenAI, Banthia and Formal Conjectures interval predicates agree by reduction. It uses OpenAI's elementary factorial bound to prove that the set of admissible lengths is nonempty for every $k$. Hence its infimum really is attained. The following characterizations include $k=0$ and length zero.

| Checked statement | Lean declaration in `Erdos970.Bridge` |
| --- | --- |
| A length $m$ works exactly when $h(k)\le m$. | `bound_iff` |
| An admissible length under a real cap exists exactly when $h(k)$ is below or equal to that cap. | `witness_iff` |
| At most $k$ primes, with one residue class per prime, can cover $1,\ldots,m$ exactly when $m<h(k)$. | `covered_iff` |
| A positive run of $m$ consecutive integers all sharing a factor with a single allowed modulus exists exactly when $m<h(k)$. | `run_iff` |
| The longest covered run has length $h(k)-1$. Both of Banthia's maximum-plus-one definitions equal $h(k)$. | `longest`, `height_eq_max`, `height_eq_run_max` |

For the covering equivalence, Banthia turns a failed signed interval into a covering and proves the equivalence of coverings with positive noncoprime runs using the Chinese remainder theorem. The bridge takes such a run starting at $s+1$ and tests the signed interval at $a=s+1$. The shift by one is essential.

The bridge also checks $h(0)=1$, $h(1)=2$, monotonicity and the elementary lower bound $2k\le h(k)$. The integers $2,\ldots,2k$ all divide $(2k)!$. The prime factors of this factorial inject into $0,\ldots,k-1$ by $p\mapsto\lfloor(p-1)/2\rfloor$. The value at zero proves why the two uniform upper bounds require $k>0$.

## Analytic conclusions

[Review970.lean](Review970.lean) supplies the original analytic proofs to the independently compiled catalogue definitions.

| Catalogue theorem in `Erdos970` | Bound and scope | Proof |
| --- | --- | --- |
| `erdos_970` | $h(k)\le C k^2$ for every $k\ge 1$ | [OpenAI](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/Jacobsthal/Conclusions/QuadraticBound.lean) |
| `erdos_970.variants.iterated_log` | $h(k)\le C k^2/(\log\log(3k))^2$ for every $k\ge 1$ | [OpenAI](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/Jacobsthal/Conclusions/IteratedLogBound.lean) |
| `erdos_970.variants.logarithmic_gain` | $h(k)=O(k^2/(\log k)^{1/8})$ as $k\to\infty$ | [Rahil Banthia](https://github.com/anotb/erdos-687-log-gain/blob/e4a0563912d95d9dcfb8d7983c67428c876a4820/lean434/GeneralKExact.lean) |

Both uniform statements have their own positive constant. The third is asymptotic. The theorem `gain_offsets` translates that estimate into actual coprime offsets for all sufficiently large $k$, uniformly in both $n$ and $a$. The theorem `strict_gain` transfers [Banthia's little-o comparison](https://github.com/anotb/erdos-687-log-gain/blob/e4a0563912d95d9dcfb8d7983c67428c876a4820/lean434/Comparison.lean) with $k^2/(\log\log k)^2$. The bridge proves $\log\log(3k)\le 2\log\log k$ eventually. Thus `strict_catalogue_gain` gives little-o of $k^2/(\log\log(3k))^2$, precisely the catalogue scale.

## Reproduce

Use Git, curl, Python 3.10 or later, network access and [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1) with Lake and leanchecker. With elan, from a clean checkout, run

```sh
elan toolchain install leanprover/lean4:v4.34.1
python3 -u verify.py --jobs 3
```

The [GitHub workflow](.github/workflows/verify.yml) runs the full check. It verifies the official Linux archive by SHA-256. A complete run needs several GB of temporary space and can take hours. Use `--jobs 1` for serial compilation. For a smaller check, run **one** of these commands in a separate clean checkout.

```sh
python3 -u verify.py --sources-only
python3 -u verify.py --finite --jobs 1
```

* `--sources-only` authenticates and compares the inputs without running Lean.
* `--finite` also builds the ten upstream modules needed for the elementary arguments, checks the two-way transfers, audits 23 declarations and replays the bridge against its imports. The analytic estimates remain outside this check.
* The default run continues through all 891 upstream modules, checks ten further declarations and runs `leanchecker --fresh -v Review970` over the entire environment. Each run uses a new `.work/` directory and retains the sources, object files and compiler logs for inspection.

[compare_targets.py](compare_targets.py) verifies the catalogue digest, retains its two definitions and puts the three exact proposition bodies in a separate Mathlib-only file. Lean compiles that file before importing any proof code. The verifier compares both OpenAI challenge declarations with their implementation headers, without importing either challenge. The [negative controls](Controls.lean.in) require Lean to detect changes to the endpoint, the prime count, the domain of $k$, the inner logarithm and the exponent $1/8$. The audit also rejects a planted proof hole, missing reports and a changed dependency. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Sources and prior verification

* [OpenAI's September 25 manuscript](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026) and family 021 of its Lean release were produced by an internal model. Both main theorems use the same survivor estimate. EPAD traced an analytic input to OpenAI's formal proof excluding Landau–Siegel zeros. The verification here uses the actual proof dependencies.
* [HJ van Veen, with Claude](https://github.com/30k30/scholia/tree/b072c89c3edac06521868e32cc15b2bc91bd8533/erdos-687) had already given the quadratic transfer. [EPAD's October 23 files](https://github.com/pw/erdosproblemaday-verification/tree/main/970/openai-jacobsthal-quadratic-refereed) include both minimum-based transfers, controls, a fresh replay and links to earlier mechanical checks. This repository checks the reverse implications too and includes the later logarithmic-gain result.
* [Banthia's release v0.2.1](https://github.com/anotb/erdos-687-log-gain/releases/tag/v0.2.1) credits his direction, OpenAI Codex, Claude Code and Gemini 4 Neon. The replay uses his original Lean 4.34.1 files. The [Palomar entry](https://data.palomar-registry.org/entries/PALOMAR-2026-12-04-000091-v1.json) records the separate port to 4.35.0-rc2.
* [inputs.py](inputs.py) checks that the OpenAI commit cited by Formal Conjectures and the one used by Banthia have identical Jacobsthal Git trees, lockfiles, Lean pins and three compatibility patches. [The manifest](sources.sha256) covers 819 OpenAI modules, all 35 modules in Banthia's Lean 4.34.1 proof, 25 PrimeNumberTheoremAnd modules, seven StrongPNT modules, five AbsorptionCutoff modules and ten supporting files. Only Mathlib and its standard dependencies use the binary cache.
* Credit for the supporting libraries goes to the PrimeNumberTheoremAnd contributors, including Arend Mellendijk for the adjustable Selberg bound, Benny Avelin and the AbsorptionCutoff contributors, and Math Inc.'s Gauss agent and the PrimeNumberTheoremAnd contributors for the StrongPNT material. All seven StrongPNT files used here come from the OpenAI compatibility patch. See [the provenance notes](https://github.com/anotb/erdos-687-palomar/blob/448df91424da4b0908348bfaa4b92a6275d7cfb0/deps/NOTICE).

Proof sources are fetched from the authors at pinned revisions. Their licenses and notices remain with them. The generated definitions and statements retain the Formal Conjectures Authors' [Apache-2.0](LICENSE-Apache-2.0) notice. This verification was prepared with OpenAI Codex.

## Verification credit

Javi Lopez coordinated this check. OpenAI Codex (GPT-6) prepared the verification files and automated tests. The original authors retain full credit for the mathematical result and its formalization. This is a reproducibility check, with no claim to a first solution or to human peer review.
