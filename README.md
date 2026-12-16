# A Regularity-Free Resolution of the Bondy–Erdős Three-Color Cycle Ramsey Conjecture

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 ([Zenodo DOI 10.5281/zenodo.25295771](https://doi.org/10.5281/zenodo.25295771))

[Read the paper](paper/ERDOS556_COMPLETE_PAPER.pdf) · [LaTeX source](paper/ERDOS556_COMPLETE_PAPER.tex) · [Palomar metadata](formalization.yaml) · [Challenge statements](Erdos556Challenge.lean) · [Solution proofs](Erdos556Solution.lean)

> **Palomar branch (`palomar`):** This branch ports the archived Lean 4.33.1 formalization (preserved immutably at tag [`v1.0.0`](https://github.com/AlexxRussell/erdos-556/releases/tag/v1.0.0) and Zenodo [`10.5281/zenodo.25295771`](https://doi.org/10.5281/zenodo.25295771)) to Lean `4.37.0` with `module` headers, [`Erdos556Challenge.lean`](Erdos556Challenge.lean), [`Erdos556Solution.lean`](Erdos556Solution.lean), [`comparator.json`](comparator.json), and [`formalization.yaml`](formalization.yaml) for independent verification on the Palomar Registry.

We prove that R₃(Cₙ) ≤ 4n − 3 for every integer n ≥ 4, with exact equality R₃(Cₙ) = 4n − 3 for every odd n ≥ 5 (Theorem 1 of the manuscript). This resolves the Bondy–Erdős three-colour cycle Ramsey conjecture (Erdős Problem 556) without Szemerédi's regularity lemma. For even cycles (n = 2k, k ≥ 2), extremal edge bounds give ex(8k − 3, C₂ₖ) < (1/3) · C(8k − 3, 2), so the densest colour class forces C₂ₖ. For odd cycles (n = 2k + 1, k ≥ 2), a sharp two-colour stability theorem (m₀(k) = 3k + 1, Theorem 2) and Uniform Strong Bridge (max{α(R), α(B), α(G)} ≤ 3k for k ≥ 4, Theorem 3) combine with small and middle-range odd-cycle analyses (k ≤ 13, Theorems 4 and 5) and an eight-label odd-tail coupling argument (k ≥ 14, Theorem 7); four-block 4K₂ₖ colourings provide the matching lower bound for every odd n ≥ 5.

## Reading the proofs on this `palomar` branch

All 820 Lean 4.37.0 modules live directly in this checkout:

- [`Erdos556Challenge.lean`](Erdos556Challenge.lean) defines `Erdos556Palomar.IsEdgeColouring` and `Erdos556Palomar.multicolourRamsey` directly over Mathlib (matching `FormalConjectures` without external dependencies) and states four headline declarations:
  - `Erdos556Palomar.erdos_556`: `multicolourRamsey (cycleGraph n) 3 ≤ 4 * n - 3` for all `n ≥ 4` (Theorem 1).
  - `Erdos556Palomar.erdos_556_odd_eq`: `multicolourRamsey (cycleGraph n) 3 = 4 * n - 3` for all odd `n ≥ 5` (Theorem 1(2)).
  - `Erdos556Palomar.raw_upper_closed`: explicit Lean formulation of the uniform upper bound directly on symmetric 3-colourings `f : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3` and injective closed cycles `(i.val + 1) % n = j.val` (Theorem 1 / Section 14).
  - `Erdos556Palomar.raw_odd_lower`: explicit Lean formulation of the matching odd lower bound on `Fin (4 * n - 4) → Fin (4 * n - 4) → Fin 3` for all odd `n ≥ 5` (Theorem 1(2) / Section 14).
- [`Erdos556Solution.lean`](Erdos556Solution.lean) proves all four declarations by importing [`Erdos556Lib/Erdos556Main.lean`](Erdos556Lib/Erdos556Main.lean), using only `propext`, `Classical.choice`, and `Quot.sound`.
- **Proof suite entry points under `Erdos556Lib/`:**
  - Even cycles (`k ≥ 2`): [`Erdos556Lib/R3EvenAllMain.lean`](Erdos556Lib/R3EvenAllMain.lean)
  - Sharp two-colour stability (`k ≥ 3`), coprime stability, and Uniform Strong Bridge (`k ≥ 4`): [`Erdos556Lib/UniversalStability3k1.lean`](Erdos556Lib/UniversalStability3k1.lean), [`Erdos556Lib/CoprimeStability.lean`](Erdos556Lib/CoprimeStability.lean), and [`Erdos556Lib/UniformBridgeMain.lean`](Erdos556Lib/UniformBridgeMain.lean) (proved completely symbolically without finite certificate checks)
  - Small odd cycles (`k = 2, 3`), `R₃(C₉) = 33`, and `R₃(C₁₁) = 41`: [`Erdos556Lib/R3OddSmallMain.lean`](Erdos556Lib/R3OddSmallMain.lean), [`Erdos556Lib/R3C9Main.lean`](Erdos556Lib/R3C9Main.lean), and [`Erdos556Lib/R3C11Main.lean`](Erdos556Lib/R3C11Main.lean)
  - Middle-range odd cycles (`6 ≤ k ≤ 13`): [`Erdos556Lib/OddMid6To9Main.lean`](Erdos556Lib/OddMid6To9Main.lean) and [`Erdos556Lib/OddMid10To13Main.lean`](Erdos556Lib/OddMid10To13Main.lean)
  - Odd tail (`k ≥ 14`) and `4K₂ₖ` odd lower bound: [`Erdos556Lib/R3OddTailMain.lean`](Erdos556Lib/R3OddTailMain.lean) and [`Erdos556Lib/OddTailLower.lean`](Erdos556Lib/OddTailLower.lean)
- **In-Lean finite certificate checks:**
  - `erdos_556` and `raw_upper_closed` rely on both symbolic proofs and in-Lean finite certificate checks across five finite ranges: even-cycle small orders and order induction (`Erdos556Lib/EvenTree*`, `EvenWitness*`, `EvenPackCheck`, `C7C8Cert`, `C5ArithCert`; symbolic for `k ≥ 215`), ten-cycle configurations for `R₃(C₉) = 33` (`Erdos556Lib/C10Cert*`), chord bounds and finite orders for `R₃(C₁₁) = 41` (`Erdos556Lib/C11Cert*`, `C11Brandt*`, `C11FiniteOrders`, `C11MaskChecks`), attachment, chord, and condition-7 certificate trees for `6 ≤ k ≤ 13` (`Erdos556Lib/CertAttach*`, `CertChord*`, `CertCond7*`, `ChordTableCert`), and the finite odd-tail recurrence for `14 ≤ k ≤ 99` (`Erdos556Lib/OddTailCert*`, `OddTailFinite*`; symbolic for `k ≥ 100`).
  - `erdos_556_odd_eq` relies on the odd-cycle upper-bound suites above together with the symbolic `4K₂ₖ` lower bound.
  - `raw_odd_lower` uses only the symbolic `4K₂ₖ` construction in [`Erdos556Lib/OddTailLower.lean`](Erdos556Lib/OddTailLower.lean) with no finite certificate checks.
  - Every finite certificate check executes strictly inside the Lean kernel without `native_decide` or external oracles, using only `propext`, `Classical.choice`, and `Quot.sound`.

## Building and verifying this `palomar` branch

This branch targets Lean `4.37.0` (pinned in [`lean-toolchain`](lean-toolchain)) and Mathlib (pinned in [`lake-manifest.json`](lake-manifest.json)). From the repository root, fetch the Mathlib cache and build the full development:

```sh
lake exe cache get
lake build Erdos556Lib Erdos556Challenge Erdos556Solution
```

The repository also carries [`comparator.json`](comparator.json) and the Palomar mechanical preflight workflow (`.github/workflows/palomar-preflight.yml`) checking all four declarations against `Erdos556Challenge` with independent external kernels (`con-ron` / `con-leche` and advisory `nanoda`).

## Archived `v1.0.0` release verification workflow (Lean 4.33.1)

The original Lean 4.33.1 release (tag [`v1.0.0`](https://github.com/AlexxRussell/erdos-556/releases/tag/v1.0.0) and Zenodo [`10.5281/zenodo.25295771`](https://doi.org/10.5281/zenodo.25295771)) stores the Lean 4.33.1 sources under `lean/src/` for verification against `FormalConjectures` using [`lean/verify.py`](lean/verify.py) and [`assemble_clean_lean_tarball.sh`](assemble_clean_lean_tarball.sh). On this `palomar` branch, those proof sources are ported directly under `Erdos556Lib/`, while [`lean/KERNEL_AUDIT_RECEIPT.txt`](lean/KERNEL_AUDIT_RECEIPT.txt) and [`lean/SOURCES_SHA256.txt`](lean/SOURCES_SHA256.txt) preserve the archived Lean 4.33.1 verification receipts. To run `lean/verify.py` or `assemble_clean_lean_tarball.sh`, check out tag `v1.0.0` or download the Zenodo archive and follow its `README.md`.

## Supplementary finite calculations

Independent Python 3 and C++20 verification scripts for the finite numerical checks in the manuscript live under `checks/` (the Lean 4 formal proof does not depend on them):

```sh
python3 -B checks/even/small.py
python3 -B checks/even/check_even.py
python3 -B checks/odd/dense.py
python3 -B checks/odd/verify.py
(cd checks/tail && python3 -B verify_odd_tail_k14.py)
(cd checks/tail && python3 -B literal_check.py)
```

## Typesetting

With Tectonic 0.17.0 and its standard resources, run the following from the package root. All bibliography entries are in the TeX file.

```sh
tectonic --untrusted -r 2 paper/ERDOS556_COMPLETE_PAPER.tex
```

## Licence

© 2026 Alexander J. D. Russell. All original files in this repository snapshot (including the Lean 4 formalization, verification scripts, manuscript files in `paper/`, and explanatory text) are released under the [MIT License](LICENSE), which permits redistribution and archiving of the full snapshot. (The separately archived immutable `v1.0.0` deposit on Zenodo also makes the manuscript available under CC BY 4.0.) External dependencies retain their own licences.
