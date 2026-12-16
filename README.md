# A Regularity-Free Resolution of the Bondy–Erdős Three-Color Cycle Ramsey Conjecture

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 ([Zenodo DOI 10.5281/zenodo.25295771](https://doi.org/10.5281/zenodo.25295771))

[Read the paper](paper/ERDOS556_COMPLETE_PAPER.pdf) · [LaTeX source](paper/ERDOS556_COMPLETE_PAPER.tex) · [Palomar metadata](formalization.yaml)

> **Palomar branch (`palomar`):** This branch ports the archived Lean 4.33.1 formalization (preserved immutably at tag [`v1.0.0`](https://github.com/AlexxRussell/erdos-556/releases/tag/v1.0.0) and Zenodo [`10.5281/zenodo.25295771`](https://doi.org/10.5281/zenodo.25295771)) to Lean `4.37.0` with `module` headers, `Erdos556Challenge.lean`, `Erdos556Solution.lean`, `comparator.json`, and `formalization.yaml` for independent verification on the Palomar Registry. Run `lake build Erdos556Lib Erdos556Challenge Erdos556Solution` to build directly.

We prove that R₃(Cₙ) ≤ 4n − 3 for every n ≥ 4, with equality for every odd n ≥ 5. This resolves the Bondy–Erdős cycle conjecture, Erdős Problem 556. The proof uses extremal edge estimates for even cycles and a two-colour stability theorem that bounds independence numbers in the odd case. A coupling argument treats long odd cycles without the regularity lemma. The accompanying Lean 4 formalization includes direct statements about symmetric colourings and injective cycles.

## What the formalization proves

The final declaration [`Erdos556.erdos_556`](lean/src/Erdos556Main.lean) establishes the bound for every length at least four. The stronger odd equality is `Erdos556Main.erdos_556_odd_eq`. [The audit](lean/src/AuditErdos556.lean) checks the colourings directly, including a lower-bound witness for each odd length. All ten suites passed independent clean-room verification with unmodified stock Lean 4.33.1, starting with zero project `.olean` files.

Seven entry modules bring 779 suite modules into the proof. The 785 local files also include the master, the audit, the independent type checks, coprime stability, and two additional middle-range audits. A source-only archive can be assembled with `./assemble_clean_lean_tarball.sh`. It creates `erdos-556-lean-v1.0.0.tar.gz` and refuses to replace an existing archive. The paper and finite checks are distributed separately from that optional archive.

## Completed verification

The final middle-range suite, `OddMid10To13`, compiled all 387 reachable modules (195,109 lines) in 9,394.52 s (2 h 36 min 35 s) with two parallel jobs. The scan found no forbidden tokens. Compilation produced no errors or warnings. All 225 axiom reports listed exactly `propext`, `Classical.choice` and `Quot.sound`.

The unified check of `Erdos556Main` and `AuditErdos556` finished in 2 min 48 s with exit status 0 and no warnings. All 30 axiom reports matched the same list, and all 12 independent signature checks passed. The [verification receipt](lean/KERNEL_AUDIT_RECEIPT.txt) records both SHA-256 digests.

## Proof environment

Use Python 3.11 or newer and the unmodified Lean 4.33.1 release (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). Set `LEAN_BIN` to the absolute path of its `lean` executable and `FORMAL_CONJECTURES_DIR` to a prepared [Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with the package libraries built under `.lake/packages`. The [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) is `0df444a360eaa60ab8c11dca51a86af692955474`.

The verifier checks the upstream `EdgeColouring` and `Ramsey` source hashes and compiles them in their original namespaces. No problem statement with an assumed solution is imported. Inspect [the recorded output](lean/KERNEL_AUDIT_RECEIPT.txt) and [the source digests](lean/SOURCES_SHA256.txt). Each headline declaration reports exactly `propext`, `Classical.choice` and `Quot.sound`.

From a fresh working copy at the package root, check the source inventory and import order first. The second command rebuilds the proof into a new temporary directory and compares the resulting axiom lists with the receipt. It discards the temporary output on exit.

```sh
python3 -B lean/verify.py --sources-only
python3 -B lean/verify.py
```

## Supplementary finite calculations

Use a working copy with Python assertions enabled and a C++20 compiler available as `c++`. The last two commands run in the tail directory so their generated reports stay there. The recurrence rewrites the reference results CSV in that working copy.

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
