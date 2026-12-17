# Lean 4 Formalization: Higher-Dimensional Merel Torsion Bounds and Uniform Lang--Silverman

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_higher-dimensional-merel-uniform-lang-silverman).

This Lean 4 (`v4.35.0`) formalization proves two layers of results from the paper with zero custom axioms and zero open proofs in the solution library (`28` mapped declarations: `13` unconditional numerical/algebraic rows, `1` toy consistency witness, and `14` conditional paper-level deductions):

1. **Unconditional pure-Mathlib standalone engines (13 mapped rows + supporting lemmas):** the `ℤ^n` / `ℤ^8` lattice box-coset slice bound (Lemma 5.3(3), eq. (5.6)) and cell-dependent union-bound covering obstruction (Proposition 5.4), the finite-index lattice spanning theorem (Lemma 5.3(2)), the Lagrange four-square `4 × 4` integer matrix and `8 × 8` block polarization identity (Lemma 5.1), the mixed-characteristic jet combinatorics, valuation floor, and determinant volume gain (Lemma 3.3, eqs. (3.6)–(3.8)), the scalar cosine and smooth unit-profile `sin^4` perturbation inequalities (Lemmas 3.4–3.5, with supporting gap/rescaling lemmas), the Voronoi ball constant `1/12` (§2.1(5)), Bost's decimal bound `κ_Bost < 0.92` (§2.1(1)), and the pure real-analysis Weil-restriction height comparison `C_WR(g, d)` (Lemma 5.5, eq. (5.8)).
2. **Conditional paper-level deductions (14 mapped rows + 1 toy consistency witness):** the restricted `96` boundary bound (§2.1(5), eq. (2.6)), Lemma 4.1, Proposition 4.2, Corollary 4.3, Lemma 5.3(2), Lemma 5.5 (closure specialization), Proposition 3.1 (eq. (3.4)), Proposition 4.4, Theorem 1.1, Corollary 4.5(1), Proposition 5.2, Proposition 5.4, Theorem 1.2 (Parts 1–2), and Corollary 1.3, proved from explicit named hypothesis structures isolating Mathlib-absent arithmetic geometry (`PublishedArithmeticInputs`), linear generalized Szpiro (`LinearSzpiroHyp`), paper-specific scheme/Arakelov bridges (`Section3JetBridge`, `ZarhinBundleBridge`), and the companion preprint input (`CompanionSzpiroOAI26`) for Corollary 1.3. Full geometric Theorems 1.1–1.2 and Corollary 1.3 for actual abelian varieties over number fields remain open in Lean (`3` additional unmapped geometric rows are listed in `CLAIM_MAP.tsv`, not an exhaustive measure of unformalized geometry).

For full scope details, external sources, and verification notes, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean 4 (`v4.35.0`, via `elan`) and run from the `lean/` directory:

```bash
bash scripts/check.sh
```

On a clean build, the final lines printed are:

```text
'MerelLS.cor_1_3_combined_oai' depends on axioms: [propext, Classical.choice, Quot.sound]
'MerelLS.nonempty_arithmetic_system' depends on axioms: [propext, Classical.choice, Quot.sound]
Verified 28 mapped declarations, including all 5 comparison targets.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
