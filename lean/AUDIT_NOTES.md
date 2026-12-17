# Audit Notes for `MerelLS`

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.

## Frozen Edition Pointer

- Paper: *Higher-Dimensional Merel Torsion Bounds and the Uniform Lang--Silverman Conjecture for Abelian Varieties over Number Fields*, `v1.02` (December 13, 2026).
- Zenodo DOI: `10.5281/zenodo.25146587` (Concept DOI `10.5281/zenodo.25146586`); Hexagon `2612.01616`.
- Frozen PDF MD5: `88697e2c41b205be0401a6c7d5578beb`.
- Frozen TeX MD5: `151956a2e626b8b534fdc97e85e3e4bf`.

## Declaration Accounting

- Total rows in `CLAIM_MAP.tsv`: `31` (`28` mapped Lean declarations + `3` unmapped geometric rows listed in the map — Lemma 3.2, Lemma 3.6, and the geometric bundle realization of Lemma 5.1 — not an exhaustive measure of unformalized geometry). Full geometric Theorems 1.1–1.2 and Corollary 1.3 for actual abelian varieties over number fields remain open in Lean.
- Unconditional pure-Mathlib numerical/algebraic rows: `13` (`11` main/core rows + `2` analytic support bundles `finite_pert_cosine_bounds`, `archimedean_bump_bounds`), plus `1` toy consistency witness (`nonempty_arithmetic_system`: populated `AV = Unit, Pts = PUnit`, torsion-only, `ZarDense = False`, inactive large-jet premise).
- Conditional rows given explicit structures (`14` total):
  - `3` given `PublishedArithmeticInputs` alone (`djs22_boundary_96`, `lem_4_1_local_floors`, `lem_5_5_weil_res_height`);
  - `2` given `PublishedArithmeticInputs` + `LinearSzpiroHyp (S_g)` (`prop_4_2_slope_floor`, `cor_4_3_min_pol_ratio`);
  - `1` given `PublishedArithmeticInputs` + `ZarhinBundleBridge` (`lem_5_3_corank_bound`);
  - `1` given `PublishedArithmeticInputs` + `Section3JetBridge` (`prop_3_1_master_eval`);
  - `2` given `PublishedArithmeticInputs` + `Section3JetBridge` + `LinearSzpiroHyp` (`prop_4_4_tors_coset`, `prop_5_2_small_points`);
  - `4` given `PublishedArithmeticInputs` + `Section3JetBridge` + `ZarhinBundleBridge` + `LinearSzpiroHyp` (`thm_1_1_merel`, `cor_4_5_bdd_deg_tors`, `prop_5_4_ls_Q`, `thm_1_2_lang_silverman`);
  - `1` Corollary 1.3 given `PublishedArithmeticInputs` + `Section3JetBridge` + `ZarhinBundleBridge` + `CompanionSzpiroOAI26` (`cor_1_3_combined_oai`).
- Comparator targets (`comparator.json` / `RegistryChallenge.lean` / `RegistrySolution.lean`): `5` (`MerelLS.box_coset_card_le`, `MerelLS.z8_box_union_obstruction`, `MerelLS.thm_1_1_merel`, `MerelLS.thm_1_2_lang_silverman`, `MerelLS.cor_1_3_combined_oai`).
- Custom Lean axioms: `0` (all `28` mapped declarations depend solely on `[propext, Classical.choice, Quot.sound]`).

## Citation & Proof-Method Notes

- `CompanionSzpiroOAI26` (used ONLY in `cor_1_3_combined_oai`) wraps `[Goe26a, Cor. 1.2(1), eq. (1.4)]` (Dec. 12, 2026 preprint, `10.5281/zenodo.25143999`), which builds on `[OAI26, Thms. B and 14.1]` (Dec. 11, 2026 preprint, commit `0a7d702`). Constants in Corollary 1.3 inherit the ineffectivity of `[OAI26, Thm. B]`.
- `ZarhinBundleBridge` isolates the scheme/Picard-functor part of Lemma 5.1 (bundle/isogeny independently proved in Gao–Gu, `arXiv:2608.22285v2`, Lemma B.1, and canonical-height sum in eq. (12.11)) together with a separate generic geometry image-dimension bound; the algebraic matrix core (`exists_zarhin_matrix`, `zarhin_block_polarization_identity`) is proved unconditionally in `MerelLS.Proofs.ZarhinAlgebra`.
- `Section3JetBridge` isolates the unformalized paper-specific large-jet construction (numerical portions of eqs. (3.3) and (3.13)); the scalar/combinatorial bounds of Lemmas 3.3–3.5 are proved independently in `MerelLS.Proofs.JetCombinatorics` and are not formally linked to `Section3JetBridge`.
- Rendered equation numbers in `v1.02`: `(2.2)` Bost bound, `(2.5)` `ω(A)`, `(2.6)` boundary height `96` bound, `(3.3)`–`(3.4)` master evaluation, `(3.6)`–`(3.8)` jet length/valuation/volume bounds, `(3.13)` slope upper bound, `(5.6)` lattice box slice, `(5.8)` Weil-restriction comparison.
