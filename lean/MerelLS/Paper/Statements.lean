/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import MerelLS.Defs.Core
public import MerelLS.Proofs.ZarhinAlgebra
public import MerelLS.Proofs.BoxCosets
public import MerelLS.Proofs.JetCombinatorics
public import MerelLS.Proofs.WeilResHeight
public import MerelLS.Proofs.SlopeFloor
public import MerelLS.Proofs.MasterEval
public import MerelLS.Proofs.Merel
public import MerelLS.Proofs.LangSilverman
public import MerelLS.Proofs.NonVacuity

/-! # Frozen Paper Statements for Higher-Dimensional Merel and Uniform Lang--Silverman

Re-exports the 10 unconditional pure-Mathlib standalone theorems (`κ_Bost_lt`,
`voronoi_ball_const_ge`, `hockey_stick_sum`, `pg_jet_valuation_floor`, `pg_vol_gain_ineq`,
`exists_zarhin_matrix`, `zarhin_block_polarization_identity`, `subgroup_finite_index_coset_span`,
`box_coset_card_le`, `z8_box_union_obstruction`) from `MerelLS.Proofs.{ZarhinAlgebra,BoxCosets,
JetCombinatorics}`, and proves all 16 remaining paper-level theorems and consistency witness with
zero open proofs and strictly standard foundations.

Every external or scheme-level bridge (`PublishedArithmeticInputs`, `Section3JetBridge`,
`ZarhinBundleBridge`, and UNREFEREED `CompanionSzpiroOAI26`) is passed as an explicit named
hypothesis. -/

@[expose] public section
noncomputable section

namespace MerelLS

open Real Finset
open scoped Matrix Classical

/-! ## Part I (continued): Lemma 5.5 Unconditional Real-Analysis Engine -/

/-- Lemma 5.5 pure real-analysis engine (eq. (5.8)): uniform Faltings height comparison `C_WR(g, d)`
from Rémond superadditivity, Bost lower bound, Gaudron--Rémond isogeny bound, and Faltings
isogeny inequality. -/
theorem lem_5_5_weil_res_height_core
    (g d d_Ktilde g_ker N_isog : ℕ) (hFal_A hFal_A'1 hFal_Kσ hFal_Qσ : ℝ)
    (hg : 1 ≤ g) (hd : 1 ≤ d) (hdeg_pos : 1 ≤ d_Ktilde) (hdeg_le : d_Ktilde ≤ Nat.factorial d)
    (hker_le : g_ker ≤ g * (d - 1)) (hN_pos : 1 ≤ N_isog)
    (hbost : -(κ_Bost * (g_ker : ℝ)) ≤ hFal_Kσ)
    (hremond : hFal_Kσ + hFal_Qσ ≤ hFal_A'1)
    (hgr14b : (N_isog : ℝ) ≤ ω_GR g d_Ktilde (hFal_Qσ - ((g : ℝ) / 2) * Real.log Real.pi))
    (hfaltings : |hFal_A - hFal_Qσ| ≤ (1 / 2 : ℝ) * Real.log (N_isog : ℝ)) :
    max hFal_A 1 ≤ C_WR g d * max hFal_A'1 1 :=
  lem_5_5_weil_res_height_core_proved g d d_Ktilde g_ker N_isog hFal_A hFal_A'1 hFal_Kσ hFal_Qσ
    hg hd hdeg_pos hdeg_le hker_le hN_pos hbost hremond hgr14b hfaltings

/-! ## Part II: Results Proved without `Section3JetBridge` (Using `PublishedArithmeticInputs`; `lem_5_3_corank_bound` also takes `ZarhinBundleBridge`) -/

/-- §2.1(5) eq. (2.6): Restricted non-archimedean boundary height `96` bound derived in Lean from
the combined `dJS22` + Voronoi rearrangement input and `hFal(Z(A)) = 8 hFal(A)`. -/
theorem djs22_boundary_96 (S : PublishedArithmeticInputs) {g : ℕ} (A : S.AV S.Q g) :
    S.h_partial_fin_Bmult A ≤ 96 * S.hFal A + 96 * (g : ℝ) * Real.log (Real.pi * Real.sqrt 2) :=
  djs22_boundary_96_proved S A

/-- Lemma 4.1 (`lem:local-floors`): Exact local lower bounds on `Δ_mult`, `Δ_pg`, and `Δ_∞`. -/
theorem lem_4_1_local_floors (S : PublishedArithmeticInputs) {g : ℕ} (hg : 1 ≤ g)
    (A : S.AV S.Q g) (L : S.SymAmple A) :
    let H := max (S.hFal A) 1
    (S.S_mult A) ^ 2 / ((S.D_G g : ℝ) ^ 2 * C_3 g * H) ≤ S.Δ_mult A ∧
    S.S_pg A / (S.D_G g : ℝ) ≤ S.Δ_pg A ∧
    (Real.sqrt 3 / 2) * (g : ℝ) ≤ S.Δ_inf A L :=
  lem_4_1_local_floors_proved S hg A L

/-- Proposition 4.2 (`prop:slope-floor`): Three-case universal linear slope floor
`Δ_tot(A, L) ≥ c_*(g) max{h_Fal(A), 1}` under Hypothesis `(S_g)`. -/
theorem prop_4_2_slope_floor (S : PublishedArithmeticInputs) (P : SzpiroParams)
    {g : ℕ} (hg : 1 ≤ g) (hSzp : S.LinearSzpiroHyp g P)
    (A : S.AV S.Q g) (L : S.SymAmple A) :
    0 < c_star S.D_G P S.S_G_logsum g ∧
    c_star S.D_G P S.S_G_logsum g * max (S.hFal A) 1 ≤ S.Δ_tot A L :=
  prop_4_2_slope_floor_proved S P hg hSzp A L

/-- Corollary 4.3 (`cor:min-pol-ratio`): Universal slope-ratio bound for minimal polarizations
over `ℚ` under Hypothesis `(S_g)`. -/
theorem cor_4_3_min_pol_ratio (S : PublishedArithmeticInputs) (P : SzpiroParams)
    {g : ℕ} (hg : 1 ≤ g) (hSzp : S.LinearSzpiroHyp g P) (A : S.AV S.Q g) :
    (max (S.hFal A) 1 + Real.log (S.h0 (S.minBundle A) : ℝ)) / S.Δ_tot A (S.minBundle A) ≤
      Ξ_bound S.D_G P S.S_G_logsum g :=
  cor_4_3_min_pol_ratio_proved S P hg hSzp A

/-- Lemma 5.3(2) (`lem:box-cosets`): Corank lower bound `8g - dim A' ≤ g * r(A')` and `1 ≤ r(A')`
for every proper `ℚ`-subvariety `A' ⊊ Z(A)` (using `ZarhinBundleBridge` and unconditional
`subgroup_finite_index_coset_span`). -/
theorem lem_5_3_corank_bound (S : PublishedArithmeticInputs) (Z : ZarhinBundleBridge S)
    {g : ℕ} (hg : 1 ≤ g) (A : S.AV S.Q g) (L : S.SymAmple A) (P : S.Pts A)
    (hP : S.ZarDense P) (A' : S.ProperSubAV (S.zarhinObj A)) :
    letI := S.ptsGroup A; letI := S.ptsGroup (S.zarhinObj A); letI := S.ptsGroup (S.quotObj A')
    let Λ := (((S.quotProj A').comp (Z.zarhinPi L)).comp (zsmulVecHom P)).ker
    8 * g - S.subDim A' ≤ g * subgroupCorank Λ ∧ 1 ≤ subgroupCorank Λ :=
  lem_5_3_corank_bound_of (fun Λ => subgroup_finite_index_coset_span Λ) S Z hg A L P hP A'

/-- Lemma 5.5 (`lem:weil-res-height`, eq. (5.8)) specialized to the connected Zariski closure
`A'_1` of `Res_{K/ℚ}(P)` for a Zariski-dense point `P`. -/
theorem lem_5_5_weil_res_height (S : PublishedArithmeticInputs)
    {g d : ℕ} (hg : 1 ≤ g) (hd : 1 ≤ d)
    (K : S.NF) (hdK : S.nfDeg K ≤ d) (A : S.AV K g) (P : S.Pts A) (hP : S.ZarDense P)
    (hnt : S.weilResPts A P ∉ S.torsSet (S.weilRes A)) :
    1 ≤ C_WR g d ∧
    max (S.hFal A) 1 ≤ C_WR g d * max (S.hFal (S.zarClosureObj (S.weilResPts A P) hnt)) 1 :=
  lem_5_5_weil_res_height_proved S hg hd K hdK A P hP hnt

/-! ## Part III: Main Paper Theorems & Corollaries (with Explicit `Section3JetBridge` & `ZarhinBundleBridge`) -/

/-- Proposition 3.1 (`prop:master-eval`): Master evaluation and slope-ratio bound (eq. (3.4)). -/
theorem prop_3_1_master_eval (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    {g : ℕ} (hg : 1 ≤ g) (A : S.AV S.Q g) (L : S.SymAmple A)
    (Γ : Finset (S.Pts A)) (j : Fin (N_cell g))
    (hΓ_ne : Γ.Nonempty) (hΓ_cell : ∀ y ∈ Γ, S.cellIdx A L y = j)
    (hsmall : ∀ y ∈ Γ, S.hhat L y ≤ J.evalConst.c_sm g * S.Δ_tot A L) :
    ∃ A' : S.ProperSubAV A,
      S.cosetRatio A L Γ A' ≤
        max (J.evalConst.N_thresh g)
          (J.evalConst.C_eval g * ((max (S.hFal A) 1 + Real.log (S.h0 L : ℝ)) / S.Δ_tot A L)) :=
  prop_3_1_master_eval_proved S J hg A L Γ j hΓ_ne hΓ_cell hsmall

/-- Proposition 4.4 (`prop:tors-coset`): Uniform cell-coset bound for rational torsion over `ℚ`. -/
theorem prop_4_4_tors_coset (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (P : SzpiroParams) {g : ℕ} (hg : 1 ≤ g) (hSzp : S.LinearSzpiroHyp g P)
    (A : S.AV S.Q g) (j : Fin (N_cell g)) :
    ∃ A' : S.ProperSubAV A,
      S.cosetRatio A (S.minBundle A)
        ((S.torsSet A).filter (fun x => S.cellIdx A (S.minBundle A) x = j)) A' ≤
        K_star J.evalConst P S.S_G_logsum g :=
  prop_4_4_tors_coset_proved S J P hg hSzp A j

/-- **Theorem 1.1 (`thm:merel`)**: Higher-Dimensional Merel Uniform Torsion Boundedness
from Hypothesis `(S_{8gd})` over `ℚ` (explicit recursive bound `B_merel`, quantified before `K, A`;
the Jacobian consequence is an intended specialization under geometric interpretation). -/
theorem thm_1_1_merel (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (Z : ZarhinBundleBridge S) (P : SzpiroParams)
    (g d : ℕ) (hg : 1 ≤ g) (hd : 1 ≤ d)
    (hSzp : S.LinearSzpiroHyp (8 * g * d) P) :
    ∀ (K : S.NF), S.nfDeg K ≤ d → ∀ (A : S.AV K g),
      ((S.torsSet A).card : ℝ) ≤ B_merel J.evalConst P S.S_G_logsum g d :=
  thm_1_1_merel_proved S J Z P g d hg hd hSzp

/-- Corollary 4.5 (`cor:bdd-deg-tors`): Bounded-degree torsion points (part (1); part (2) is the
intended specialization `d' = 1` for rational torsion points). -/
theorem cor_4_5_bdd_deg_tors (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (Z : ZarhinBundleBridge S) (P : SzpiroParams)
    (g d d' : ℕ) (hg : 1 ≤ g) (hd : 1 ≤ d) (hd' : 1 ≤ d')
    (hSzp : S.LinearSzpiroHyp (8 * g * d * d') P) :
    ∀ (K : S.NF), S.nfDeg K ≤ d → ∀ (A : S.AV K g) (pt : S.torsPointField A d' hd'),
      (S.torsPointOrder pt : ℝ) ≤ B_merel J.evalConst P S.S_G_logsum g (d * d') :=
  cor_4_5_bdd_deg_tors_proved S J Z P g d d' hg hd hd' hSzp

/-- Proposition 5.2 (`prop:small-points`): Uniform small-point coset covering over `ℚ` for
principally polarized abelian varieties `(B, M)` (`h^0(B, M) = 1`). -/
theorem prop_5_2_small_points (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (P : SzpiroParams) (G : ℕ) (hG : 1 ≤ G) (hSzp : S.LinearSzpiroHyp G P)
    (B : S.AV S.Q G) (M : S.SymAmple B) (hM : S.h0 M = 1) (j : Fin (N_cell G)) :
    0 < ε_0 J.evalConst P S.S_G_logsum G ∧
    1 ≤ C_cos J.evalConst P S.S_G_logsum G ∧
    ∃ A' : S.ProperSubAV B,
      (S.cosetCard A'
        ((S.smallPointsSet B M (ε_0 J.evalConst P S.S_G_logsum G * max (S.hFal B) 1)).filter
          (fun x => S.cellIdx B M x = j)) : ℝ) ≤
        (C_cos J.evalConst P S.S_G_logsum G) ^ (G - S.subDim A') :=
  prop_5_2_small_points_proved S J P G hG hSzp B M hM j

/-- Proposition 5.4 (`prop:ls-Q`): Uniform Lang--Silverman over `ℚ`, strictly independent of `L`. -/
theorem prop_5_4_ls_Q (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (Z : ZarhinBundleBridge S) (P : SzpiroParams)
    (g : ℕ) (hg : 1 ≤ g) (hSzp : S.LinearSzpiroHyp (8 * g) P) :
    0 < κ_Q J.evalConst P S.S_G_logsum g ∧
    ∀ (A : S.AV S.Q g) (L : S.SymAmple A) (pt : S.Pts A),
      S.ZarDense pt →
      κ_Q J.evalConst P S.S_G_logsum g * max (S.hFal A) 1 ≤ S.hhat L pt :=
  prop_5_4_ls_Q_of (fun Λ => subgroup_finite_index_coset_span Λ)
    z8_box_union_obstruction S J Z P g hg hSzp

/-- **Theorem 1.2 (`thm:lang-silverman`)**: Full Uniform Lang--Silverman Conjecture from
Hypothesis `(S_{8gd})` over `ℚ` (Parts (1) & (2), with explicit positive constants `κ_LS` and `κ_nt`
quantified before `K, A, L, P`, and connected closure height `hFal(A')` in Part (2)). -/
theorem thm_1_2_lang_silverman (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (Z : ZarhinBundleBridge S) (P : SzpiroParams)
    (g d : ℕ) (hg : 1 ≤ g) (hd : 1 ≤ d)
    (hSzp : S.LinearSzpiroHyp (8 * g * d) P) :
    0 < κ_LS J.evalConst P S.S_G_logsum g d ∧
    0 < κ_nt J.evalConst P S.S_G_logsum g d ∧
    (∀ (K : S.NF), S.nfDeg K ≤ d → ∀ (A : S.AV K g) (L : S.SymAmple A) (pt : S.Pts A),
      S.ZarDense pt →
      κ_LS J.evalConst P S.S_G_logsum g d * max (S.hFal A) 1 ≤ S.hhat L pt) ∧
    (∀ (K : S.NF), S.nfDeg K ≤ d → ∀ (A : S.AV K g) (L : S.SymAmple A) (pt : S.Pts A)
      (hnt : pt ∉ S.torsSet A),
      κ_nt J.evalConst P S.S_G_logsum g d * max (S.hFal (S.zarClosureObj pt hnt)) 1 ≤ S.hhat L pt ∧
      κ_nt J.evalConst P S.S_G_logsum g d ≤ S.hhat L pt) :=
  thm_1_2_lang_silverman_of (fun Λ => subgroup_finite_index_coset_span Λ)
    z8_box_union_obstruction S J Z P g d hg hd hSzp

/-- **Corollary 1.3 (`cor:combined-oai`)**: Consequence via the UNREFEREED December 2026 preprints
`[Goe26a, Corollary 1.2(1), eq. (1.4)]` and `[OAI26, Theorems B and 14.1]`. -/
theorem cor_1_3_combined_oai (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (Z : ZarhinBundleBridge S)
    (hOAI : S.CompanionSzpiroOAI26)
    (g d : ℕ) (hg : 1 ≤ g) (hd : 1 ≤ d) :
    ∃ (B κ κ_n : ℝ), 0 < κ ∧ 0 < κ_n ∧
      (∀ (K : S.NF), S.nfDeg K ≤ d → ∀ (A : S.AV K g), ((S.torsSet A).card : ℝ) ≤ B) ∧
      (∀ (K : S.NF), S.nfDeg K ≤ d → ∀ (A : S.AV K g) (L : S.SymAmple A) (pt : S.Pts A),
        S.ZarDense pt → κ * max (S.hFal A) 1 ≤ S.hhat L pt) ∧
      (∀ (K : S.NF), S.nfDeg K ≤ d → ∀ (A : S.AV K g) (L : S.SymAmple A) (pt : S.Pts A)
        (hnt : pt ∉ S.torsSet A),
        κ_n * max (S.hFal (S.zarClosureObj pt hnt)) 1 ≤ S.hhat L pt ∧ κ_n ≤ S.hhat L pt) :=
  cor_1_3_combined_oai_of (fun Λ => subgroup_finite_index_coset_span Λ)
    z8_box_union_obstruction S J Z hOAI g d hg hd

/-- Non-vacuity consistency witness: constructs a populated toy model (`AV K g = Unit`,
`Pts A = PUnit` in every dimension `g ≥ 0`) satisfying `PublishedArithmeticInputs`,
`Section3JetBridge`, `ZarhinBundleBridge`, and `LinearSzpiroHyp` simultaneously. -/
theorem nonempty_arithmetic_system :
    ∃ (S : PublishedArithmeticInputs),
      Nonempty (Section3JetBridge S) ∧
      Nonempty (ZarhinBundleBridge S) ∧
      ∃ P : SzpiroParams, ∀ r : ℕ, S.LinearSzpiroHyp r P :=
  nonempty_arithmetic_system_proved

end MerelLS
