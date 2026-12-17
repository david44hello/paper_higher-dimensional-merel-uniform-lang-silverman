/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import MerelLS.Defs.Core
public import MerelLS.Proofs.WeilResHeight
public import MerelLS.Proofs.SlopeFloor
public import MerelLS.Proofs.MasterEval
public import MerelLS.Proofs.Merel

/-! # Section 5: Proposition 5.2, Lemma 5.3(2), Proposition 5.4, Theorem 1.2, and Corollary 1.3

Proves:
- `prop_5_2_small_points_proved` (Proposition 5.2 uniform small-point coset covering over `ℚ`),
- `lem_5_3_corank_bound_of` (Lemma 5.3(2) corank lower bound, parametrized by the unconditional
  lattice spanning theorem `subgroup_finite_index_coset_span`),
- `prop_5_4_ls_Q_of` (Proposition 5.4 uniform Lang--Silverman over `ℚ`, parametrized by the
  unconditional `ℤ^8` lattice box-coset obstruction `z8_box_union_obstruction`),
- `thm_1_2_lang_silverman_of` (Theorem 1.2 Parts (1) & (2)),
- `cor_1_3_combined_oai_of` (Corollary 1.3 via UNREFEREED `CompanionSzpiroOAI26`). -/

@[expose] public section
noncomputable section

namespace MerelLS

open Real Finset

local instance (S : PublishedArithmeticInputs) {K : S.NF} {g : ℕ} (A : S.AV K g) :
    AddCommGroup (S.Pts A) := S.ptsGroup A

/-! ## Proposition 5.2 (`prop:small-points`) -/

theorem prop_5_2_small_points_proved (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (P : SzpiroParams) (G : ℕ) (hG : 1 ≤ G) (hSzp : S.LinearSzpiroHyp G P)
    (B : S.AV S.Q G) (M : S.SymAmple B) (hM : S.h0 M = 1) (j : Fin (N_cell G)) :
    0 < ε_0 J.evalConst P S.S_G_logsum G ∧
    1 ≤ C_cos J.evalConst P S.S_G_logsum G ∧
    ∃ A' : S.ProperSubAV B,
      (S.cosetCard A'
        ((S.smallPointsSet B M (ε_0 J.evalConst P S.S_G_logsum G * max (S.hFal B) 1)).filter
          (fun x => S.cellIdx B M x = j)) : ℝ) ≤
        (C_cos J.evalConst P S.S_G_logsum G) ^ (G - S.subDim A') := by
  have hcsm_pos := J.evalConst.c_sm_pos S.D_G_pos hG
  have hcstar_pos := c_star_pos S.D_G S.D_G_pos P S.S_G_logsum S.S_G_logsum_nonneg hG
  have hε0_pos : 0 < ε_0 J.evalConst P S.S_G_logsum G := mul_pos hcsm_pos hcstar_pos
  have hCcos_ge1 : 1 ≤ C_cos J.evalConst P S.S_G_logsum G :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨hε0_pos, hCcos_ge1, ?_⟩
  set Γ_j := (S.smallPointsSet B M (ε_0 J.evalConst P S.S_G_logsum G * max (S.hFal B) 1)).filter
    (fun x => S.cellIdx B M x = j)
  by_cases hne : Γ_j.Nonempty
  · have hcell : ∀ y ∈ Γ_j, S.cellIdx B M y = j :=
      fun y hy => (Finset.mem_filter.mp hy).2
    have hslope := (prop_4_2_slope_floor_proved S P hG hSzp B M).2
    have hsmall : ∀ y ∈ Γ_j, S.hhat M y ≤ J.evalConst.c_sm G * S.Δ_tot B M := by
      intro y hy
      have hmem : y ∈ S.smallPointsSet B M (ε_0 J.evalConst P S.S_G_logsum G * max (S.hFal B) 1) :=
        (Finset.mem_filter.mp hy).1
      have hh := (S.mem_smallPointsSet B M _ y).mp hmem
      unfold ε_0 at hh
      calc S.hhat M y
          ≤ J.evalConst.c_sm G * (c_star S.D_G P S.S_G_logsum G * max (S.hFal B) 1) := by linarith
        _ ≤ J.evalConst.c_sm G * S.Δ_tot B M :=
            mul_le_mul_of_nonneg_left hslope (le_of_lt hcsm_pos)
    rcases prop_3_1_master_eval_proved S J hG B M Γ_j j hne hcell hsmall with ⟨A', hratio⟩
    refine ⟨A', ?_⟩
    have hH_pos : 0 < max (S.hFal B) 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hΔ_pos : 0 < S.Δ_tot B M := lt_of_lt_of_le (mul_pos hcstar_pos hH_pos) hslope
    have hrat_le : (max (S.hFal B) 1 + Real.log (S.h0 M : ℝ)) / S.Δ_tot B M ≤
        1 / c_star S.D_G P S.S_G_logsum G := by
      rw [hM, Nat.cast_one, Real.log_one, add_zero]
      rw [div_le_div_iff₀ hΔ_pos hcstar_pos, one_mul, mul_comm]
      exact hslope
    have hCe_pos := J.evalConst.C_eval_pos S.D_G_pos hG
    have hbound : S.cosetRatio B M Γ_j A' ≤ C_cos J.evalConst P S.S_G_logsum G := by
      refine le_trans hratio ?_
      unfold C_cos
      apply max_le
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · refine le_trans (mul_le_mul_of_nonneg_left hrat_le (le_of_lt hCe_pos)) ?_
        rw [mul_one_div]
        exact le_max_right _ _
    -- Raise cosetRatio ≤ C_cos to power c = G - subDim A' ≥ 1
    set c := G - S.subDim A'
    have hc_pos : 1 ≤ c := by have := S.subDim_lt A'; omega
    have hc_pos_r : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
    unfold PublishedArithmeticInputs.cosetRatio at hbound
    rw [hM, Nat.cast_one, div_one] at hbound
    set X : ℝ := (S.cosetCard A' Γ_j : ℝ) * (S.h0 (S.subRestr A' M) : ℝ)
    have hX_nn : 0 ≤ X := by positivity
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hX_nn _) hbound (le_of_lt hc_pos_r)
    rw [← Real.rpow_mul hX_nn] at hpow
    have hone : (1 : ℝ) / (c : ℝ) * (c : ℝ) = 1 := by field_simp [ne_of_gt hc_pos_r]
    rw [hone, Real.rpow_one, Real.rpow_natCast] at hpow
    have hh'_ge1 : (1 : ℝ) ≤ (S.h0 (S.subRestr A' M) : ℝ) := by exact_mod_cast S.h0_pos _
    have hcard_nn : (0 : ℝ) ≤ (S.cosetCard A' Γ_j : ℝ) := Nat.cast_nonneg _
    calc (S.cosetCard A' Γ_j : ℝ)
        = (S.cosetCard A' Γ_j : ℝ) * 1 := (mul_one _).symm
      _ ≤ X := mul_le_mul_of_nonneg_left hh'_ge1 hcard_nn
      _ ≤ (C_cos J.evalConst P S.S_G_logsum G) ^ c := hpow
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨S.zeroSub B (by omega), ?_⟩
    rw [hne]
    unfold PublishedArithmeticInputs.cosetCard
    simp only [Finset.image_empty, Finset.card_empty, Nat.cast_zero]
    exact pow_nonneg (by linarith) _

/-! ## Lemma 5.3(2) (`lem:box-cosets`) -/

theorem lem_5_3_corank_bound_of
    (hspan : ∀ {n : ℕ} (Λ : AddSubgroup (Fin n → ℤ)),
      ∃ (k₀ : ℕ) (w : Fin (subgroupCorank Λ) → (Fin n → ℤ)),
        1 ≤ k₀ ∧ ∀ u : Fin n → ℤ, ∃ (c : Fin (subgroupCorank Λ) → ℤ) (l : Fin n → ℤ),
          l ∈ Λ ∧ (k₀ : ℤ) • u = (∑ k, c k • w k) + l)
    (S : PublishedArithmeticInputs) (Z : ZarhinBundleBridge S)
    {g : ℕ} (hg : 1 ≤ g) (A : S.AV S.Q g) (L : S.SymAmple A) (P : S.Pts A)
    (hP : S.ZarDense P) (A' : S.ProperSubAV (S.zarhinObj A)) :
    letI := S.ptsGroup A; letI := S.ptsGroup (S.zarhinObj A); letI := S.ptsGroup (S.quotObj A')
    let Λ := (((S.quotProj A').comp (Z.zarhinPi L)).comp (zsmulVecHom P)).ker
    8 * g - S.subDim A' ≤ g * subgroupCorank Λ ∧ 1 ≤ subgroupCorank Λ := by
  set Λ := (((S.quotProj A').comp (Z.zarhinPi L)).comp (zsmulVecHom P)).ker
  rcases hspan Λ with ⟨k₀, w, hk₀, hsp⟩
  have hdim := Z.zarhinPi_dense_quot_dim_le L P hg hP A' (subgroupCorank Λ) k₀ w hk₀ hsp
  refine ⟨hdim, ?_⟩
  have hlt := S.subDim_lt A'
  have hpos : 1 ≤ g * subgroupCorank Λ := by omega
  by_contra h0
  have hzero : subgroupCorank Λ = 0 := by omega
  rw [hzero, mul_zero] at hpos
  omega

/-! ## Proposition 5.4 (`prop:ls-Q`) -/

lemma two_le_R_0 (S : PublishedArithmeticInputs) (J : Section3JetBridge S) (P : SzpiroParams)
    {g : ℕ} (hg : 1 ≤ g) :
    2 ≤ R_0 J.evalConst P S.S_G_logsum g := by
  unfold R_0
  have hN : (1 : ℝ) ≤ (N_cell (8 * g) : ℝ) := by
    exact_mod_cast one_le_N_cell (8 * g) (by omega)
  have hC : (1 : ℝ) ≤ C_cos J.evalConst P S.S_G_logsum (8 * g) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hpow : (1 : ℝ) ≤ (C_cos J.evalConst P S.S_G_logsum (8 * g)) ^ g := one_le_pow₀ hC
  have h2 : (2 : ℝ) ≤ 2 * (N_cell (8 * g) : ℝ) * (C_cos J.evalConst P S.S_G_logsum (8 * g)) ^ g := by
    nlinarith
  have hceil : (2 : ℝ) ≤ (Nat.ceil (2 * (N_cell (8 * g) : ℝ) *
      (C_cos J.evalConst P S.S_G_logsum (8 * g)) ^ g) : ℝ) :=
    le_trans h2 (Nat.le_ceil _)
  exact_mod_cast hceil

lemma κ_Q_pos (S : PublishedArithmeticInputs) (J : Section3JetBridge S) (P : SzpiroParams)
    {g : ℕ} (hg : 1 ≤ g) :
    0 < κ_Q J.evalConst P S.S_G_logsum g := by
  unfold κ_Q ε_0
  have h8g : 1 ≤ 8 * g := by omega
  have hcsm := J.evalConst.c_sm_pos S.D_G_pos h8g
  have hcstar := c_star_pos S.D_G S.D_G_pos P S.S_G_logsum S.S_G_logsum_nonneg h8g
  have hR0 : (2 : ℝ) ≤ (R_0 J.evalConst P S.S_G_logsum g : ℝ) := by
    exact_mod_cast two_le_R_0 S J P hg
  positivity

theorem prop_5_4_ls_Q_of
    (hspan : ∀ {n : ℕ} (Λ : AddSubgroup (Fin n → ℤ)),
      ∃ (k₀ : ℕ) (w : Fin (subgroupCorank Λ) → (Fin n → ℤ)),
        1 ≤ k₀ ∧ ∀ u : Fin n → ℤ, ∃ (c : Fin (subgroupCorank Λ) → ℤ) (l : Fin n → ℤ),
          l ∈ Λ ∧ (k₀ : ℤ) • u = (∑ k, c k • w k) + l)
    (hobs : ∀ (N_c g : ℕ), 1 ≤ N_c → 1 ≤ g →
      ∀ (C_c : ℝ), 1 ≤ C_c →
      ∀ (R₀ : ℕ), 2 * (N_c : ℝ) * C_c ^ g ≤ (R₀ : ℝ) →
      ∀ (Λ : Fin N_c → AddSubgroup (Fin 8 → ℤ))
        (r : Fin N_c → ℕ),
        (∀ j, 1 ≤ r j) →
        (∀ j, r j ≤ subgroupCorank (Λ j)) →
        ∀ (centers : Fin N_c → Finset (Fin 8 → ℤ)),
        (∀ j, ((centers j).card : ℝ) ≤ C_c ^ (g * r j)) →
        (∀ a : Fin 8 → ℤ, (∀ i, 0 ≤ a i ∧ a i ≤ (R₀ : ℤ)) →
          ∃ j : Fin N_c, ∃ v ∈ centers j, a - v ∈ Λ j) →
        False)
    (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (Z : ZarhinBundleBridge S) (P : SzpiroParams)
    (g : ℕ) (hg : 1 ≤ g) (hSzp : S.LinearSzpiroHyp (8 * g) P) :
    0 < κ_Q J.evalConst P S.S_G_logsum g ∧
    ∀ (A : S.AV S.Q g) (L : S.SymAmple A) (pt : S.Pts A),
      S.ZarDense pt →
      κ_Q J.evalConst P S.S_G_logsum g * max (S.hFal A) 1 ≤ S.hhat L pt := by
  classical
  refine ⟨κ_Q_pos S J P hg, ?_⟩
  intro A L pt hpt
  by_contra hlt
  push Not at hlt
  set G := 8 * g
  have hG : 1 ≤ G := by omega
  set B := S.zarhinObj A
  set M := Z.zarhinBundle L
  have hM : S.h0 M = 1 := Z.h0_zarhinBundle L
  set R₀ := R_0 J.evalConst P S.S_G_logsum g
  have hR0_ge2 : 2 ≤ R₀ := two_le_R_0 S J P hg
  have hR0_pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast (by omega : 0 < R₀)
  set ψ : (Fin 8 → ℤ) →+ S.Pts B := (Z.zarhinPi L).comp (zsmulVecHom pt)
  -- Check max (hFal A) 1 ≤ max (hFal B) 1 for ALL real hFal A
  have hFal_max : max (S.hFal A) 1 ≤ max (S.hFal B) 1 := by
    rw [S.hFal_zarhin A]
    by_cases h0 : S.hFal A ≤ 0
    · rw [max_eq_right (by linarith)]
      exact le_max_right _ _
    · push Not at h0
      exact max_le (le_trans (by linarith) (le_max_left _ _)) (le_max_right _ _)
  -- Show ψ(a) ∈ smallPointsSet B M (ε_0 G * max (hFal B) 1) for every a ∈ {0,...,R₀}^8
  have hψ_small : ∀ a : Fin 8 → ℤ, (∀ i, 0 ≤ a i ∧ a i ≤ (R₀ : ℤ)) →
      ψ a ∈ S.smallPointsSet B M (ε_0 J.evalConst P S.S_G_logsum G * max (S.hFal B) 1) := by
    intro a ha
    rw [S.mem_smallPointsSet]
    have hhat_eq : S.hhat M (ψ a) = (∑ i : Fin 8, ((a i : ℝ) ^ 2)) * S.hhat L pt := by
      change S.hhat M (Z.zarhinPi L (zsmulVecHom pt a)) = _
      rw [Z.hhat_zarhinPi L]
      simp only [zsmulVecHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hterm : ∀ i : Fin 8, S.hhat L (a i • pt) = ((a i : ℝ) ^ 2) * S.hhat L pt :=
        fun i => S.hhat_zsmul L (a i) pt
      simp_rw [hterm, ← Finset.sum_mul]
    have hsum_le : ∑ i : Fin 8, ((a i : ℝ) ^ 2) ≤ 8 * (R₀ : ℝ) ^ 2 := by
      calc ∑ i : Fin 8, ((a i : ℝ) ^ 2)
          ≤ ∑ _i : Fin 8, ((R₀ : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro i _
            have h0 : (0 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast (ha i).1
            have hle : (a i : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast (ha i).2
            exact pow_le_pow_left₀ h0 hle 2
        _ = 8 * (R₀ : ℝ) ^ 2 := by simp
    have hε0_nn : 0 ≤ ε_0 J.evalConst P S.S_G_logsum G := by
      unfold ε_0
      exact mul_nonneg (le_of_lt (J.evalConst.c_sm_pos S.D_G_pos hG))
        (le_of_lt (c_star_pos S.D_G S.D_G_pos P S.S_G_logsum S.S_G_logsum_nonneg hG))
    have h8R2_pos : 0 < 8 * (R₀ : ℝ) ^ 2 := by positivity
    have hmul_lt : 8 * (R₀ : ℝ) ^ 2 * S.hhat L pt <
        ε_0 J.evalConst P S.S_G_logsum G * max (S.hFal A) 1 := by
      have h1 := mul_lt_mul_of_pos_left hlt h8R2_pos
      unfold κ_Q at h1
      have hrew : 8 * (R₀ : ℝ) ^ 2 *
          (ε_0 J.evalConst P S.S_G_logsum G / (8 * (R₀ : ℝ) ^ 2) * max (S.hFal A) 1) =
          ε_0 J.evalConst P S.S_G_logsum G * max (S.hFal A) 1 := by
        field_simp [ne_of_gt h8R2_pos]
      linarith
    calc S.hhat M (ψ a)
        = (∑ i : Fin 8, ((a i : ℝ) ^ 2)) * S.hhat L pt := hhat_eq
      _ ≤ 8 * (R₀ : ℝ) ^ 2 * S.hhat L pt :=
          mul_le_mul_of_nonneg_right hsum_le (S.hhat_nonneg L pt)
      _ ≤ ε_0 J.evalConst P S.S_G_logsum G * max (S.hFal A) 1 := le_of_lt hmul_lt
      _ ≤ ε_0 J.evalConst P S.S_G_logsum G * max (S.hFal B) 1 :=
          mul_le_mul_of_nonneg_left hFal_max hε0_nn
  -- Apply Prop. 5.2 to every cell j : Fin (N_cell G)
  have hcell_data : ∀ j : Fin (N_cell G),
      ∃ A' : S.ProperSubAV B,
        (S.cosetCard A'
          ((S.smallPointsSet B M (ε_0 J.evalConst P S.S_G_logsum G * max (S.hFal B) 1)).filter
            (fun x => S.cellIdx B M x = j)) : ℝ) ≤
          (C_cos J.evalConst P S.S_G_logsum G) ^ (G - S.subDim A') :=
    fun j => (prop_5_2_small_points_proved S J P G hG hSzp B M hM j).2.2
  choose A' hA'_card using hcell_data
  -- Build Λ_j, r_j, and centers_j for hobs
  let Λ : Fin (N_cell G) → AddSubgroup (Fin 8 → ℤ) := fun j =>
    ((S.quotProj (A' j)).comp ψ).ker
  let r : Fin (N_cell G) → ℕ := fun j => subgroupCorank (Λ j)
  have hr_data : ∀ j, 8 * g - S.subDim (A' j) ≤ g * r j ∧ 1 ≤ r j := fun j =>
    lem_5_3_corank_bound_of hspan S Z hg A L pt hpt (A' j)
  -- For each cell j, pick one box representative per quotient image point in Γ_{B, j}
  let box : Finset (Fin 8 → ℤ) := Fintype.piFinset (fun _ : Fin 8 => Finset.Icc (0 : ℤ) (R₀ : ℤ))
  let Γ_cell (j : Fin (N_cell G)) : Finset (S.Pts B) :=
    (S.smallPointsSet B M (ε_0 J.evalConst P S.S_G_logsum G * max (S.hFal B) 1)).filter
      (fun x => S.cellIdx B M x = j)
  let hitBox (j : Fin (N_cell G)) : Finset (Fin 8 → ℤ) :=
    box.filter (fun a => S.cellIdx B M (ψ a) = j)
  -- Quotient image of hitBox j is a subset of quotient image of Γ_cell j
  let quotImg (j : Fin (N_cell G)) : Finset (S.Pts (S.quotObj (A' j))) :=
    (hitBox j).image (fun a => S.quotProj (A' j) (ψ a))
  have hrep : ∀ j (y : S.Pts (S.quotObj (A' j))), y ∈ quotImg j →
      ∃ v ∈ hitBox j, S.quotProj (A' j) (ψ v) = y := by
    intro j y hy
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  let pickRep (j : Fin (N_cell G)) (y : S.Pts (S.quotObj (A' j))) : Fin 8 → ℤ :=
    if h : y ∈ quotImg j then Classical.choose (hrep j y h) else 0
  let centers (j : Fin (N_cell G)) : Finset (Fin 8 → ℤ) :=
    (quotImg j).image (pickRep j)
  have hCcos_ge1 : 1 ≤ C_cos J.evalConst P S.S_G_logsum G :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hcard_centers : ∀ j, ((centers j).card : ℝ) ≤
      (C_cos J.evalConst P S.S_G_logsum G) ^ (g * r j) := by
    intro j
    have hsub_img : quotImg j ⊆ (Γ_cell j).image (S.quotProj (A' j)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      rcases Finset.mem_filter.mp ha with ⟨ha_box, ha_cell⟩
      have ha_bounds : ∀ i, 0 ≤ a i ∧ a i ≤ (R₀ : ℤ) := fun i =>
        Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp ha_box) i)
      exact Finset.mem_image.mpr
        ⟨ψ a, Finset.mem_filter.mpr ⟨hψ_small a ha_bounds, ha_cell⟩, rfl⟩
    have hcard_le_nat : (centers j).card ≤ S.cosetCard (A' j) (Γ_cell j) := by
      calc (centers j).card
          ≤ (quotImg j).card := Finset.card_image_le
        _ ≤ ((Γ_cell j).image (S.quotProj (A' j))).card := Finset.card_le_card hsub_img
        _ = S.cosetCard (A' j) (Γ_cell j) := rfl
    have h1 : ((centers j).card : ℝ) ≤ (S.cosetCard (A' j) (Γ_cell j) : ℝ) := by
      exact_mod_cast hcard_le_nat
    have h2 : (C_cos J.evalConst P S.S_G_logsum G) ^ (G - S.subDim (A' j)) ≤
        (C_cos J.evalConst P S.S_G_logsum G) ^ (g * r j) :=
      pow_le_pow_right₀ hCcos_ge1 (hr_data j).1
    exact le_trans h1 (le_trans (hA'_card j) h2)
  have hcover : ∀ a : Fin 8 → ℤ, (∀ i, 0 ≤ a i ∧ a i ≤ (R₀ : ℤ)) →
      ∃ j : Fin (N_cell G), ∃ v ∈ centers j, a - v ∈ Λ j := by
    intro a ha
    let j := S.cellIdx B M (ψ a)
    have ha_box : a ∈ box := Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (ha i)
    have ha_hit : a ∈ hitBox j := Finset.mem_filter.mpr ⟨ha_box, rfl⟩
    set y := S.quotProj (A' j) (ψ a)
    have hy_mem : y ∈ quotImg j := Finset.mem_image.mpr ⟨a, ha_hit, rfl⟩
    refine ⟨j, pickRep j y, Finset.mem_image.mpr ⟨y, hy_mem, rfl⟩, ?_⟩
    change S.quotProj (A' j) (ψ (a - pickRep j y)) = 0
    have hspec : S.quotProj (A' j) (ψ (pickRep j y)) = y := by
      dsimp only [pickRep]
      simp only [hy_mem, ↓reduceDIte]
      exact (Classical.choose_spec (hrep j y hy_mem)).2
    rw [map_sub, map_sub, hspec, sub_self]
  exact hobs (N_cell G) g (one_le_N_cell G hG) hg (C_cos J.evalConst P S.S_G_logsum G) hCcos_ge1
    R₀ (Nat.le_ceil _) Λ r (fun j => (hr_data j).2) (fun _ => le_rfl) centers hcard_centers hcover

/-! ## Theorem 1.2 (`thm:lang-silverman`) & Corollary 1.3 (`cor:combined-oai`) -/

lemma κ_LS_pos (S : PublishedArithmeticInputs) (J : Section3JetBridge S) (P : SzpiroParams)
    {g d : ℕ} (hg : 1 ≤ g) (hd : 1 ≤ d) :
    0 < κ_LS J.evalConst P S.S_G_logsum g d := by
  unfold κ_LS
  split_ifs
  · exact κ_Q_pos S J P hg
  · have hgd : 1 ≤ g * d := Nat.mul_pos hg hd
    have hκmin : 0 < κ_min J.evalConst P S.S_G_logsum (g * d) :=
      minPos_pos _ hgd fun r hr1 _ => κ_Q_pos S J P hr1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hBmax : (1 : ℝ) ≤ B_max J.evalConst P S.S_G_logsum (g * d) := one_le_B_max _ _ _ _
    have hCWR : (1 : ℝ) ≤ C_WR g d := one_le_C_WR g d hg
    positivity

lemma κ_nt_pos (S : PublishedArithmeticInputs) (J : Section3JetBridge S) (P : SzpiroParams)
    {g d : ℕ} (hg : 1 ≤ g) (hd : 1 ≤ d) :
    0 < κ_nt J.evalConst P S.S_G_logsum g d := by
  unfold κ_nt
  refine minPos_pos _ hg fun g' hg'1 _ => ?_
  have h1 := κ_LS_pos S J P hg'1 hd
  have h2 : (1 : ℝ) ≤ B_merel J.evalConst P S.S_G_logsum (g - g') d :=
    one_le_B_merel _ _ _ _ _ hd
  positivity

theorem thm_1_2_lang_silverman_of
    (hspan : ∀ {n : ℕ} (Λ : AddSubgroup (Fin n → ℤ)),
      ∃ (k₀ : ℕ) (w : Fin (subgroupCorank Λ) → (Fin n → ℤ)),
        1 ≤ k₀ ∧ ∀ u : Fin n → ℤ, ∃ (c : Fin (subgroupCorank Λ) → ℤ) (l : Fin n → ℤ),
          l ∈ Λ ∧ (k₀ : ℤ) • u = (∑ k, c k • w k) + l)
    (hobs : ∀ (N_c g : ℕ), 1 ≤ N_c → 1 ≤ g →
      ∀ (C_c : ℝ), 1 ≤ C_c →
      ∀ (R₀ : ℕ), 2 * (N_c : ℝ) * C_c ^ g ≤ (R₀ : ℝ) →
      ∀ (Λ : Fin N_c → AddSubgroup (Fin 8 → ℤ))
        (r : Fin N_c → ℕ),
        (∀ j, 1 ≤ r j) →
        (∀ j, r j ≤ subgroupCorank (Λ j)) →
        ∀ (centers : Fin N_c → Finset (Fin 8 → ℤ)),
        (∀ j, ((centers j).card : ℝ) ≤ C_c ^ (g * r j)) →
        (∀ a : Fin 8 → ℤ, (∀ i, 0 ≤ a i ∧ a i ≤ (R₀ : ℤ)) →
          ∃ j : Fin N_c, ∃ v ∈ centers j, a - v ∈ Λ j) →
        False)
    (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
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
      κ_nt J.evalConst P S.S_G_logsum g d ≤ S.hhat L pt) := by
  have hpart1 : ∀ (g₀ : ℕ), 1 ≤ g₀ → g₀ ≤ g →
      ∀ (K : S.NF), S.nfDeg K ≤ d → ∀ (A : S.AV K g₀) (L : S.SymAmple A) (pt : S.Pts A),
        S.ZarDense pt →
        κ_LS J.evalConst P S.S_G_logsum g₀ d * max (S.hFal A) 1 ≤ S.hhat L pt := by
    intro g₀ hg₀1 hg₀g K hdK A L pt hpt
    have hSzp₀ : S.LinearSzpiroHyp (8 * g₀ * d) P :=
      fun g' hg'1 hg'le => hSzp g' hg'1 (le_trans hg'le (by nlinarith))
    by_cases hd1 : d ≤ 1
    · -- d = 1: degree-1 transfer to ℚ + Proposition 5.4
      unfold κ_LS
      simp only [hd1, ↓reduceIte]
      have hdeg1 : S.nfDeg K = 1 := by have := S.nfDeg_pos K; omega
      rcases S.degOneTransfer A L pt hdeg1 with ⟨A_Q, L_Q, P_Q, hFal_eq, hhat_eq, hdense⟩
      have hSzp_Q : S.LinearSzpiroHyp (8 * g₀) P := by
        have hd_eq : d = 1 := by omega
        simpa [hd_eq] using hSzp₀
      have hQ := (prop_5_4_ls_Q_of hspan hobs S J Z P g₀ hg₀1 hSzp_Q).2 A_Q L_Q P_Q (hdense hpt)
      rw [hFal_eq, hhat_eq] at hQ
      exact hQ
    · -- d ≥ 2: Weil restriction + Zariski closure + Prop 5.4 + Merel + Lemma 5.5
      unfold κ_LS
      simp only [hd1, ↓reduceIte]
      set A₁ := S.weilRes A
      set P₁ := S.weilResPts A pt
      set L₁ := S.weilResBundle L
      have hpt_nt : pt ∉ S.torsSet A := S.zarDense_not_tors hg₀1 hpt
      have hP₁_nt : P₁ ∉ S.torsSet A₁ := by
        intro hmem
        apply hpt_nt
        rw [S.mem_torsSet] at hmem ⊢
        rcases hmem with ⟨n, hn, hzero⟩
        refine ⟨n, hn, ?_⟩
        apply (S.weilResPts A).injective
        rw [map_nsmul, map_zero]
        exact hzero
      set g₁ := S.zarClosureDim P₁ hP₁_nt
      have hg₁_pos : 1 ≤ g₁ := S.zarClosureDim_pos P₁ hP₁_nt
      have hg₁_le_dK : g₁ ≤ g₀ * S.nfDeg K := S.zarClosureDim_le P₁ hP₁_nt
      have hg₁_le : g₁ ≤ g₀ * d := le_trans hg₁_le_dK (Nat.mul_le_mul_left g₀ hdK)
      set A'₁ := S.zarClosureObj P₁ hP₁_nt
      set m' := S.zarClosureOrder P₁ hP₁_nt
      have hm'_pos : 1 ≤ m' := S.zarClosureOrder_pos P₁ hP₁_nt
      set P'₁ := S.zarClosureLift P₁ hP₁_nt
      set L'₁ := S.zarClosureRestr P₁ hP₁_nt L₁
      -- Bound m' ≤ B_max (g₀ * d) via Step 2 of Merel on A₁ / A'₁
      have hquot_sub : g₀ * S.nfDeg K - g₁ ≤ g₀ * d :=
        le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left g₀ hdK)
      have hquot_dim : 8 * (g₀ * S.nfDeg K - g₁) ≤ 8 * g₀ * d := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 8 hquot_sub
      have hm'_le_B : (m' : ℝ) ≤ B_max J.evalConst P S.S_G_logsum (g₀ * d) := by
        have h1 : (m' : ℝ) ≤ ((S.torsSet (S.zarClosureQuot P₁ hP₁_nt)).card : ℝ) := by
          exact_mod_cast S.zarClosureOrder_le_tors P₁ hP₁_nt
        have h2 := merel_step2_Q S J Z P (8 * g₀ * d) hSzp₀ hquot_dim (S.zarClosureQuot P₁ hP₁_nt)
        have h3 := B_Q_le_B_max J.evalConst P S.S_G_logsum
          (r := g₀ * S.nfDeg K - g₁) (N := g₀ * d) hquot_sub
        exact le_trans h1 (le_trans h2 h3)
      -- Apply Prop 5.4 to (A'₁, L'₁, P'₁) over ℚ
      have hSzp_g1 : S.LinearSzpiroHyp (8 * g₁) P := by
        intro g' hg'1 hg'le
        have h8 : 8 * g₁ ≤ 8 * g₀ * d := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left 8 hg₁_le
        exact hSzp₀ g' hg'1 (le_trans hg'le h8)
      have hLS_A'1 := (prop_5_4_ls_Q_of hspan hobs S J Z P g₁ hg₁_pos hSzp_g1).2
        A'₁ L'₁ P'₁ (S.zarClosureLift_dense P₁ hP₁_nt)
      have hhat_P'1 : S.hhat L'₁ P'₁ = (S.nfDeg K : ℝ) * (m' : ℝ) ^ 2 * S.hhat L pt := by
        rw [S.hhat_zarClosureRestr, S.zarClosureLift_eq, S.hhat_zsmul, S.hhat_weilResBundle]
        push_cast; ring
      rw [hhat_P'1] at hLS_A'1
      have hκmin_le : κ_min J.evalConst P S.S_G_logsum (g₀ * d) ≤ κ_Q J.evalConst P S.S_G_logsum g₁ :=
        minPos_le _ hg₁_pos hg₁_le
      have hH'_pos : 0 < max (S.hFal A'₁) 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have hstep_A'1 : κ_min J.evalConst P S.S_G_logsum (g₀ * d) * max (S.hFal A'₁) 1 ≤
          (S.nfDeg K : ℝ) * (m' : ℝ) ^ 2 * S.hhat L pt :=
        le_trans (mul_le_mul_of_nonneg_right hκmin_le (le_of_lt hH'_pos)) hLS_A'1
      -- Apply Lemma 5.5 (Weil-restriction height comparison)
      rcases lem_5_5_weil_res_height_proved S hg₀1 hd K hdK A pt hpt hP₁_nt with ⟨hCWR_ge1, hWR⟩
      have hκmin_pos : 0 < κ_min J.evalConst P S.S_G_logsum (g₀ * d) :=
        minPos_pos _ (Nat.mul_pos hg₀1 hd) fun r hr1 _ => κ_Q_pos S J P hr1
      have hCWR_pos : 0 < C_WR g₀ d := by linarith
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hBmax_ge1 : (1 : ℝ) ≤ B_max J.evalConst P S.S_G_logsum (g₀ * d) := one_le_B_max _ _ _ _
      have hden_pos : 0 < (d : ℝ) * (B_max J.evalConst P S.S_G_logsum (g₀ * d)) ^ 2 * C_WR g₀ d := by
        positivity
      -- Multiply and combine: κ_min * max(hFal A, 1) ≤ C_WR * d * B_max^2 * hhat L pt
      have hdKm2_le : (S.nfDeg K : ℝ) * (m' : ℝ) ^ 2 ≤
          (d : ℝ) * (B_max J.evalConst P S.S_G_logsum (g₀ * d)) ^ 2 := by
        have hdK_r : (S.nfDeg K : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdK
        have hm2_le : (m' : ℝ) ^ 2 ≤ (B_max J.evalConst P S.S_G_logsum (g₀ * d)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hm'_le_B 2
        exact mul_le_mul hdK_r hm2_le (by positivity) (le_of_lt hd_pos)
      have hfinal : κ_min J.evalConst P S.S_G_logsum (g₀ * d) * max (S.hFal A) 1 ≤
          ((d : ℝ) * (B_max J.evalConst P S.S_G_logsum (g₀ * d)) ^ 2 * C_WR g₀ d) * S.hhat L pt := by
        calc κ_min J.evalConst P S.S_G_logsum (g₀ * d) * max (S.hFal A) 1
            ≤ κ_min J.evalConst P S.S_G_logsum (g₀ * d) * (C_WR g₀ d * max (S.hFal A'₁) 1) :=
              mul_le_mul_of_nonneg_left hWR (le_of_lt hκmin_pos)
          _ = C_WR g₀ d * (κ_min J.evalConst P S.S_G_logsum (g₀ * d) * max (S.hFal A'₁) 1) := by ring
          _ ≤ C_WR g₀ d * ((S.nfDeg K : ℝ) * (m' : ℝ) ^ 2 * S.hhat L pt) :=
              mul_le_mul_of_nonneg_left hstep_A'1 (le_of_lt hCWR_pos)
          _ ≤ C_WR g₀ d * ((d : ℝ) * (B_max J.evalConst P S.S_G_logsum (g₀ * d)) ^ 2 * S.hhat L pt) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hdKm2_le (S.hhat_nonneg L pt)) (le_of_lt hCWR_pos)
          _ = ((d : ℝ) * (B_max J.evalConst P S.S_G_logsum (g₀ * d)) ^ 2 * C_WR g₀ d) * S.hhat L pt := by
              ring
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      linarith
  refine ⟨κ_LS_pos S J P hg hd, κ_nt_pos S J P hg hd, hpart1 g hg le_rfl, ?_⟩
  -- Part (2): non-torsion points via Zariski-closure identity component A'
  intro K hdK A L pt hnt
  set g' := S.zarClosureDim pt hnt
  have hg'1 : 1 ≤ g' := S.zarClosureDim_pos pt hnt
  have hg'g : g' ≤ g := S.zarClosureDim_le pt hnt
  set A' := S.zarClosureObj pt hnt
  set m₀ := S.zarClosureOrder pt hnt
  have hm₀_pos : 1 ≤ m₀ := S.zarClosureOrder_pos pt hnt
  set P₀ := S.zarClosureLift pt hnt
  set L' := S.zarClosureRestr pt hnt L
  have hm₀_le : (m₀ : ℝ) ≤ B_merel J.evalConst P S.S_G_logsum (g - g') d := by
    have h1 : (m₀ : ℝ) ≤ ((S.torsSet (S.zarClosureQuot pt hnt)).card : ℝ) := by
      exact_mod_cast S.zarClosureOrder_le_tors pt hnt
    by_cases hdiff : g - g' = 0
    · unfold B_merel
      simp only [hdiff, ↓reduceIte]
      have hcard1 : (S.torsSet (S.zarClosureQuot pt hnt)).card = 1 := by
        have hzero : ∀ (X : S.AV K (g - g')), (S.torsSet X).card = 1 := by
          rw [hdiff]; exact S.torsSet_zero
        exact hzero _
      rw [hcard1, Nat.cast_one] at h1
      exact h1
    · have hdiff_pos : 1 ≤ g - g' := by omega
      have hSzp_q : S.LinearSzpiroHyp (8 * (g - g') * d) P :=
        fun r hr1 hrle => hSzp r hr1
          (le_trans hrle (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 8 (Nat.sub_le g g'))))
      exact le_trans h1 (thm_1_1_merel_proved S J Z P (g - g') d hdiff_pos hd hSzp_q K hdK _)
  have hP₀ := hpart1 g' hg'1 hg'g K hdK A' L' P₀ (S.zarClosureLift_dense pt hnt)
  have hhat_eq : S.hhat L' P₀ = (m₀ : ℝ) ^ 2 * S.hhat L pt := by
    rw [S.hhat_zarClosureRestr, S.zarClosureLift_eq, S.hhat_zsmul]
    push_cast; rfl
  rw [hhat_eq] at hP₀
  have hB_ge1 : (1 : ℝ) ≤ B_merel J.evalConst P S.S_G_logsum (g - g') d :=
    one_le_B_merel _ _ _ _ _ hd
  have hB2_pos : 0 < (B_merel J.evalConst P S.S_G_logsum (g - g') d) ^ 2 := by positivity
  have hm2_le : (m₀ : ℝ) ^ 2 ≤ (B_merel J.evalConst P S.S_G_logsum (g - g') d) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hm₀_le 2
  have hstep : κ_LS J.evalConst P S.S_G_logsum g' d /
      (B_merel J.evalConst P S.S_G_logsum (g - g') d) ^ 2 * max (S.hFal A') 1 ≤ S.hhat L pt := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB2_pos]
    calc κ_LS J.evalConst P S.S_G_logsum g' d * max (S.hFal A') 1
        ≤ (m₀ : ℝ) ^ 2 * S.hhat L pt := hP₀
      _ ≤ (B_merel J.evalConst P S.S_G_logsum (g - g') d) ^ 2 * S.hhat L pt :=
          mul_le_mul_of_nonneg_right hm2_le (S.hhat_nonneg L pt)
      _ = S.hhat L pt * (B_merel J.evalConst P S.S_G_logsum (g - g') d) ^ 2 := mul_comm _ _
  have hκnt_le : κ_nt J.evalConst P S.S_G_logsum g d ≤
      κ_LS J.evalConst P S.S_G_logsum g' d /
        (B_merel J.evalConst P S.S_G_logsum (g - g') d) ^ 2 :=
    minPos_le _ hg'1 hg'g
  have hH'_ge1 : 1 ≤ max (S.hFal A') 1 := le_max_right _ _
  have hmain : κ_nt J.evalConst P S.S_G_logsum g d * max (S.hFal A') 1 ≤ S.hhat L pt :=
    le_trans (mul_le_mul_of_nonneg_right hκnt_le (by linarith)) hstep
  refine ⟨hmain, ?_⟩
  have hκnt_nn : 0 ≤ κ_nt J.evalConst P S.S_G_logsum g d := le_of_lt (κ_nt_pos S J P hg hd)
  calc κ_nt J.evalConst P S.S_G_logsum g d
      = κ_nt J.evalConst P S.S_G_logsum g d * 1 := (mul_one _).symm
    _ ≤ κ_nt J.evalConst P S.S_G_logsum g d * max (S.hFal A') 1 :=
        mul_le_mul_of_nonneg_left hH'_ge1 hκnt_nn
    _ ≤ S.hhat L pt := hmain

/-- **Corollary 1.3 (`cor:combined-oai`)**: Consequence via UNREFEREED `CompanionSzpiroOAI26`. -/
theorem cor_1_3_combined_oai_of
    (hspan : ∀ {n : ℕ} (Λ : AddSubgroup (Fin n → ℤ)),
      ∃ (k₀ : ℕ) (w : Fin (subgroupCorank Λ) → (Fin n → ℤ)),
        1 ≤ k₀ ∧ ∀ u : Fin n → ℤ, ∃ (c : Fin (subgroupCorank Λ) → ℤ) (l : Fin n → ℤ),
          l ∈ Λ ∧ (k₀ : ℤ) • u = (∑ k, c k • w k) + l)
    (hobs : ∀ (N_c g : ℕ), 1 ≤ N_c → 1 ≤ g →
      ∀ (C_c : ℝ), 1 ≤ C_c →
      ∀ (R₀ : ℕ), 2 * (N_c : ℝ) * C_c ^ g ≤ (R₀ : ℝ) →
      ∀ (Λ : Fin N_c → AddSubgroup (Fin 8 → ℤ))
        (r : Fin N_c → ℕ),
        (∀ j, 1 ≤ r j) →
        (∀ j, r j ≤ subgroupCorank (Λ j)) →
        ∀ (centers : Fin N_c → Finset (Fin 8 → ℤ)),
        (∀ j, ((centers j).card : ℝ) ≤ C_c ^ (g * r j)) →
        (∀ a : Fin 8 → ℤ, (∀ i, 0 ≤ a i ∧ a i ≤ (R₀ : ℤ)) →
          ∃ j : Fin N_c, ∃ v ∈ centers j, a - v ∈ Λ j) →
        False)
    (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (Z : ZarhinBundleBridge S)
    (hOAI : S.CompanionSzpiroOAI26)
    (g d : ℕ) (hg : 1 ≤ g) (hd : 1 ≤ d) :
    ∃ (B κ κ_n : ℝ), 0 < κ ∧ 0 < κ_n ∧
      (∀ (K : S.NF), S.nfDeg K ≤ d → ∀ (A : S.AV K g), ((S.torsSet A).card : ℝ) ≤ B) ∧
      (∀ (K : S.NF), S.nfDeg K ≤ d → ∀ (A : S.AV K g) (L : S.SymAmple A) (pt : S.Pts A),
        S.ZarDense pt → κ * max (S.hFal A) 1 ≤ S.hhat L pt) ∧
      (∀ (K : S.NF), S.nfDeg K ≤ d → ∀ (A : S.AV K g) (L : S.SymAmple A) (pt : S.Pts A)
        (hnt : pt ∉ S.torsSet A),
        κ_n * max (S.hFal (S.zarClosureObj pt hnt)) 1 ≤ S.hhat L pt ∧ κ_n ≤ S.hhat L pt) := by
  rcases hOAI with ⟨C2, hC2_pos, hbound⟩
  let P : SzpiroParams :=
    { C1Q := fun g' => ((g' : ℝ) + 1) / 2
      C2 := C2
      hC1Q_pos := fun g' _ => by positivity
      hC2_pos := hC2_pos }
  have hSzp : S.LinearSzpiroHyp (8 * g * d) P := by
    intro g' hg'1 _ A
    have h1 := hbound g' hg'1 A
    have hsub : S.B_mult A ∪ S.B_pg A ⊆ S.badPrimes A :=
      Finset.union_subset (S.B_mult_sub A) (S.B_pg_sub A)
    have hsum_le : S.S_mult A + S.S_pg A ≤ ∑ p ∈ S.badPrimes A, Real.log (p : ℝ) := by
      unfold PublishedArithmeticInputs.S_mult PublishedArithmeticInputs.S_pg
      rw [← Finset.sum_union (S.B_mult_pg_disj A)]
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have hp2 := S.bad_prime_ge_two A p hp
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hc_nn : (0 : ℝ) ≤ ((g' : ℝ) + 1) / 2 := by positivity
    calc S.hFal A
        ≤ ((g' : ℝ) + 1) / 2 * (S.S_mult A + S.S_pg A) + C2 g' := h1
      _ ≤ ((g' : ℝ) + 1) / 2 * (∑ p ∈ S.badPrimes A, Real.log (p : ℝ)) + C2 g' := by
          linarith [mul_le_mul_of_nonneg_left hsum_le hc_nn]
  have hmerel := thm_1_1_merel_proved S J Z P g d hg hd hSzp
  rcases thm_1_2_lang_silverman_of hspan hobs S J Z P g d hg hd hSzp with
    ⟨hκ_pos, hκnt_pos, hls1, hls2⟩
  exact ⟨B_merel J.evalConst P S.S_G_logsum g d,
    κ_LS J.evalConst P S.S_G_logsum g d,
    κ_nt J.evalConst P S.S_G_logsum g d,
    hκ_pos, hκnt_pos, hmerel, hls1, hls2⟩

end MerelLS
