/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import MerelLS.Defs.Core
public import MerelLS.Proofs.SlopeFloor
public import MerelLS.Proofs.MasterEval

/-! # Section 4.2 & 4.3: Proposition 4.4, Theorem 1.1 (Higher-Dimensional Merel), and Corollary 4.5

Proves:
- Structural helper lemmas for `maxFin`, `maxPos`, `minPos`, `B_0`, `B_Q`, `B_merel`, `B_max`, `κ_min`,
- `prop_4_4_tors_coset_proved` (Proposition 4.4 uniform cell-coset bound for torsion),
- Pure group-theoretic coset-fiber product bound for torsion subgroups,
- `thm_1_1_merel_proved` (Theorem 1.1 three-step proof: strong induction with minimal-polarization
  cancellation, outer Zarhin's trick, and Weil restriction),
- `cor_4_5_bdd_deg_tors_proved` (Corollary 4.5 bounded-degree torsion points). -/

@[expose] public section
noncomputable section

namespace MerelLS

open Real Finset

/-! ## Helper Lemmas for Structural-Recursion Bounds -/

lemma le_maxFin : ∀ {n : ℕ} (f : Fin n → ℝ) (i : Fin n), f i ≤ maxFin f
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i => by
    refine Fin.lastCases ?_ ?_ i
    · exact le_max_right _ _
    · intro j
      exact le_trans (le_maxFin (fun k => f k.castSucc) j) (le_max_left _ _)

lemma le_maxPos (f : ℕ → ℝ) : ∀ {r n : ℕ}, 1 ≤ r → r ≤ n → f r ≤ maxPos f n
  | _, 0, hr1, hrn => by omega
  | r, 1, hr1, hrn => by
    have : r = 1 := by omega
    subst this; exact le_rfl
  | r, n + 2, hr1, hrn => by
    unfold maxPos
    by_cases h : r = n + 2
    · subst h; exact le_max_right _ _
    · exact le_trans (le_maxPos f hr1 (by omega)) (le_max_left _ _)

lemma minPos_le (f : ℕ → ℝ) : ∀ {r n : ℕ}, 1 ≤ r → r ≤ n → minPos f n ≤ f r
  | _, 0, hr1, hrn => by omega
  | r, 1, hr1, hrn => by
    have : r = 1 := by omega
    subst this; exact le_rfl
  | r, n + 2, hr1, hrn => by
    unfold minPos
    by_cases h : r = n + 2
    · subst h; exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (minPos_le f hr1 (by omega))

lemma minPos_pos (f : ℕ → ℝ) : ∀ {n : ℕ}, 1 ≤ n → (∀ r, 1 ≤ r → r ≤ n → 0 < f r) → 0 < minPos f n
  | 0, hn, _ => by omega
  | 1, _, hf => hf 1 le_rfl le_rfl
  | n + 2, _, hf => by
    unfold minPos
    exact lt_min (minPos_pos f (by omega) (fun r hr1 hrn => hf r hr1 (by omega)))
      (hf (n + 2) (by omega) le_rfl)

lemma B_0_vec_eq_B_0 {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (SG : ℕ → ℝ) : ∀ (r : ℕ) (i : Fin (r + 1)),
    B_0_vec E P SG r i = B_0 E P SG i.val
  | 0, i => by
    have hi : i.val = 0 := by omega
    rw [hi]; rfl
  | r + 1, i => by
    by_cases h : i.val ≤ r
    · have h1 : B_0_vec E P SG (r + 1) i = B_0_vec E P SG r ⟨i.val, Nat.lt_succ_of_le h⟩ := by
        simp only [B_0_vec, h, ↓reduceDIte]
      rw [h1]
      exact B_0_vec_eq_B_0 E P SG r ⟨i.val, Nat.lt_succ_of_le h⟩
    · have hi : i.val = r + 1 := by omega
      have hfin : i = Fin.last (r + 1) := Fin.ext hi
      subst hfin
      rfl

lemma B_0_zero {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams) (SG : ℕ → ℝ) :
    B_0 E P SG 0 = 1 := rfl

lemma B_0_succ {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams) (SG : ℕ → ℝ) (r : ℕ) :
    B_0 E P SG (r + 1) =
      (N_cell (r + 1) : ℝ) *
        maxFin (fun j : Fin (r + 1) =>
          (K_star E P SG (r + 1)) ^ (r + 1 - j.val) * B_0 E P SG j.val) := by
  have h1 : B_0 E P SG (r + 1) =
      (N_cell (r + 1) : ℝ) *
        maxFin (fun j : Fin (r + 1) =>
          (K_star E P SG (r + 1)) ^ (r + 1 - j.val) * B_0_vec E P SG r j) := by
    simp only [B_0, B_0_vec, Fin.val_last, show ¬ (r + 1 ≤ r) by omega, ↓reduceDIte]
  rw [h1]
  congr 1; congr 1; funext j
  rw [B_0_vec_eq_B_0]

lemma one_le_N_cell (g : ℕ) (hg : 1 ≤ g) : 1 ≤ N_cell g := by
  unfold N_cell
  exact Nat.one_le_pow g _ (by nlinarith)

lemma one_le_K_star {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (SG : ℕ → ℝ) (g : ℕ) : 1 ≤ K_star E P SG g := by
  unfold K_star C_cell
  have h1 : (1 : ℝ) ≤ max (max 1 (E.N_thresh g)) (E.C_eval g) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (1 : ℝ) ≤ max 1 (Ξ_bound D_G P SG g) := le_max_left _ _
  nlinarith

lemma one_le_B_0 {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (SG : ℕ → ℝ) : ∀ r : ℕ, 1 ≤ B_0 E P SG r
  | 0 => le_rfl
  | r + 1 => by
    rw [B_0_succ]
    have hN : (1 : ℝ) ≤ (N_cell (r + 1) : ℝ) := by exact_mod_cast one_le_N_cell (r + 1) (by omega)
    have h0 : (1 : ℝ) ≤ (K_star E P SG (r + 1)) ^ (r + 1 - 0) * B_0 E P SG 0 := by
      rw [B_0_zero, mul_one]
      exact one_le_pow₀ (one_le_K_star E P SG (r + 1))
    have hmax := le_maxFin
      (fun j : Fin (r + 1) => (K_star E P SG (r + 1)) ^ (r + 1 - j.val) * B_0 E P SG j.val)
      ⟨0, Nat.succ_pos r⟩
    have hge1 : (1 : ℝ) ≤ maxFin _ := le_trans h0 hmax
    nlinarith

lemma one_le_B_Q {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (SG : ℕ → ℝ) : ∀ g' : ℕ, 1 ≤ B_Q E P SG g'
  | 0 => le_rfl
  | g' + 1 => by
    unfold B_Q
    exact Real.one_le_rpow (one_le_B_0 E P SG (8 * (g' + 1))) (by norm_num)

lemma one_le_B_merel {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (SG : ℕ → ℝ) (g d : ℕ) (hd : 1 ≤ d) : 1 ≤ B_merel E P SG g d := by
  unfold B_merel
  split_ifs
  · exact le_rfl
  · exact le_trans (one_le_B_Q E P SG (g * 1)) (le_maxPos (fun r => B_Q E P SG (g * r)) le_rfl hd)

lemma one_le_B_max {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (SG : ℕ → ℝ) (N : ℕ) : 1 ≤ B_max E P SG N :=
  le_max_left _ _

lemma B_Q_le_B_max {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (SG : ℕ → ℝ) {r N : ℕ} (hrN : r ≤ N) : B_Q E P SG r ≤ B_max E P SG N := by
  unfold B_max
  cases r with
  | zero => exact le_max_left _ _
  | succ r' =>
    exact le_trans (le_maxPos (fun k => B_Q E P SG k) (Nat.succ_pos r') hrN) (le_max_right _ _)

/-! ## Proposition 4.4 (`prop:tors-coset`) -/

theorem prop_4_4_tors_coset_proved (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (P : SzpiroParams) {g : ℕ} (hg : 1 ≤ g) (hSzp : S.LinearSzpiroHyp g P)
    (A : S.AV S.Q g) (j : Fin (N_cell g)) :
    ∃ A' : S.ProperSubAV A,
      S.cosetRatio A (S.minBundle A)
        ((S.torsSet A).filter (fun x => S.cellIdx A (S.minBundle A) x = j)) A' ≤
        K_star J.evalConst P S.S_G_logsum g := by
  set Γ_j := (S.torsSet A).filter (fun x => S.cellIdx A (S.minBundle A) x = j)
  by_cases hne : Γ_j.Nonempty
  · have hcell : ∀ y ∈ Γ_j, S.cellIdx A (S.minBundle A) y = j :=
      fun y hy => (Finset.mem_filter.mp hy).2
    have hsmall : ∀ y ∈ Γ_j,
        S.hhat (S.minBundle A) y ≤ J.evalConst.c_sm g * S.Δ_tot A (S.minBundle A) := by
      intro y hy
      rw [S.hhat_tors (S.minBundle A) (Finset.mem_filter.mp hy).1]
      have hcsm := J.evalConst.c_sm_pos S.D_G_pos hg
      have hΔ : 0 ≤ S.Δ_tot A (S.minBundle A) := by
        have h1 := (prop_4_2_slope_floor_proved S P hg hSzp A (S.minBundle A))
        have hH : (0 : ℝ) ≤ max (S.hFal A) 1 := le_trans (by norm_num) (le_max_right _ _)
        exact le_trans (mul_nonneg (le_of_lt h1.1) hH) h1.2
      exact mul_nonneg (le_of_lt hcsm) hΔ
    rcases prop_3_1_master_eval_proved S J hg A (S.minBundle A) Γ_j j hne hcell hsmall with ⟨A', hA'⟩
    refine ⟨A', le_trans hA' ?_⟩
    have hcor := cor_4_3_min_pol_ratio_proved S P hg hSzp A
    unfold K_star C_cell
    have hC_ge1 : (1 : ℝ) ≤ max (max 1 (J.evalConst.N_thresh g)) (J.evalConst.C_eval g) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hN_le : J.evalConst.N_thresh g ≤
        max (max 1 (J.evalConst.N_thresh g)) (J.evalConst.C_eval g) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hCe_le : J.evalConst.C_eval g ≤
        max (max 1 (J.evalConst.N_thresh g)) (J.evalConst.C_eval g) :=
      le_max_right _ _
    have hM_ge1 : (1 : ℝ) ≤ max 1 (Ξ_bound S.D_G P S.S_G_logsum g) := le_max_left _ _
    have hXi_le : (max (S.hFal A) 1 + Real.log (S.h0 (S.minBundle A) : ℝ)) /
        S.Δ_tot A (S.minBundle A) ≤ max 1 (Ξ_bound S.D_G P S.S_G_logsum g) :=
      le_trans hcor (le_max_right _ _)
    apply max_le
    · calc J.evalConst.N_thresh g
          ≤ max (max 1 (J.evalConst.N_thresh g)) (J.evalConst.C_eval g) * 1 := by linarith
        _ ≤ max (max 1 (J.evalConst.N_thresh g)) (J.evalConst.C_eval g) *
            max 1 (Ξ_bound S.D_G P S.S_G_logsum g) :=
          mul_le_mul_of_nonneg_left hM_ge1 (by linarith)
    · have hCe_nn : 0 ≤ J.evalConst.C_eval g := le_of_lt (J.evalConst.C_eval_pos S.D_G_pos hg)
      have hrat_nn : 0 ≤ (max (S.hFal A) 1 + Real.log (S.h0 (S.minBundle A) : ℝ)) /
          S.Δ_tot A (S.minBundle A) := by
        have hH : 0 ≤ max (S.hFal A) 1 := le_trans (by norm_num) (le_max_right _ _)
        have hl : 0 ≤ Real.log (S.h0 (S.minBundle A) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast S.h0_pos _)
        have hΔ : 0 < S.Δ_tot A (S.minBundle A) := by
          have h1 := prop_4_2_slope_floor_proved S P hg hSzp A (S.minBundle A)
          have hHpos : 0 < max (S.hFal A) 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
          exact lt_of_lt_of_le (mul_pos h1.1 hHpos) h1.2
        exact div_nonneg (by linarith) (le_of_lt hΔ)
      exact mul_le_mul hCe_le hXi_le hrat_nn (by linarith)
  · -- Empty cell: take A' = {0}, cosetCard = 0, cosetRatio = 0 ≤ K_star
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨S.zeroSub A (by omega), ?_⟩
    rw [hne]
    unfold PublishedArithmeticInputs.cosetRatio PublishedArithmeticInputs.cosetCard
    simp only [Finset.image_empty, Finset.card_empty, Nat.cast_zero, zero_mul, zero_div]
    have hdim := S.subDim_zeroSub A (by omega)
    have hexp_ne : (1 : ℝ) / ((g - S.subDim (S.zeroSub A (by omega)) : ℕ) : ℝ) ≠ 0 := by
      rw [hdim, Nat.sub_zero]
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
      positivity
    rw [Real.zero_rpow hexp_ne]
    linarith [one_le_K_star J.evalConst P S.S_G_logsum g]

/-! ## Pure Group-Theoretic Coset-Fiber Product Bound for Torsion -/

private lemma tors_coset_fiber_bound (S : PublishedArithmeticInputs) {g : ℕ}
    (A : S.AV S.Q g) (A' : S.ProperSubAV A) (Γ : Finset (S.Pts A))
    (hΓ : Γ ⊆ S.torsSet A) :
    Γ.card ≤ S.cosetCard A' Γ * (S.torsSet (S.subObj A')).card := by
  classical
  let _ := S.ptsGroup A
  let _ := S.ptsGroup (S.subObj A')
  let _ := S.ptsGroup (S.quotObj A')
  unfold PublishedArithmeticInputs.cosetCard
  rw [Finset.card_eq_sum_card_fiberwise (f := S.quotProj A') (t := Γ.image (S.quotProj A'))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  calc ∑ y ∈ Γ.image (S.quotProj A'), (Γ.filter (fun x => S.quotProj A' x = y)).card
      ≤ ∑ _y ∈ Γ.image (S.quotProj A'), (S.torsSet (S.subObj A')).card := by
        apply Finset.sum_le_sum
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x₀, hx₀, rfl⟩
        -- Map each x in the fiber to the unique z ∈ torsSet (subObj A') with subIncl z = x - x₀
        have hlift : ∀ x ∈ Γ.filter (fun x => S.quotProj A' x = S.quotProj A' x₀),
            ∃ z ∈ S.torsSet (S.subObj A'), S.subIncl A' z = x - x₀ := by
          intro x hx
          have hxΓ : x ∈ Γ := (Finset.mem_filter.mp hx).1
          have hfeq : S.quotProj A' x = S.quotProj A' x₀ := (Finset.mem_filter.mp hx).2
          have hker : S.quotProj A' (x - x₀) = 0 := by rw [map_sub, hfeq, sub_self]
          rcases (S.quotProj_ker A' (x - x₀)).mp hker with ⟨z, hz⟩
          refine ⟨z, ?_, hz⟩
          rw [S.mem_torsSet]
          rcases (S.mem_torsSet x).mp (hΓ hxΓ) with ⟨n₁, hn₁, hx1⟩
          rcases (S.mem_torsSet x₀).mp (hΓ hx₀) with ⟨n₂, hn₂, hx2⟩
          refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
          apply S.subIncl_injective A'
          rw [map_nsmul, map_zero, hz, smul_sub]
          have ha : (n₁ * n₂) • x = 0 := by rw [mul_comm, mul_nsmul', hx1, smul_zero]
          have hb : (n₁ * n₂) • x₀ = 0 := by rw [mul_nsmul', hx2, smul_zero]
          rw [ha, hb, sub_self]
        -- Therefore fiber card ≤ (torsSet (subObj A')).card via image of z ↦ x₀ + subIncl z
        have hsub : Γ.filter (fun x => S.quotProj A' x = S.quotProj A' x₀) ⊆
            (S.torsSet (S.subObj A')).image (fun z => x₀ + S.subIncl A' z) := by
          intro x hx
          rcases hlift x hx with ⟨z, hz_mem, hz_eq⟩
          exact Finset.mem_image.mpr ⟨z, hz_mem, by rw [hz_eq]; abel⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    _ = (Γ.image (S.quotProj A')).card * (S.torsSet (S.subObj A')).card := by simp

/-! ## Theorem 1.1 (`thm:merel`) — Three-Step Proof -/

/-- Step 1 of Theorem 1.1: strong induction on dimension `r ≤ R_max` over `ℚ` with
exact minimal-polarization cancellation. -/
lemma merel_step1_ind (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (P : SzpiroParams) (R_max : ℕ) (hSzp : S.LinearSzpiroHyp R_max P) :
    ∀ r : ℕ, r ≤ R_max → ∀ A : S.AV S.Q r,
      ((S.torsSet A).card : ℝ) ≤
        (S.h0 (S.minBundle A) : ℝ) * B_0 J.evalConst P S.S_G_logsum r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr_le A
    cases r with
    | zero =>
      rw [S.torsSet_zero A, S.h0_zero (S.minBundle A), B_0_zero]
      norm_num
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hSzp_m : S.LinearSzpiroHyp (m + 1) P :=
        fun g' hg1 hgle => hSzp g' hg1 (le_trans hgle hr_le)
      -- Partition torsSet A into N_cell (m + 1) archimedean cells
      have hpart : (S.torsSet A).card =
          ∑ j : Fin (N_cell (m + 1)),
            ((S.torsSet A).filter (fun x => S.cellIdx A (S.minBundle A) x = j)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := S.cellIdx A (S.minBundle A))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [hpart, Nat.cast_sum, B_0_succ]
      set M_max := maxFin (fun j : Fin (m + 1) =>
        (K_star J.evalConst P S.S_G_logsum (m + 1)) ^ (m + 1 - j.val) *
          B_0 J.evalConst P S.S_G_logsum j.val)
      have hcell_bound : ∀ j : Fin (N_cell (m + 1)),
          (((S.torsSet A).filter (fun x => S.cellIdx A (S.minBundle A) x = j)).card : ℝ) ≤
            (S.h0 (S.minBundle A) : ℝ) * M_max := by
        intro j
        set Γ_j := (S.torsSet A).filter (fun x => S.cellIdx A (S.minBundle A) x = j)
        rcases prop_4_4_tors_coset_proved S J P hm1 hSzp_m A j with ⟨A', hratio⟩
        set r_j := S.subDim A'
        have hr_j_lt : r_j < m + 1 := S.subDim_lt A'
        set c := m + 1 - r_j
        have hc_pos : 1 ≤ c := by omega
        -- Raise cosetRatio ≤ K_star to power c
        have hcoset_le : (S.cosetCard A' Γ_j : ℝ) * (S.h0 (S.subRestr A' (S.minBundle A)) : ℝ) /
            (S.h0 (S.minBundle A) : ℝ) ≤
            (K_star J.evalConst P S.S_G_logsum (m + 1)) ^ c := by
          unfold PublishedArithmeticInputs.cosetRatio at hratio
          set X : ℝ := ((S.cosetCard A' Γ_j : ℝ) *
            (S.h0 (S.subRestr A' (S.minBundle A)) : ℝ)) / (S.h0 (S.minBundle A) : ℝ)
          have hX_nn : 0 ≤ X := by positivity
          have hc_pos_r : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hX_nn _) hratio (le_of_lt hc_pos_r)
          rw [← Real.rpow_mul hX_nn] at hpow
          have hone : (1 : ℝ) / (c : ℝ) * (c : ℝ) = 1 := by field_simp [ne_of_gt hc_pos_r]
          rw [hone, Real.rpow_one, Real.rpow_natCast] at hpow
          exact hpow
        have hhA_pos : (0 : ℝ) < (S.h0 (S.minBundle A) : ℝ) := by exact_mod_cast S.h0_pos _
        have hhA'_pos : (0 : ℝ) < (S.h0 (S.subRestr A' (S.minBundle A)) : ℝ) := by
          exact_mod_cast S.h0_pos _
        have hcoset_bound : (S.cosetCard A' Γ_j : ℝ) ≤
            ((S.h0 (S.minBundle A) : ℝ) / (S.h0 (S.subRestr A' (S.minBundle A)) : ℝ)) *
              (K_star J.evalConst P S.S_G_logsum (m + 1)) ^ c := by
          rw [div_le_iff₀ hhA_pos] at hcoset_le
          rw [div_mul_eq_mul_div, le_div_iff₀ hhA'_pos]
          linarith
        -- Apply fiber-coset product bound + IH on subObj A' + minimal-polarization cancellation
        have hfib : (Γ_j.card : ℝ) ≤ (S.cosetCard A' Γ_j : ℝ) * ((S.torsSet (S.subObj A')).card : ℝ) := by
          exact_mod_cast tors_coset_fiber_bound S A A' Γ_j (Finset.filter_subset _ _)
        have hih := ih r_j hr_j_lt (by omega) (S.subObj A')
        have hcancel : (S.h0 (S.minBundle (S.subObj A')) : ℝ) ≤
            (S.h0 (S.subRestr A' (S.minBundle A)) : ℝ) := by
          exact_mod_cast S.minBundle_le (S.subObj A') (S.subRestr A' (S.minBundle A))
        have hB0_nn : 0 ≤ B_0 J.evalConst P S.S_G_logsum r_j :=
          le_trans (by norm_num) (one_le_B_0 J.evalConst P S.S_G_logsum r_j)
        have hK_nn : 0 ≤ (K_star J.evalConst P S.S_G_logsum (m + 1)) ^ c := by
          have := one_le_K_star J.evalConst P S.S_G_logsum (m + 1)
          positivity
        have hstep1 : (Γ_j.card : ℝ) ≤
            ((S.h0 (S.minBundle A) : ℝ) / (S.h0 (S.subRestr A' (S.minBundle A)) : ℝ)) *
              (K_star J.evalConst P S.S_G_logsum (m + 1)) ^ c *
              ((S.h0 (S.minBundle (S.subObj A')) : ℝ) * B_0 J.evalConst P S.S_G_logsum r_j) := by
          exact le_trans hfib (mul_le_mul hcoset_bound hih (Nat.cast_nonneg _) (by positivity))
        have hstep2 :
            ((S.h0 (S.minBundle A) : ℝ) / (S.h0 (S.subRestr A' (S.minBundle A)) : ℝ)) *
              (K_star J.evalConst P S.S_G_logsum (m + 1)) ^ c *
              ((S.h0 (S.minBundle (S.subObj A')) : ℝ) * B_0 J.evalConst P S.S_G_logsum r_j) ≤
            (S.h0 (S.minBundle A) : ℝ) *
              ((K_star J.evalConst P S.S_G_logsum (m + 1)) ^ c * B_0 J.evalConst P S.S_G_logsum r_j) := by
          have hfrac_le : (S.h0 (S.minBundle (S.subObj A')) : ℝ) /
              (S.h0 (S.subRestr A' (S.minBundle A)) : ℝ) ≤ 1 :=
            (div_le_one hhA'_pos).mpr hcancel
          have hrew : ((S.h0 (S.minBundle A) : ℝ) / (S.h0 (S.subRestr A' (S.minBundle A)) : ℝ)) *
                (K_star J.evalConst P S.S_G_logsum (m + 1)) ^ c *
                ((S.h0 (S.minBundle (S.subObj A')) : ℝ) * B_0 J.evalConst P S.S_G_logsum r_j) =
              ((S.h0 (S.minBundle (S.subObj A')) : ℝ) /
                (S.h0 (S.subRestr A' (S.minBundle A)) : ℝ)) *
              ((S.h0 (S.minBundle A) : ℝ) *
                ((K_star J.evalConst P S.S_G_logsum (m + 1)) ^ c *
                  B_0 J.evalConst P S.S_G_logsum r_j)) := by ring
          rw [hrew]
          have hpos_rhs : 0 ≤ (S.h0 (S.minBundle A) : ℝ) *
              ((K_star J.evalConst P S.S_G_logsum (m + 1)) ^ c *
                B_0 J.evalConst P S.S_G_logsum r_j) := by positivity
          calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hfrac_le hpos_rhs
            _ = _ := one_mul _
        have hle_M : (K_star J.evalConst P S.S_G_logsum (m + 1)) ^ c *
            B_0 J.evalConst P S.S_G_logsum r_j ≤ M_max :=
          le_maxFin (fun k : Fin (m + 1) =>
            (K_star J.evalConst P S.S_G_logsum (m + 1)) ^ (m + 1 - k.val) *
              B_0 J.evalConst P S.S_G_logsum k.val) ⟨r_j, hr_j_lt⟩
        exact le_trans (le_trans hstep1 hstep2)
          (mul_le_mul_of_nonneg_left hle_M (le_of_lt hhA_pos))
      calc ∑ j : Fin (N_cell (m + 1)),
              (((S.torsSet A).filter (fun x => S.cellIdx A (S.minBundle A) x = j)).card : ℝ)
          ≤ ∑ _j : Fin (N_cell (m + 1)), ((S.h0 (S.minBundle A) : ℝ) * M_max) :=
            Finset.sum_le_sum fun j _ => hcell_bound j
        _ = (S.h0 (S.minBundle A) : ℝ) * ((N_cell (m + 1) : ℝ) * M_max) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Step 2 of Theorem 1.1: outer Zarhin's trick eliminating `h^0(A, M_A)` over `ℚ` (eq. (4.11)). -/
lemma merel_step2_Q (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (Z : ZarhinBundleBridge S) (P : SzpiroParams)
    (R_max : ℕ) (hSzp : S.LinearSzpiroHyp R_max P)
    {g' : ℕ} (hg' : 8 * g' ≤ R_max) (A : S.AV S.Q g') :
    ((S.torsSet A).card : ℝ) ≤ B_Q J.evalConst P S.S_G_logsum g' := by
  cases g' with
  | zero =>
    rw [S.torsSet_zero A]
    simp [B_Q]
  | succ k =>
    have hZ_h0 : S.h0 (S.minBundle (S.zarhinObj A)) = 1 := by
      have h1 := S.minBundle_le (S.zarhinObj A) (Z.zarhinBundle (S.minBundle A))
      rw [Z.h0_zarhinBundle] at h1
      have h2 := S.h0_pos (S.minBundle (S.zarhinObj A))
      omega
    have hstep1 := merel_step1_ind S J P R_max hSzp (8 * (k + 1)) hg' (S.zarhinObj A)
    rw [hZ_h0, Nat.cast_one, one_mul] at hstep1
    have hembed : ((S.torsSet A).card : ℝ) ^ (4 : ℕ) ≤ ((S.torsSet (S.zarhinObj A)).card : ℝ) := by
      exact_mod_cast S.tors_zarhin_embed A
    have h4 : ((S.torsSet A).card : ℝ) ^ (4 : ℕ) ≤ B_0 J.evalConst P S.S_G_logsum (8 * (k + 1)) :=
      le_trans hembed hstep1
    unfold B_Q
    have hcard_nn : (0 : ℝ) ≤ ((S.torsSet A).card : ℝ) := Nat.cast_nonneg _
    have hpow := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcard_nn] at hpow
    push_cast at hpow
    norm_num at hpow
    exact hpow

/-- Helper: Weil restriction preserves torsion cardinality (`A(K)_tors ≅ Res_{K/ℚ}(A)(ℚ)_tors`). -/
lemma weilRes_tors_card (S : PublishedArithmeticInputs) {K : S.NF} {g : ℕ} (A : S.AV K g) :
    (S.torsSet A).card = (S.torsSet (S.weilRes A)).card := by
  let _ := S.ptsGroup A
  let _ := S.ptsGroup (S.weilRes A)
  refine Finset.card_bij (fun x _ => S.weilResPts A x) ?_ ?_ ?_
  · intro x hx
    rw [S.mem_torsSet] at hx ⊢
    rcases hx with ⟨n, hn, hnx⟩
    exact ⟨n, hn, by rw [← map_nsmul, hnx, map_zero]⟩
  · intro x₁ _ x₂ _ h
    exact (S.weilResPts A).injective h
  · intro y hy
    refine ⟨(S.weilResPts A).symm y, ?_, (S.weilResPts A).apply_symm_apply y⟩
    rw [S.mem_torsSet] at hy ⊢
    rcases hy with ⟨n, hn, hny⟩
    refine ⟨n, hn, ?_⟩
    apply (S.weilResPts A).injective
    rw [map_nsmul, map_zero, (S.weilResPts A).apply_symm_apply, hny]

/-- **Theorem 1.1 (`thm:merel`)**: Higher-Dimensional Merel Uniform Torsion Boundedness. -/
theorem thm_1_1_merel_proved (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (Z : ZarhinBundleBridge S) (P : SzpiroParams)
    (g d : ℕ) (hg : 1 ≤ g) (_hd : 1 ≤ d)
    (hSzp : S.LinearSzpiroHyp (8 * g * d) P) :
    ∀ (K : S.NF), S.nfDeg K ≤ d → ∀ (A : S.AV K g),
      ((S.torsSet A).card : ℝ) ≤ B_merel J.evalConst P S.S_G_logsum g d := by
  intro K hdK A
  rw [weilRes_tors_card S A]
  have hdim_le : 8 * (g * S.nfDeg K) ≤ 8 * g * d := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left g hdK)
  have hQ := merel_step2_Q S J Z P (8 * g * d) hSzp hdim_le (S.weilRes A)
  unfold B_merel
  simp only [show g ≠ 0 by omega, ↓reduceIte]
  exact le_trans hQ (le_maxPos (fun r => B_Q J.evalConst P S.S_G_logsum (g * r))
    (S.nfDeg_pos K) hdK)

/-- **Corollary 4.5 (`cor:bdd-deg-tors`)**: Bounded-degree torsion points. -/
theorem cor_4_5_bdd_deg_tors_proved (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    (Z : ZarhinBundleBridge S) (P : SzpiroParams)
    (g d d' : ℕ) (hg : 1 ≤ g) (hd : 1 ≤ d) (hd' : 1 ≤ d')
    (hSzp : S.LinearSzpiroHyp (8 * g * d * d') P) :
    ∀ (K : S.NF), S.nfDeg K ≤ d → ∀ (A : S.AV K g) (pt : S.torsPointField A d' hd'),
      (S.torsPointOrder pt : ℝ) ≤ B_merel J.evalConst P S.S_G_logsum g (d * d') := by
  intro K hdK A pt
  rcases S.torsPointLift pt with ⟨F, A_F, hF_deg, hord⟩
  have hF_le : S.nfDeg F ≤ d * d' := le_trans hF_deg (Nat.mul_le_mul_right d' hdK)
  have hdd' : 1 ≤ d * d' := Nat.mul_pos hd hd'
  have hSzp' : S.LinearSzpiroHyp (8 * g * (d * d')) P := by
    simpa [Nat.mul_assoc] using hSzp
  have hthm := thm_1_1_merel_proved S J Z P g (d * d') hg hdd' hSzp' F hF_le A_F
  exact le_trans (by exact_mod_cast hord) hthm

end MerelLS
