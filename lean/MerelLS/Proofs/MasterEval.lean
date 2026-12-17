/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import MerelLS.Defs.Core
public import MerelLS.Proofs.SlopeFloor
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Proposition 3.1: Master Evaluation and Slope-Ratio Bound

Proves:
- Positivity of all Section 3 `EvalConstants` (`β`, `r_star`, `U_g`, `lambda0`, `α_min`, `N_thresh`, `c_sm`, `C_eval`),
- Quadratic-form Cauchy--Schwarz `hhat L (∑ i : Fin n, xs i) ≤ n * ∑ i, hhat L (xs i)` directly from
  the parallelogram law (with no extra assumptions),
- Attainment of the minimum `N = min_{A' ⊊ A} cosetRatio` over all proper `ℚ`-subvarieties,
- `prop_3_1_master_eval_proved` (Proposition 3.1 eq. (3.4)). -/

@[expose] public section
noncomputable section

namespace MerelLS

open Real Finset

/-! ## Positivity of Section 3 Evaluation Constants -/

lemma C_deg_pos (D_G : ℕ → ℕ) (hD : ∀ g, 1 ≤ D_G g) (g : ℕ) : 0 < C_deg D_G g := by
  unfold C_deg
  have h1 : (0 : ℝ) < (g + 1 : ℝ) := by positivity
  have h2 : (0 : ℝ) < (D_G g : ℝ) := by exact_mod_cast hD g
  have h3 : (0 : ℝ) < (Nat.factorial g : ℝ) := by exact_mod_cast Nat.factorial_pos g
  positivity

lemma C_cot_pos (g : ℕ) (hg : 1 ≤ g) : 0 < C_cot g := by
  unfold C_cot
  have hg_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hlog1 : 0 ≤ Real.log ((152 / 10 : ℝ) * (g : ℝ)) := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg hg_r
  positivity

lemma y_star_pos (g : ℕ) (hg : 1 ≤ g) : 0 < y_star g := by
  unfold y_star
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  positivity

namespace EvalConstants

variable {D_G : ℕ → ℕ} (E : EvalConstants D_G)

lemma β_pos {g : ℕ} (hg : 1 ≤ g) : 0 < E.β g := by
  unfold EvalConstants.β
  have hm : 0 < min (E.b_mult g) (E.b_inf g) := lt_min (E.hb_mult_pos g hg) (E.hb_inf_pos g hg)
  positivity

lemma r_star_pos {g : ℕ} (hg : 1 ≤ g) : 0 < E.r_star g := by
  unfold EvalConstants.r_star
  have h1 : 0 < min (E.r_0 g) (1 / 2) := lt_min (E.hr_0_pos g hg) (by norm_num)
  have h2 : 0 < E.β g * y_star g / (2 * Real.pi) := by
    have hβ := E.β_pos hg
    have hy := y_star_pos g hg
    have hpi := Real.pi_pos
    positivity
  exact lt_min h1 (Real.sqrt_pos.mpr h2)

lemma r_star_le_half (g : ℕ) : E.r_star g ≤ 1 / 2 :=
  le_trans (min_le_left _ _) (min_le_right _ _)

lemma U_g_pos {g : ℕ} (hg : 1 ≤ g) : 0 < E.U_g g := by
  unfold EvalConstants.U_g
  have hr_pos : 0 < E.r_star g := E.r_star_pos hg
  have hr_le : E.r_star g ≤ 1 / 2 := E.r_star_le_half g
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (g : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hg)
  have hdiv_ge : (1 : ℝ) ≤ Real.sqrt (g : ℝ) / E.r_star g := by
    rw [one_le_div hr_pos]
    linarith
  have hlog_nn : 0 ≤ Real.log (Real.sqrt (g : ℝ) / E.r_star g) := Real.log_nonneg hdiv_ge
  linarith

lemma lambda0_pos (hD : ∀ g, 1 ≤ D_G g) {g : ℕ} (hg : 1 ≤ g) : 0 < E.lambda0 g := by
  unfold EvalConstants.lambda0
  have h1 : 0 < 1 / (16 * C_deg D_G g) := by
    have := C_deg_pos D_G hD g; positivity
  have h2 : 0 < E.β g * y_star g / (2 * E.U_g g) := by
    have hβ := E.β_pos hg; have hy := y_star_pos g hg; have hU := E.U_g_pos hg
    positivity
  exact lt_min (lt_min (by norm_num) h1) h2

lemma α_min_pos (hD : ∀ g, 1 ≤ D_G g) {g : ℕ} (hg : 1 ≤ g) : 0 < E.α_min g := by
  unfold EvalConstants.α_min EvalConstants.α_mult EvalConstants.α_pg EvalConstants.α_inf
  have hβ := E.β_pos hg
  have hl := E.lambda0_pos hD hg
  exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)

lemma N_thresh_pos (hD : ∀ g, 1 ≤ D_G g) {g : ℕ} (hg : 1 ≤ g) : 0 < E.N_thresh g := by
  unfold EvalConstants.N_thresh
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hl := E.lambda0_pos hD hg
  positivity

lemma c_sm_pos (hD : ∀ g, 1 ≤ D_G g) {g : ℕ} (hg : 1 ≤ g) : 0 < E.c_sm g := by
  unfold EvalConstants.c_sm
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hα := E.α_min_pos hD hg
  positivity

lemma C_eval_pos (hD : ∀ g, 1 ≤ D_G g) {g : ℕ} (hg : 1 ≤ g) : 0 < E.C_eval g := by
  unfold EvalConstants.C_eval
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hα := E.α_min_pos hD hg
  have hcot := C_cot_pos g hg
  positivity

end EvalConstants

/-! ## Quadratic-Form Cauchy--Schwarz from the Parallelogram Law -/

section QuadCS

variable {G : Type} [AddCommGroup G] (q : G → ℝ)

private lemma quad_zero (hzsmul : ∀ (m : ℤ) (x : G), q (m • x) = (m : ℝ) ^ 2 * q x) :
    q 0 = 0 := by
  have h := hzsmul 0 0
  simp at h
  exact h

private lemma quad_neg (hzsmul : ∀ (m : ℤ) (x : G), q (m • x) = (m : ℝ) ^ 2 * q x) (x : G) :
    q (-x) = q x := by
  have h := hzsmul (-1) x
  simp at h
  exact h

private lemma quad_add_nsmul
    (hpar : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (_hzsmul : ∀ (m : ℤ) (x : G), q (m • x) = (m : ℝ) ^ 2 * q x)
    (u v : G) :
    ∀ k : ℕ, q (u + (k : ℤ) • v) = q u + (k : ℝ) * (q (u + v) - q u - q v) + (k : ℝ) ^ 2 * q v := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp; ring
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      have hp := hpar (u + ((k + 1 : ℕ) : ℤ) • v) v
      have hadd : (u + ((k + 1 : ℕ) : ℤ) • v) + v = u + ((k + 2 : ℕ) : ℤ) • v := by
        rw [add_assoc]; congr 1
        have h1 : (((k + 2 : ℕ) : ℤ)) = (((k + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
        rw [h1, add_zsmul, one_zsmul]
      have hsub : (u + ((k + 1 : ℕ) : ℤ) • v) - v = u + (k : ℤ) • v := by
        rw [add_sub_assoc]; congr 1
        push_cast; rw [add_zsmul, one_zsmul, add_sub_cancel_right]
      rw [hadd, hsub] at hp
      push_cast at hk1 hk0 hp ⊢
      linarith

private lemma quad_sub_nsmul
    (hpar : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (hzsmul : ∀ (m : ℤ) (x : G), q (m • x) = (m : ℝ) ^ 2 * q x)
    (u v : G) (k : ℕ) :
    q (u - (k : ℤ) • v) = q u - (k : ℝ) * (q (u + v) - q u - q v) + (k : ℝ) ^ 2 * q v := by
  have h1 := quad_add_nsmul q hpar hzsmul u (-v) k
  have hsub : u + (k : ℤ) • (-v) = u - (k : ℤ) • v := by
    rw [smul_neg, sub_eq_add_neg]
  have hp := hpar u v
  rw [hsub, quad_neg q hzsmul v] at h1
  have h2 : u + (-v) = u - v := (sub_eq_add_neg u v).symm
  rw [h2] at h1
  nlinarith

private lemma quad_add_weighted
    (hnn : ∀ x, 0 ≤ q x)
    (hpar : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (hzsmul : ∀ (m : ℤ) (x : G), q (m • x) = (m : ℝ) ^ 2 * q x)
    (n : ℕ) (hn : 1 ≤ n) (u v : G) :
    q (u + v) ≤ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * q u + ((n + 1 : ℕ) : ℝ) * q v := by
  have hsub := quad_sub_nsmul q hpar hzsmul u v n
  have hge0 : 0 ≤ q (u - (n : ℤ) • v) := hnn _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbil : q (u + v) - q u - q v ≤ (1 / (n : ℝ)) * q u + (n : ℝ) * q v := by
    have hmul : (n : ℝ) * (q (u + v) - q u - q v) ≤ q u + (n : ℝ) ^ 2 * q v := by linarith
    calc q (u + v) - q u - q v
        = ((n : ℝ) * (q (u + v) - q u - q v)) / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
      _ ≤ (q u + (n : ℝ) ^ 2 * q v) / (n : ℝ) := div_le_div_of_nonneg_right hmul (le_of_lt hn_pos)
      _ = (1 / (n : ℝ)) * q u + (n : ℝ) * q v := by field_simp [ne_of_gt hn_pos]
  push_cast
  have hsplit : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
    field_simp [ne_of_gt hn_pos]
  rw [hsplit]
  linarith

/-- Quadratic-form Cauchy--Schwarz: `q (∑ i : Fin n, x i) ≤ n * ∑ i : Fin n, q (x i)`. -/
theorem quad_sum_le
    (hnn : ∀ x, 0 ≤ q x)
    (hpar : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (hzsmul : ∀ (m : ℤ) (x : G), q (m • x) = (m : ℝ) ^ 2 * q x) :
    ∀ (n : ℕ) (x : Fin n → G), q (∑ i : Fin n, x i) ≤ (n : ℝ) * ∑ i : Fin n, q (x i) := by
  intro n
  induction n with
  | zero =>
    intro x
    simp [quad_zero q hzsmul]
  | succ n ih =>
    intro x
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    cases n with
    | zero =>
      simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hih := ih (fun i => x i.castSucc)
      have hw := quad_add_weighted q hnn hpar hzsmul (m + 1) hm1
        (∑ i : Fin (m + 1), x i.castSucc) (x (Fin.last (m + 1)))
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * q (∑ i : Fin (m + 1), x i.castSucc) ≤
          ((m + 2 : ℕ) : ℝ) * ∑ i : Fin (m + 1), q (x i.castSucc) := by
        calc (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * q (∑ i : Fin (m + 1), x i.castSucc)
            ≤ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
                (((m + 1 : ℕ) : ℝ) * ∑ i : Fin (m + 1), q (x i.castSucc)) :=
              mul_le_mul_of_nonneg_left hih (by positivity)
          _ = ((m + 2 : ℕ) : ℝ) * ∑ i : Fin (m + 1), q (x i.castSucc) := by
              field_simp [ne_of_gt hm_pos]
      linarith

end QuadCS

/-! ## Attainment of the Minimum `cosetRatio` over Proper `ℚ`-Subvarieties -/

lemma cosetRatio_pos (S : PublishedArithmeticInputs) {g : ℕ} (A : S.AV S.Q g) (L : S.SymAmple A)
    (Γ : Finset (S.Pts A)) (hΓ : Γ.Nonempty) (A' : S.ProperSubAV A) :
    0 < S.cosetRatio A L Γ A' := by
  unfold PublishedArithmeticInputs.cosetRatio PublishedArithmeticInputs.cosetCard
  let _ := S.ptsGroup A; let _ := S.ptsGroup (S.quotObj A')
  let _ := Classical.decEq (S.Pts (S.quotObj A'))
  have hc_pos : (0 : ℝ) < ((Γ.image (S.quotProj A')).card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (hΓ.image _))
  have hh'_pos : (0 : ℝ) < (S.h0 (S.subRestr A' L) : ℝ) := by exact_mod_cast S.h0_pos _
  have hh_pos : (0 : ℝ) < (S.h0 L : ℝ) := by exact_mod_cast S.h0_pos L
  exact Real.rpow_pos_of_pos (by positivity) _

lemma exists_min_cosetRatio (S : PublishedArithmeticInputs) {g : ℕ} (hg : 1 ≤ g)
    (A : S.AV S.Q g) (L : S.SymAmple A) (Γ : Finset (S.Pts A)) :
    ∃ A_min : S.ProperSubAV A, ∀ A' : S.ProperSubAV A,
      S.cosetRatio A L Γ A_min ≤ S.cosetRatio A L Γ A' := by
  classical
  -- For each codimension c ∈ {1, ..., g}, if some A' has g - subDim A' = c, pick one minimizing
  -- the natural-number numerator `cosetCard A' Γ * h0 (subRestr A' L)`.
  let hasCodim (c : ℕ) : Prop := ∃ A' : S.ProperSubAV A, g - S.subDim A' = c
  let activeCodims : Finset ℕ := (Finset.Icc 1 g).filter (fun c => hasCodim c)
  have hzero_codim : g - S.subDim (S.zeroSub A (by omega)) = g := by
    rw [S.subDim_zeroSub A (by omega), Nat.sub_zero]
  have hactive_ne : activeCodims.Nonempty := by
    refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg, le_rfl⟩, ⟨S.zeroSub A (by omega), hzero_codim⟩⟩⟩
  have hmin_for_c : ∀ c ∈ activeCodims,
      ∃ A_c : S.ProperSubAV A, g - S.subDim A_c = c ∧
        ∀ A' : S.ProperSubAV A, g - S.subDim A' = c →
          S.cosetCard A_c Γ * S.h0 (S.subRestr A_c L) ≤ S.cosetCard A' Γ * S.h0 (S.subRestr A' L) := by
    intro c hc
    have hex : ∃ n : ℕ, ∃ A' : S.ProperSubAV A,
        g - S.subDim A' = c ∧ S.cosetCard A' Γ * S.h0 (S.subRestr A' L) = n := by
      rcases (Finset.mem_filter.mp hc).2 with ⟨A', hA'⟩
      exact ⟨_, A', hA', rfl⟩
    let n₀ := Nat.find hex
    rcases Nat.find_spec hex with ⟨A_c, hAc_c, hAc_n⟩
    refine ⟨A_c, hAc_c, ?_⟩
    intro A' hA'
    rw [hAc_n]
    exact Nat.find_min' hex ⟨A', hA', rfl⟩
  choose f hf_c hf_min using fun c (hc : c ∈ activeCodims) => hmin_for_c c hc
  -- Pick c₀ ∈ activeCodims minimizing cosetRatio (f c hc)
  have hfin := Finset.exists_min_image activeCodims
    (fun c => if h : c ∈ activeCodims then S.cosetRatio A L Γ (f c h) else 0) hactive_ne
  rcases hfin with ⟨c₀, hc₀, hmin⟩
  refine ⟨f c₀ hc₀, ?_⟩
  intro A'
  set c := g - S.subDim A'
  have hc_mem : c ∈ activeCodims := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.sub_le g _⟩, ⟨A', rfl⟩⟩
    have hlt := S.subDim_lt A'
    omega
  have h1 : S.cosetRatio A L Γ (f c₀ hc₀) ≤ S.cosetRatio A L Γ (f c hc_mem) := by
    have := hmin c hc_mem
    simpa [hc₀, hc_mem] using this
  have h2 : S.cosetRatio A L Γ (f c hc_mem) ≤ S.cosetRatio A L Γ A' := by
    unfold PublishedArithmeticInputs.cosetRatio
    rw [hf_c c hc_mem]
    change (((S.cosetCard (f c hc_mem) Γ : ℝ) * (S.h0 (S.subRestr (f c hc_mem) L) : ℝ)) /
        (S.h0 L : ℝ)) ^ ((1 : ℝ) / (c : ℝ)) ≤
      (((S.cosetCard A' Γ : ℝ) * (S.h0 (S.subRestr A' L) : ℝ)) / (S.h0 L : ℝ)) ^
        ((1 : ℝ) / (c : ℝ))
    have hnum_le : ((S.cosetCard (f c hc_mem) Γ : ℝ) * (S.h0 (S.subRestr (f c hc_mem) L) : ℝ)) ≤
        ((S.cosetCard A' Γ : ℝ) * (S.h0 (S.subRestr A' L) : ℝ)) := by
      exact_mod_cast hf_min c hc_mem A' rfl
    have hh_pos : (0 : ℝ) < (S.h0 L : ℝ) := by exact_mod_cast S.h0_pos L
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right hnum_le (le_of_lt hh_pos)) (by positivity)
  exact le_trans h1 h2

/-! ## Proposition 3.1 (`prop:master-eval`) -/

theorem prop_3_1_master_eval_proved (S : PublishedArithmeticInputs) (J : Section3JetBridge S)
    {g : ℕ} (hg : 1 ≤ g) (A : S.AV S.Q g) (L : S.SymAmple A)
    (Γ : Finset (S.Pts A)) (j : Fin (N_cell g))
    (hΓ_ne : Γ.Nonempty) (hΓ_cell : ∀ y ∈ Γ, S.cellIdx A L y = j)
    (hsmall : ∀ y ∈ Γ, S.hhat L y ≤ J.evalConst.c_sm g * S.Δ_tot A L) :
    ∃ A' : S.ProperSubAV A,
      S.cosetRatio A L Γ A' ≤
        max (J.evalConst.N_thresh g)
          (J.evalConst.C_eval g * ((max (S.hFal A) 1 + Real.log (S.h0 L : ℝ)) / S.Δ_tot A L)) := by
  rcases exists_min_cosetRatio S hg A L Γ with ⟨A_min, hA_min⟩
  refine ⟨A_min, ?_⟩
  set N_val : ℝ := S.cosetRatio A L Γ A_min
  by_cases hle : N_val ≤ J.evalConst.N_thresh g
  · exact le_trans hle (le_max_left _ _)
  · push Not at hle
    refine le_trans ?_ (le_max_right _ _)
    have hN_pos : 0 < N_val := cosetRatio_pos S A L Γ hΓ_ne A_min
    have hmin_all : ∀ A' : S.ProperSubAV A,
        let _ := S.ptsGroup A; letI := S.ptsGroup (S.quotObj A')
        letI := Classical.decEq (S.Pts (S.quotObj A'))
        N_val ≤ ((((Γ.image (S.quotProj A')).card : ℝ) * (S.h0 (S.subRestr A' L) : ℝ)) /
          (S.h0 L : ℝ)) ^ ((1 : ℝ) / ((g - S.subDim A' : ℕ) : ℝ)) :=
      fun A' => hA_min A'
    rcases J.jet_eval_asymp A L Γ j hg hΓ_ne hΓ_cell N_val hN_pos hmin_all hle with ⟨M₀, hM⟩
    set H : ℝ := max (S.hFal A) 1
    set logh : ℝ := Real.log (S.h0 L : ℝ)
    set α : ℝ := J.evalConst.α_min g
    have hα_pos : 0 < α := J.evalConst.α_min_pos S.D_G_pos hg
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
    have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have hH_ge1 : 1 ≤ H := le_max_right _ _
    have hlogh_nn : 0 ≤ logh := Real.log_nonneg (by exact_mod_cast S.h0_pos L)
    have hCcot_pos : 0 < C_cot g := C_cot_pos g hg
    have hΔ_mult_nn := Δ_mult_nonneg S A
    have hΔ_pg_nn := Δ_pg_nonneg S A
    have hΔ_inf_pos : 0 < S.Δ_inf A L := by
      have h3 := (lem_4_1_local_floors_proved S hg A L).2.2
      have hy := y_star_pos g hg
      unfold y_star at hy
      linarith
    have hΔ_tot_pos : 0 < S.Δ_tot A L := by
      unfold PublishedArithmeticInputs.Δ_tot; linarith
    -- Key inequality: (1/2) * α * Δ_tot ≤ (g^2 / N_val) * C_cot g * (H + logh)
    have hkey : (1 / 2 : ℝ) * α * S.Δ_tot A L ≤
        ((g : ℝ) ^ 2 / N_val) * C_cot g * (H + logh) := by
      by_contra hlt
      push Not at hlt
      set δ : ℝ := (1 / 2 : ℝ) * α * S.Δ_tot A L - ((g : ℝ) ^ 2 / N_val) * C_cot g * (H + logh)
      have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
      set K_err : ℝ := ((g : ℝ) / (S.d_K' A : ℝ)) * (C_cot g * (H + logh))
      have hd_pos : (0 : ℝ) < (S.d_K' A : ℝ) := by exact_mod_cast S.d_K'_pos A
      have hK_nn : 0 ≤ K_err := by positivity
      obtain ⟨m₁, hm₁⟩ := exists_nat_gt (K_err / δ)
      set m : ℕ := max (max M₀ 1) m₁
      have hm_ge_M0 : M₀ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right M₀ 1) (le_max_left _ _)))
      have hm_gt : K_err / δ < (m : ℝ) :=
        lt_of_lt_of_le hm₁ (by exact_mod_cast le_max_right (max M₀ 1) m₁)
      rcases hM m hm_ge_M0 with ⟨xs, ℓ, jetNegLogNorm, μ_max_E, hxs, hℓ, hjet_lo, hjet_hi, hμ⟩
      -- Lower bound on jetNegLogNorm: m * α * Δ_tot ≤ jetNegLogNorm
      have hα_m : α ≤ J.evalConst.α_mult g := le_trans (min_le_left _ _) (min_le_left _ _)
      have hα_p : α ≤ J.evalConst.α_pg g := le_trans (min_le_left _ _) (min_le_right _ _)
      have hα_i : α ≤ J.evalConst.α_inf g := min_le_right _ _
      have hjet_lo' : (m : ℝ) * (α * S.Δ_tot A L) ≤ jetNegLogNorm := by
        have hlin : α * S.Δ_tot A L ≤
            J.evalConst.α_mult g * S.Δ_mult A +
            J.evalConst.α_pg g * S.Δ_pg A +
            J.evalConst.α_inf g * S.Δ_inf A L := by
          unfold PublishedArithmeticInputs.Δ_tot
          have h1 := mul_le_mul_of_nonneg_right hα_m hΔ_mult_nn
          have h2 := mul_le_mul_of_nonneg_right hα_p hΔ_pg_nn
          have h3 := mul_le_mul_of_nonneg_right hα_i (le_of_lt hΔ_inf_pos)
          linarith
        exact le_trans (mul_le_mul_of_nonneg_left hlin (le_of_lt hm_pos)) hjet_lo
      -- Upper bound on hhat L (∑ xs) via quadratic-form Cauchy--Schwarz
      have hhhat_le : S.hhat L (letI := S.ptsGroup A; ∑ i : Fin g, xs i) ≤
          (1 / 2 : ℝ) * α * S.Δ_tot A L := by
        let _ := S.ptsGroup A
        have hcs := quad_sum_le (S.hhat L) (S.hhat_nonneg L) (S.hhat_parallelogram L)
          (S.hhat_zsmul L) g xs
        have hterm_le : ∀ i : Fin g, S.hhat L (xs i) ≤ J.evalConst.c_sm g * S.Δ_tot A L := by
          intro i
          rcases hxs i with hmem | hzero
          · exact hsmall (xs i) hmem
          · rw [hzero, quad_zero (S.hhat L) (S.hhat_zsmul L)]
            exact mul_nonneg (le_of_lt (J.evalConst.c_sm_pos S.D_G_pos hg)) (le_of_lt hΔ_tot_pos)
        have hsum_le : ∑ i : Fin g, S.hhat L (xs i) ≤ (g : ℝ) * (J.evalConst.c_sm g * S.Δ_tot A L) := by
          calc ∑ i : Fin g, S.hhat L (xs i)
              ≤ ∑ _i : Fin g, (J.evalConst.c_sm g * S.Δ_tot A L) := Finset.sum_le_sum fun i _ => hterm_le i
            _ = (g : ℝ) * (J.evalConst.c_sm g * S.Δ_tot A L) := by simp
        have hcalc : (g : ℝ) * ((g : ℝ) * (J.evalConst.c_sm g * S.Δ_tot A L)) =
            (1 / 2 : ℝ) * α * S.Δ_tot A L := by
          unfold EvalConstants.c_sm α
          field_simp [ne_of_gt hg_pos]
        calc S.hhat L (∑ i : Fin g, xs i)
            ≤ (g : ℝ) * ∑ i : Fin g, S.hhat L (xs i) := hcs
          _ ≤ (g : ℝ) * ((g : ℝ) * (J.evalConst.c_sm g * S.Δ_tot A L)) :=
              mul_le_mul_of_nonneg_left hsum_le (le_of_lt hg_pos)
          _ = (1 / 2 : ℝ) * α * S.Δ_tot A L := hcalc
      -- Upper bound on μ_max_E + 2 g log g ≤ C_cot g * (H + logh)
      have hμ_le : μ_max_E + 2 * (g : ℝ) * Real.log (g : ℝ) ≤ C_cot g * (H + logh) := by
        have hpi_nn : 0 ≤ ((g : ℝ) / 2) * Real.log Real.pi := by positivity [le_of_lt log_pi_pos]
        have hFal_le : S.hFal A ≤ H := le_max_left _ _
        have hF_le_H : S.hFal A - ((g : ℝ) / 2) * Real.log Real.pi ≤ H := by linarith
        have hlog152_nn : 0 ≤ Real.log ((152 / 10 : ℝ) * (g : ℝ)) := Real.log_nonneg (by linarith)
        have hlogg_nn : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg hg_ge1
        have hcoef_logh : (1 / 2 : ℝ) * ((g : ℝ) / 2 + 1) ≤ C_cot g := by
          unfold C_cot
          have h1 : 0 ≤ (g : ℝ) ^ 2 * Real.log ((152 / 10 : ℝ) * (g : ℝ)) := by positivity
          have h2 : 0 ≤ 2 * (g : ℝ) * Real.log (g : ℝ) := by positivity
          linarith
        have hA : ((6 / 10 : ℝ) * (g : ℝ) + 1) * (S.hFal A - ((g : ℝ) / 2) * Real.log Real.pi) ≤
            ((6 / 10 : ℝ) * (g : ℝ) + 1) * H :=
          mul_le_mul_of_nonneg_left hF_le_H (by positivity)
        have hB : (g : ℝ) ^ 2 * Real.log ((152 / 10 : ℝ) * (g : ℝ)) +
            2 * (g : ℝ) * Real.log (g : ℝ) ≤
            ((g : ℝ) ^ 2 * Real.log ((152 / 10 : ℝ) * (g : ℝ)) +
              2 * (g : ℝ) * Real.log (g : ℝ)) * H := by
          have hnn : 0 ≤ (g : ℝ) ^ 2 * Real.log ((152 / 10 : ℝ) * (g : ℝ)) +
              2 * (g : ℝ) * Real.log (g : ℝ) := by positivity
          nlinarith
        have hC : (1 / 2 : ℝ) * ((g : ℝ) / 2 + 1) * logh ≤ C_cot g * logh :=
          mul_le_mul_of_nonneg_right hcoef_logh hlogh_nn
        unfold C_cot at *
        linarith
      -- Combine inequalities and divide by m
      have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
      have hCcotH_nn : 0 ≤ C_cot g * (H + logh) := by positivity
      have hcomb : (m : ℝ) * ((1 / 2 : ℝ) * α * S.Δ_tot A L) ≤
          ((g : ℝ) ^ 2 * (m : ℝ) / N_val + (g : ℝ) / (S.d_K' A : ℝ)) * (C_cot g * (H + logh)) := by
        have h1 : (ℓ : ℝ) * (μ_max_E + 2 * (g : ℝ) * Real.log (g : ℝ)) ≤
            ((g : ℝ) ^ 2 * (m : ℝ) / N_val + (g : ℝ) / (S.d_K' A : ℝ)) * (C_cot g * (H + logh)) :=
          le_trans (mul_le_mul_of_nonneg_left hμ_le hℓ_nn)
            (mul_le_mul_of_nonneg_right hℓ hCcotH_nn)
        have h2 : (m : ℝ) * S.hhat L (letI := S.ptsGroup A; ∑ i : Fin g, xs i) ≤
            (m : ℝ) * ((1 / 2 : ℝ) * α * S.Δ_tot A L) :=
          mul_le_mul_of_nonneg_left hhhat_le (le_of_lt hm_pos)
        linarith
      have hdiv : (m : ℝ) * δ ≤ K_err := by
        dsimp only [δ, K_err]
        have hrewrite : ((g : ℝ) ^ 2 * (m : ℝ) / N_val + (g : ℝ) / (S.d_K' A : ℝ)) *
            (C_cot g * (H + logh)) =
            (m : ℝ) * (((g : ℝ) ^ 2 / N_val) * C_cot g * (H + logh)) +
            ((g : ℝ) / (S.d_K' A : ℝ)) * (C_cot g * (H + logh)) := by ring
        linarith
      have hcontra : K_err < (m : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hm_gt
      linarith
    -- Rearrange hkey into N_val ≤ C_eval g * ((H + logh) / Δ_tot A L)
    unfold EvalConstants.C_eval
    have hmul : N_val * ((1 / 2 : ℝ) * α * S.Δ_tot A L) ≤ (g : ℝ) ^ 2 * C_cot g * (H + logh) := by
      have h1 := mul_le_mul_of_nonneg_left hkey (le_of_lt hN_pos)
      have h2 : N_val * (((g : ℝ) ^ 2 / N_val) * C_cot g * (H + logh)) =
          (g : ℝ) ^ 2 * C_cot g * (H + logh) := by field_simp [ne_of_gt hN_pos]
      linarith
    have hden_pos : 0 < α * S.Δ_tot A L := mul_pos hα_pos hΔ_tot_pos
    calc N_val
        = (N_val * ((1 / 2 : ℝ) * α * S.Δ_tot A L)) / ((1 / 2 : ℝ) * α * S.Δ_tot A L) := by
          field_simp [ne_of_gt hα_pos, ne_of_gt hΔ_tot_pos]
      _ ≤ ((g : ℝ) ^ 2 * C_cot g * (H + logh)) / ((1 / 2 : ℝ) * α * S.Δ_tot A L) :=
          div_le_div_of_nonneg_right hmul (by positivity)
      _ = 2 * (g : ℝ) ^ 2 * C_cot g / α * ((H + logh) / S.Δ_tot A L) := by
          field_simp [ne_of_gt hα_pos, ne_of_gt hΔ_tot_pos]

end MerelLS
