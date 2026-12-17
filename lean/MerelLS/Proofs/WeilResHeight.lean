/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import MerelLS.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Lemma 5.5: Uniform Faltings Height Comparison under Weil Restriction

Proves `lem_5_5_weil_res_height_core` (pure real analysis from Rémond superadditivity, Bost's
lower bound, Gaudron--Rémond's minimal-isogeny bound, and Faltings's isogeny inequality) and
instantiates it on `PublishedArithmeticInputs` (`lem_5_5_weil_res_height`). -/

@[expose] public section
noncomputable section

namespace MerelLS

open Real

lemma κ_Bost_pos : 0 < κ_Bost := by
  unfold κ_Bost
  have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hlog : 0 < Real.log (2 * Real.pi) := Real.log_pos hpi
  linarith

lemma log_pi_pos : 0 < Real.log Real.pi :=
  Real.log_pos (by linarith [Real.pi_gt_three])

lemma one_le_C_0_WR (g d : ℕ) : 1 ≤ C_0_WR g d := by
  unfold C_0_WR
  have h1 : 0 ≤ κ_Bost * (g : ℝ) * ((d - 1 : ℕ) : ℝ) := by
    positivity [le_of_lt κ_Bost_pos]
  exact le_trans (by linarith) (le_max_left _ _)

lemma one_le_C_WR (g d : ℕ) (hg : 1 ≤ g) : 1 ≤ C_WR g d := by
  unfold C_WR
  have hC0 : 1 ≤ C_0_WR g d := one_le_C_0_WR g d
  have hlog14 : 0 ≤ Real.log (14 * (g : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  have hlogfac : 0 ≤ Real.log (Nat.factorial d : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.factorial_pos d
  have hlogC0 : 0 ≤ Real.log (C_0_WR g d) := Real.log_nonneg hC0
  have hα : 0 ≤ (α_GR g : ℝ) := Nat.cast_nonneg _
  have hterm : 0 ≤ 32 * (g : ℝ) ^ 2 * Real.log (14 * (g : ℝ)) +
      (1 / 2 : ℝ) * Real.log (Nat.factorial d : ℝ) + Real.log (C_0_WR g d) + 1 := by
    positivity
  nlinarith

/-- Lemma 5.5 pure real-analysis engine: uniform Faltings height comparison `C_WR(g, d)`. -/
theorem lem_5_5_weil_res_height_core_proved
    (g d d_Ktilde g_ker N_isog : ℕ) (hFal_A hFal_A'1 hFal_Kσ hFal_Qσ : ℝ)
    (hg : 1 ≤ g) (_hd : 1 ≤ d) (hdeg_pos : 1 ≤ d_Ktilde) (hdeg_le : d_Ktilde ≤ Nat.factorial d)
    (hker_le : g_ker ≤ g * (d - 1)) (hN_pos : 1 ≤ N_isog)
    (hbost : -(κ_Bost * (g_ker : ℝ)) ≤ hFal_Kσ)
    (hremond : hFal_Kσ + hFal_Qσ ≤ hFal_A'1)
    (hgr14b : (N_isog : ℝ) ≤ ω_GR g d_Ktilde (hFal_Qσ - ((g : ℝ) / 2) * Real.log Real.pi))
    (hfaltings : |hFal_A - hFal_Qσ| ≤ (1 / 2 : ℝ) * Real.log (N_isog : ℝ)) :
    max hFal_A 1 ≤ C_WR g d * max hFal_A'1 1 := by
  set H'1 : ℝ := max hFal_A'1 1
  have hH'1_ge1 : 1 ≤ H'1 := le_max_right _ _
  have hH'1_pos : 0 < H'1 := by linarith
  have hA'1_le : hFal_A'1 ≤ H'1 := le_max_left _ _
  have hC0_ge1 : 1 ≤ C_0_WR g d := one_le_C_0_WR g d
  have hC0_pos : 0 < C_0_WR g d := by linarith
  have hκ_pos : 0 < κ_Bost := κ_Bost_pos
  have hg_real : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hd_k_pos : (0 : ℝ) < (d_Ktilde : ℝ) := by exact_mod_cast hdeg_pos
  have hd_k_le : (d_Ktilde : ℝ) ≤ (Nat.factorial d : ℝ) := by exact_mod_cast hdeg_le
  -- Step 1: Rémond superadditivity + Bost lower bound -> hFal_Qσ ≤ C_0_WR g d * H'1
  have hker_real : (g_ker : ℝ) ≤ (g : ℝ) * ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hker_le
  have hQ_bound1 : hFal_Qσ ≤ hFal_A'1 + κ_Bost * (g : ℝ) * ((d - 1 : ℕ) : ℝ) := by
    have h1 : κ_Bost * (g_ker : ℝ) ≤ κ_Bost * (g : ℝ) * ((d - 1 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hker_real (le_of_lt hκ_pos)
      linarith
    linarith
  have hQ_le_C0H : hFal_Qσ ≤ C_0_WR g d * H'1 := by
    have hcoeff : 1 + κ_Bost * (g : ℝ) * ((d - 1 : ℕ) : ℝ) ≤ C_0_WR g d := le_max_left _ _
    have hnonneg : 0 ≤ κ_Bost * (g : ℝ) * ((d - 1 : ℕ) : ℝ) := by positivity
    nlinarith
  -- Step 2: Bound M = max (max (hFal_Qσ - (g/2) log π) (log d_Ktilde)) 1 ≤ C_0_WR g d * H'1
  set hF_Q : ℝ := hFal_Qσ - ((g : ℝ) / 2) * Real.log Real.pi
  set M : ℝ := max (max hF_Q (Real.log (d_Ktilde : ℝ))) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  have hlog_dk_le_fac : Real.log (d_Ktilde : ℝ) ≤ Real.log (Nat.factorial d : ℝ) :=
    Real.log_le_log hd_k_pos hd_k_le
  have hM_le : M ≤ C_0_WR g d * H'1 := by
    apply max_le
    · apply max_le
      · have hpi_nonneg : 0 ≤ ((g : ℝ) / 2) * Real.log Real.pi := by
          positivity [le_of_lt log_pi_pos]
        dsimp only [hF_Q]
        linarith
      · have hfac_le_C0 : Real.log (Nat.factorial d : ℝ) ≤ C_0_WR g d := le_max_right _ _
        nlinarith
    · nlinarith
  -- Step 3: Take log of Gaudron--Rémond isogeny bound
  have hN_pos_r : (0 : ℝ) < (N_isog : ℝ) := by exact_mod_cast hN_pos
  have h14g_pos : (0 : ℝ) < 14 * (g : ℝ) := by linarith
  have hlogN_le : Real.log (N_isog : ℝ) ≤
      (α_GR g : ℝ) * (64 * (g : ℝ) ^ 2 * Real.log (14 * (g : ℝ)) +
        Real.log (d_Ktilde : ℝ) + 2 * Real.log M) := by
    have hlog_step := Real.log_le_log hN_pos_r hgr14b
    unfold ω_GR at hlog_step
    rw [Real.log_pow] at hlog_step
    have hprod1 : (14 * (g : ℝ)) ^ (64 * g ^ 2) * (d_Ktilde : ℝ) ≠ 0 := by positivity
    have hM2 : M ^ 2 ≠ 0 := by positivity
    rw [Real.log_mul hprod1 hM2, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at hlog_step
    push_cast at hlog_step
    linarith
  -- Step 4: Bound log M ≤ log (C_0_WR g d) + H'1
  have hlogM_le : Real.log M ≤ Real.log (C_0_WR g d) + H'1 := by
    have h1 : Real.log M ≤ Real.log (C_0_WR g d * H'1) := Real.log_le_log hM_pos hM_le
    rw [Real.log_mul (ne_of_gt hC0_pos) (ne_of_gt hH'1_pos)] at h1
    have h2 : Real.log H'1 ≤ H'1 - 1 := Real.log_le_sub_one_of_pos hH'1_pos
    linarith
  -- Step 5: Combine Faltings isogeny inequality with Steps 1, 3, 4
  have hA_le_Q : hFal_A ≤ hFal_Qσ + (1 / 2 : ℝ) * Real.log (N_isog : ℝ) := by
    have := (abs_le.mp hfaltings).2
    linarith
  have hα_nonneg : (0 : ℝ) ≤ (α_GR g : ℝ) := Nat.cast_nonneg _
  have hlog14_nonneg : 0 ≤ Real.log (14 * (g : ℝ)) := Real.log_nonneg (by linarith)
  have hlogfac_nonneg : 0 ≤ Real.log (Nat.factorial d : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.factorial_pos d)
  have hlogC0_nonneg : 0 ≤ Real.log (C_0_WR g d) := Real.log_nonneg hC0_ge1
  have hhalf_logN : (1 / 2 : ℝ) * Real.log (N_isog : ℝ) ≤
      (α_GR g : ℝ) * (32 * (g : ℝ) ^ 2 * Real.log (14 * (g : ℝ)) +
        (1 / 2 : ℝ) * Real.log (Nat.factorial d : ℝ) + Real.log (C_0_WR g d) + H'1) := by
    have h1 : (1 / 2 : ℝ) * Real.log (N_isog : ℝ) ≤
        (α_GR g : ℝ) * (32 * (g : ℝ) ^ 2 * Real.log (14 * (g : ℝ)) +
          (1 / 2 : ℝ) * Real.log (d_Ktilde : ℝ) + Real.log M) := by linarith
    have h2 : 32 * (g : ℝ) ^ 2 * Real.log (14 * (g : ℝ)) +
        (1 / 2 : ℝ) * Real.log (d_Ktilde : ℝ) + Real.log M ≤
        32 * (g : ℝ) ^ 2 * Real.log (14 * (g : ℝ)) +
        (1 / 2 : ℝ) * Real.log (Nat.factorial d : ℝ) + Real.log (C_0_WR g d) + H'1 := by
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hα_nonneg)
  have hA_le_final : hFal_A ≤ C_WR g d * H'1 := by
    unfold C_WR
    have hB : 0 ≤ 32 * (g : ℝ) ^ 2 * Real.log (14 * (g : ℝ)) +
        (1 / 2 : ℝ) * Real.log (Nat.factorial d : ℝ) + Real.log (C_0_WR g d) := by positivity
    have hB_mul : 32 * (g : ℝ) ^ 2 * Real.log (14 * (g : ℝ)) +
        (1 / 2 : ℝ) * Real.log (Nat.factorial d : ℝ) + Real.log (C_0_WR g d) + H'1 ≤
        (32 * (g : ℝ) ^ 2 * Real.log (14 * (g : ℝ)) +
          (1 / 2 : ℝ) * Real.log (Nat.factorial d : ℝ) + Real.log (C_0_WR g d) + 1) * H'1 := by
      nlinarith
    have := mul_le_mul_of_nonneg_left hB_mul hα_nonneg
    linarith
  have h1_le_final : 1 ≤ C_WR g d * H'1 := by
    have hCWR := one_le_C_WR g d hg
    nlinarith
  exact max_le hA_le_final h1_le_final

/-- Lemma 5.5 (`lem:weil-res-height`) instantiated on `PublishedArithmeticInputs`. -/
theorem lem_5_5_weil_res_height_proved (S : PublishedArithmeticInputs)
    {g d : ℕ} (hg : 1 ≤ g) (hd : 1 ≤ d)
    (K : S.NF) (hdK : S.nfDeg K ≤ d) (A : S.AV K g) (P : S.Pts A) (hP : S.ZarDense P)
    (hnt : S.weilResPts A P ∉ S.torsSet (S.weilRes A)) :
    1 ≤ C_WR g d ∧
    max (S.hFal A) 1 ≤ C_WR g d * max (S.hFal (S.zarClosureObj (S.weilResPts A P) hnt)) 1 := by
  refine ⟨one_le_C_WR g d hg, ?_⟩
  rcases S.weilRes_surj_decomp A P hP hnt hg with
    ⟨K_σ, Q_σ, N_isog, hdim_le, hdim_ge, hN_pos, hremond, hgr14b, hfaltings⟩
  have hker_le : S.zarClosureDim (S.weilResPts A P) hnt - g ≤ g * (d - 1) := by
    have h1 : S.zarClosureDim (S.weilResPts A P) hnt ≤ g * d :=
      le_trans hdim_le (Nat.mul_le_mul_left g hdK)
    have h2 : g * d = g * (d - 1) + g := by
      cases d with
      | zero => omega
      | succ d' => simp [Nat.mul_add]
    omega
  have hdeg_le : S.nfDeg (S.galClosure K) ≤ Nat.factorial d :=
    le_trans (S.nfDeg_galClosure K) (Nat.factorial_le hdK)
  exact lem_5_5_weil_res_height_core_proved
    g d (S.nfDeg (S.galClosure K)) (S.zarClosureDim (S.weilResPts A P) hnt - g) N_isog
    (S.hFal A) (S.hFal (S.zarClosureObj (S.weilResPts A P) hnt)) (S.hFal K_σ) (S.hFal Q_σ)
    hg hd (S.nfDeg_pos _) hdeg_le hker_le hN_pos
    (S.bost_lower K_σ) hremond hgr14b hfaltings

end MerelLS
