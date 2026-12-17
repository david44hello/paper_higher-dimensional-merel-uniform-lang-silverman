/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import MerelLS.Defs.Core
public import MerelLS.Proofs.WeilResHeight
public import MerelLS.Proofs.SlopeFloor
public import MerelLS.Proofs.MasterEval

/-! # Non-Vacuity Consistency Witness

Constructs an explicit toy model satisfying `PublishedArithmeticInputs`, `Section3JetBridge`,
`ZarhinBundleBridge`, and `LinearSzpiroHyp` simultaneously, establishing mutual consistency
of all interface hypotheses. -/

@[expose] public section
noncomputable section

namespace MerelLS

open Real Finset

lemma N_cell_pos (g : ℕ) : 0 < N_cell g := by
  unfold N_cell
  cases g with
  | zero => norm_num
  | succ k =>
    have : 1 ≤ 2 * (k + 1) * (k + 1 + 2) := by nlinarith
    exact Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))

/-- Concrete toy model inhabiting `PublishedArithmeticInputs`. -/
def toyPublishedInputs : PublishedArithmeticInputs where
  NF := Unit
  Q := ()
  nfDeg := fun _ => 1
  nfDeg_Q := rfl
  nfDeg_pos := fun _ => le_rfl
  galClosure := fun _ => ()
  nfDeg_galClosure := fun _ => le_rfl
  AV := fun _ _ => Unit
  SymAmple := fun _ => Unit
  h0 := fun _ => 1
  h0_pos := fun _ => le_rfl
  h0_zero := fun _ => rfl
  minBundle := fun _ => ()
  minBundle_le := fun _ _ => le_rfl
  hFal := fun _ => 0
  Pts := fun _ => PUnit
  ptsGroup := fun _ => inferInstance
  torsSet := fun _ => {PUnit.unit}
  mem_torsSet := fun P => by
    constructor
    · intro _; exact ⟨1, Nat.zero_lt_one, rfl⟩
    · intro _; simp
  torsSet_zero := fun _ => rfl
  hhat := fun _ _ => 0
  hhat_nonneg := fun _ _ => le_rfl
  hhat_zsmul := fun _ _ _ => by simp
  hhat_parallelogram := fun _ _ _ => by simp
  hhat_tors := fun {_ _ _} _ {_} _ => rfl
  ProperSubAV := fun {_ g} _ => Fin g
  subDim := fun i => i.val
  subDim_lt := fun i => i.isLt
  subObj := fun _ => ()
  subIncl := fun _ => 0
  subIncl_injective := fun _ _ _ _ => Subsingleton.elim _ _
  subRestr := fun _ _ => ()
  hhat_subRestr := fun _ _ _ => rfl
  zeroSub := fun _ hg => ⟨0, hg⟩
  subDim_zeroSub := fun _ _ => rfl
  quotObj := fun _ => ()
  quotProj := fun _ => 0
  quotProj_ker := fun _ _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩
  ZarDense := fun _ => False
  zarClosureDim := fun _ h => False.elim (h (by simp))
  zarClosureDim_pos := fun _ h => False.elim (h (by simp))
  zarClosureDim_le := fun _ h => False.elim (h (by simp))
  zarClosureObj := fun _ h => False.elim (h (by simp))
  zarClosureIncl := fun _ h => False.elim (h (by simp))
  zarClosureRestr := fun _ h => False.elim (h (by simp))
  hhat_zarClosureRestr := fun _ h => False.elim (h (by simp))
  zarClosureQuot := fun _ h => False.elim (h (by simp))
  zarClosureOrder := fun _ h => False.elim (h (by simp))
  zarClosureOrder_pos := fun _ h => False.elim (h (by simp))
  zarClosureOrder_le_tors := fun _ h => False.elim (h (by simp))
  zarClosureLift := fun _ h => False.elim (h (by simp))
  zarClosureLift_eq := fun _ h => False.elim (h (by simp))
  zarClosureLift_dense := fun _ h => False.elim (h (by simp))
  zarDense_not_tors := fun _ h => False.elim h
  degOneTransfer := fun _ _ _ _ => ⟨(), (), PUnit.unit, rfl, rfl, fun h => h⟩
  D_G := fun _ => 1
  D_G_pos := fun _ => le_rfl
  S_G_logsum := fun _ => 0
  S_G_logsum_nonneg := fun _ => le_rfl
  badPrimes := fun _ => ∅
  B_mult := fun _ => ∅
  B_pg := fun _ => ∅
  bad_prime_ge_two := fun _ _ hp => absurd hp (Finset.notMem_empty _)
  B_mult_sub := fun _ => Finset.empty_subset _
  B_pg_sub := fun _ => Finset.empty_subset _
  B_mult_pg_disj := fun _ => Finset.disjoint_empty_left _
  bad_SG_logsum_le := fun _ => by simp
  d_K' := fun _ => 1
  d_K'_pos := fun _ => le_rfl
  d_K'_le := fun _ => le_rfl
  e_pg := fun _ _ => 1
  e_pg_pos := fun _ _ => le_rfl
  e_pg_le := fun _ _ _ => le_rfl
  e_mult := fun _ _ => 1
  e_mult_pos := fun _ _ => le_rfl
  e_mult_le := fun _ _ _ => le_rfl
  W_mult := fun _ => ∅
  logN_w := fun _ _ => 0
  logN_w_nonneg := fun _ _ => le_rfl
  phiCard_w := fun _ _ => 1
  phiCard_w_pos := fun _ _ => le_rfl
  toricRank_w := fun _ _ => 1
  toricRank_w_pos := fun _ _ => le_rfl
  W_mult_norm_sum := fun _ => by simp
  siegelDiag := fun _ _ _ => Real.sqrt 3 / 2
  siegelDiag_ge := fun _ _ _ => le_rfl
  cellIdx := fun {g} _ _ _ => ⟨0, N_cell_pos g⟩
  zarhinObj := fun _ => ()
  hFal_zarhin := fun _ => by simp
  tors_zarhin_embed := fun _ => by simp
  bost_lower := fun {_ g} _ => by
    have hκ := le_of_lt κ_Bost_pos
    have hg : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    linarith [mul_nonneg hκ hg]
  gr14b_min_pol := fun {_ g} _ hg => by
    refine ⟨(), ?_⟩
    unfold ω_GR α_GR
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    -- g! ≤ (14 * g)^(64 * g^2 * 1024 * g^3) since g! ≤ g^g ≤ (14*g)^g
    have hfac_le : (Nat.factorial g : ℝ) ≤ (14 * (g : ℝ)) ^ g := by
      have hnat : Nat.factorial g ≤ (14 * g) ^ g :=
        le_trans (Nat.factorial_le_pow g) (Nat.pow_le_pow_left (by omega) g)
      exact_mod_cast hnat
    have hexp_le : g ≤ (64 * g ^ 2) * (2 ^ 10 * g ^ 3) := by
      have h1 : 1 ≤ 64 * g ^ 2 := by nlinarith
      have h2 : g ≤ 2 ^ 10 * g ^ 3 := by nlinarith
      exact le_trans h2 (Nat.le_mul_of_pos_left _ (by omega))
    have h14g_ge1 : (1 : ℝ) ≤ 14 * (g : ℝ) := by linarith
    have hpow_le : (14 * (g : ℝ)) ^ g ≤ ((14 * (g : ℝ)) ^ (64 * g ^ 2)) ^ (2 ^ 10 * g ^ 3) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ h14g_ge1 hexp_le
    have hM_ge1 : (1 : ℝ) ≤ max (max (0 - (g : ℝ) / 2 * Real.log Real.pi) (Real.log (1 : ℝ))) 1 :=
      le_max_right _ _
    have hM2_ge1 : (1 : ℝ) ≤ (max (max (0 - (g : ℝ) / 2 * Real.log Real.pi)
        (Real.log (1 : ℝ))) 1) ^ 2 := one_le_pow₀ hM_ge1
    have hbase : (14 * (g : ℝ)) ^ (64 * g ^ 2) ≤
        (14 * (g : ℝ)) ^ (64 * g ^ 2) * 1 *
          (max (max (0 - (g : ℝ) / 2 * Real.log Real.pi) (Real.log (1 : ℝ))) 1) ^ 2 := by
      have hnn : (0 : ℝ) ≤ (14 * (g : ℝ)) ^ (64 * g ^ 2) := by positivity
      nlinarith
    have hpow2 := pow_le_pow_left₀ (by positivity) hbase (2 ^ 10 * g ^ 3)
    simp only [Nat.cast_one, mul_one] at hpow2 ⊢
    exact le_trans hfac_le (le_trans hpow_le hpow2)
  djs22_ppav_voronoi := fun {g} _ => by
    refine ⟨fun _ => 0, fun _ => 1, fun w hw => absurd hw (Finset.notMem_empty _), ?_⟩
    simp only [Finset.sum_empty, mul_zero, add_zero, zero_sub]
    have hlog_le : Real.log Real.pi ≤ Real.log (Real.pi * Real.sqrt 2) := by
      apply Real.log_le_log Real.pi_pos
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [Real.pi_pos]
    have hpi_nn : 0 ≤ Real.log Real.pi := le_of_lt log_pi_pos
    push_cast
    nlinarith
  smallPointsSet := fun _ _ T => if 0 ≤ T then {PUnit.unit} else ∅
  mem_smallPointsSet := fun _ _ T x => by
    split_ifs with h
    · simp [h]
    · simp [h]
  weilRes := fun _ => ()
  weilResPts := fun _ => AddEquiv.refl PUnit
  weilResBundle := fun _ => ()
  hhat_weilResBundle := fun _ _ => by simp
  weilRes_surj_decomp := fun _ _ hP => False.elim hP
  torsPointField := fun _ _ _ => Empty
  torsPointOrder := fun e => Empty.elim e
  torsPointLift := fun e => Empty.elim e

def toyEvalConst : EvalConstants toyPublishedInputs.D_G where
  b_mult := fun _ => 1
  b_inf := fun _ => 1
  r_0 := fun _ => 1
  hb_mult_pos := fun _ _ => by norm_num
  hb_inf_pos := fun _ _ => by norm_num
  hr_0_pos := fun _ _ => by norm_num

private lemma card_image_subsingleton {α β : Type} [Subsingleton β] [DecidableEq β]
    (f : α → β) (Γ : Finset α) (hΓ : Γ.Nonempty) :
    (Γ.image f).card = 1 := by
  rcases hΓ with ⟨a, ha⟩
  refine Finset.card_eq_one.mpr ⟨f a, ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_singleton]
  exact ⟨fun _ => Subsingleton.elim _ _, fun hx => ⟨a, ha, hx.symm⟩⟩

def toySection3Bridge : Section3JetBridge toyPublishedInputs where
  evalConst := toyEvalConst
  jet_eval_asymp := fun {g} A L Γ _ hg hΓ_ne _ N_val _ hN_min hN_gt => by
    -- In the toy model, cosetRatio at zeroSub is 1, while N_thresh g ≥ 16 > 1: contradiction!
    have hN_le1 : N_val ≤ 1 := by
      have h0 := hN_min (toyPublishedInputs.zeroSub A (by omega))
      have hcard : @Finset.card (toyPublishedInputs.Pts
          (toyPublishedInputs.quotObj (toyPublishedInputs.zeroSub A (by omega))))
          (@Finset.image _ _ (Classical.decEq _)
            (toyPublishedInputs.quotProj (toyPublishedInputs.zeroSub A (by omega))) Γ) = 1 :=
        @card_image_subsingleton _ _ (inferInstanceAs (Subsingleton PUnit)) (Classical.decEq _) _ Γ hΓ_ne
      rw [hcard] at h0
      have hh1 : toyPublishedInputs.h0 (toyPublishedInputs.subRestr
          (toyPublishedInputs.zeroSub A (by omega)) L) = 1 := rfl
      have hh2 : toyPublishedInputs.h0 L = 1 := rfl
      rw [hh1, hh2] at h0
      simpa using h0
    have hlam_pos : 0 < toyEvalConst.lambda0 g :=
      toyEvalConst.lambda0_pos toyPublishedInputs.D_G_pos hg
    have hlam_le : toyEvalConst.lambda0 g ≤ 1 / 2 :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    have hNthresh_ge : 16 ≤ toyEvalConst.N_thresh g := by
      unfold EvalConstants.N_thresh
      rw [le_div_iff₀ hlam_pos]
      have hg_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      nlinarith
    linarith

def toyZarhinBridge : ZarhinBundleBridge toyPublishedInputs where
  zarhinBundle := fun _ => ()
  h0_zarhinBundle := fun _ => rfl
  zarhinPi := fun _ => 0
  hhat_zarhinPi := fun _ _ => by simp [toyPublishedInputs]
  zarhinPi_dense_quot_dim_le := fun _ _ _ hP => False.elim hP

/-- Non-vacuity consistency witness proved in Lean. -/
theorem nonempty_arithmetic_system_proved :
    ∃ (S : PublishedArithmeticInputs),
      Nonempty (Section3JetBridge S) ∧
      Nonempty (ZarhinBundleBridge S) ∧
      ∃ P : SzpiroParams, ∀ r : ℕ, S.LinearSzpiroHyp r P := by
  refine ⟨toyPublishedInputs, ⟨toySection3Bridge⟩, ⟨toyZarhinBridge⟩, ?_⟩
  refine ⟨{ C1Q := fun _ => 1, C2 := fun _ => 1,
            hC1Q_pos := fun _ _ => by norm_num,
            hC2_pos := fun _ _ => by norm_num }, ?_⟩
  intro r g' _ _ _
  simp [toyPublishedInputs]

end MerelLS
