/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import MerelLS.Defs.Core
public import MerelLS.Proofs.WeilResHeight
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev

/-! # Section 2.1(5) & Section 4.1: Boundary Height `96` Bound, Local Floors, Slope Floor, Minimal Polarization

Proves:
- `voronoi_ball_const_ge_proved` (§2.1(5) Voronoi rearrangement constant `≥ 1/12`),
- `djs22_boundary_96_proved` (§2.1(5) eq. (2.6) restricted `96` bound derived from the combined `dJS22` + Voronoi moment input),
- `lem_4_1_local_floors_proved` (Lemma 4.1 all 3 parts),
- `prop_4_2_slope_floor_proved` (Proposition 4.2 three-case universal linear slope floor),
- `cor_4_3_min_pol_ratio_proved` (Corollary 4.3 universal slope-ratio bound for minimal polarizations). -/

@[expose] public section
noncomputable section

namespace MerelLS

open Real Finset

/-- §2.1(5): Voronoi Euclidean-ball rearrangement constant `r / ((r + 2) v_r^{2/r}) ≥ 1/12`. -/
theorem voronoi_ball_const_ge_proved (r : ℕ) (hr : 1 ≤ r) (v_r : ℝ)
    (hv_pos : 0 < v_r) (hv_le : v_r ≤ (2 : ℝ) ^ r) :
    (1 / 12 : ℝ) ≤ (r : ℝ) / (((r + 2 : ℕ) : ℝ) * v_r ^ ((2 : ℝ) / (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hexp_pos : 0 ≤ (2 : ℝ) / (r : ℝ) := by positivity
  have hv_pow_le : v_r ^ ((2 : ℝ) / (r : ℝ)) ≤ 4 := by
    calc v_r ^ ((2 : ℝ) / (r : ℝ))
        ≤ ((2 : ℝ) ^ r) ^ ((2 : ℝ) / (r : ℝ)) :=
          Real.rpow_le_rpow (le_of_lt hv_pos) hv_le hexp_pos
      _ = ((2 : ℝ) ^ (r : ℝ)) ^ ((2 : ℝ) / (r : ℝ)) := by rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((r : ℝ) * ((2 : ℝ) / (r : ℝ))) := by
          rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ (2 : ℝ) := by
          congr 1; field_simp [ne_of_gt hr_pos]
      _ = 4 := by norm_num
  have hv_pow_pos : 0 < v_r ^ ((2 : ℝ) / (r : ℝ)) := Real.rpow_pos_of_pos hv_pos _
  have hden_pos : 0 < ((r + 2 : ℕ) : ℝ) * v_r ^ ((2 : ℝ) / (r : ℝ)) := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 12) hden_pos]
  push_cast
  nlinarith

/-- §2.1(5) eq. (2.6): Restricted `96` boundary height bound derived in Lean from the combined
`dJS22` + Voronoi ball-rearrangement moment input over `W_mult` above `B_mult`. -/
theorem djs22_boundary_96_proved (S : PublishedArithmeticInputs) {g : ℕ} (A : S.AV S.Q g) :
    S.h_partial_fin_Bmult A ≤ 96 * S.hFal A + 96 * (g : ℝ) * Real.log (Real.pi * Real.sqrt 2) := by
  rcases S.djs22_ppav_voronoi A with ⟨I_w, v_w, hlocal, hglobal⟩
  have hsum_le :
      (1 / 12 : ℝ) *
        ∑ w ∈ S.W_mult A,
          ((S.phiCard_w A w : ℝ) ^ ((1 : ℝ) / (S.toricRank_w A w : ℝ))) * S.logN_w A w ≤
        ∑ w ∈ S.W_mult A, (2 * I_w w) * S.logN_w A w := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w hw
    rcases hlocal w hw with ⟨hv_pos, hv_le, hI⟩
    have hr8 : 1 ≤ 8 * S.toricRank_w A w := by
      have := S.toricRank_w_pos A w
      omega
    have hconst := voronoi_ball_const_ge_proved (8 * S.toricRank_w A w) hr8 (v_w w) hv_pos hv_le
    have hphi_nonneg : 0 ≤ (S.phiCard_w A w : ℝ) ^ ((1 : ℝ) / (S.toricRank_w A w : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h1 : (1 / 12 : ℝ) * ((S.phiCard_w A w : ℝ) ^ ((1 : ℝ) / (S.toricRank_w A w : ℝ))) ≤
        2 * I_w w :=
      le_trans (mul_le_mul_of_nonneg_right hconst hphi_nonneg) hI
    have hlog_nn := S.logN_w_nonneg A w
    have h2 := mul_le_mul_of_nonneg_right h1 hlog_nn
    linarith
  have hd_pos : (0 : ℝ) < (S.d_K' A : ℝ) := by exact_mod_cast S.d_K'_pos A
  have hscaled : (1 / 12 : ℝ) * S.h_partial_fin_Bmult A ≤
      (1 / (S.d_K' A : ℝ)) * ∑ w ∈ S.W_mult A, (2 * I_w w) * S.logN_w A w := by
    unfold PublishedArithmeticInputs.h_partial_fin_Bmult
    have := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (S.d_K' A : ℝ))
    linarith
  have hZ := S.hFal_zarhin A
  have hpi_nn : 0 ≤ ((8 * g : ℕ) : ℝ) / 2 * Real.log Real.pi := by
    positivity [le_of_lt log_pi_pos]
  linarith

lemma C_3_pos (g : ℕ) : 0 < C_3 g := by
  unfold C_3
  have hpi2 : (1 : ℝ) < Real.pi * Real.sqrt 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.pi_gt_three]
  have hlog : 0 < Real.log (Real.pi * Real.sqrt 2) := Real.log_pos hpi2
  positivity

lemma Δ_mult_nonneg (S : PublishedArithmeticInputs) {g : ℕ} (A : S.AV S.Q g) :
    0 ≤ S.Δ_mult A := by
  unfold PublishedArithmeticInputs.Δ_mult
  have hd_pos : (0 : ℝ) < (S.d_K' A : ℝ) := by exact_mod_cast S.d_K'_pos A
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro w _
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (S.logN_w_nonneg A w)

lemma Δ_pg_nonneg (S : PublishedArithmeticInputs) {g : ℕ} (A : S.AV S.Q g) :
    0 ≤ S.Δ_pg A := by
  unfold PublishedArithmeticInputs.Δ_pg
  apply Finset.sum_nonneg
  intro p hp
  have hp2 : 2 ≤ p := S.bad_prime_ge_two A p (S.B_pg_sub A hp)
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have he : (0 : ℝ) < (S.e_pg A p : ℝ) := by exact_mod_cast S.e_pg_pos A p
  positivity

lemma S_mult_nonneg (S : PublishedArithmeticInputs) {g : ℕ} (A : S.AV S.Q g) :
    0 ≤ S.S_mult A := by
  unfold PublishedArithmeticInputs.S_mult
  apply Finset.sum_nonneg
  intro p hp
  have hp2 : 2 ≤ p := S.bad_prime_ge_two A p (S.B_mult_sub A hp)
  exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))

lemma S_pg_nonneg (S : PublishedArithmeticInputs) {g : ℕ} (A : S.AV S.Q g) :
    0 ≤ S.S_pg A := by
  unfold PublishedArithmeticInputs.S_pg
  apply Finset.sum_nonneg
  intro p hp
  have hp2 : 2 ≤ p := S.bad_prime_ge_two A p (S.B_pg_sub A hp)
  exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))

/-- Lemma 4.1 (`lem:local-floors`): Exact local lower bounds on `Δ_mult`, `Δ_pg`, and `Δ_∞`. -/
theorem lem_4_1_local_floors_proved (S : PublishedArithmeticInputs) {g : ℕ} (_hg : 1 ≤ g)
    (A : S.AV S.Q g) (L : S.SymAmple A) :
    let H := max (S.hFal A) 1
    (S.S_mult A) ^ 2 / ((S.D_G g : ℝ) ^ 2 * C_3 g * H) ≤ S.Δ_mult A ∧
    S.S_pg A / (S.D_G g : ℝ) ≤ S.Δ_pg A ∧
    (Real.sqrt 3 / 2) * (g : ℝ) ≤ S.Δ_inf A L := by
  dsimp only
  set H : ℝ := max (S.hFal A) 1
  have hH_ge1 : 1 ≤ H := le_max_right _ _
  have hH_pos : 0 < H := by linarith
  have hD_pos : (0 : ℝ) < (S.D_G g : ℝ) := by exact_mod_cast S.D_G_pos g
  have hd_pos : (0 : ℝ) < (S.d_K' A : ℝ) := by exact_mod_cast S.d_K'_pos A
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): Multiplicative Cauchy--Schwarz via de Jong--Shokrieh
    have hnorm_ge : S.S_mult A / (S.D_G g : ℝ) ≤
        (1 / (S.d_K' A : ℝ)) * ∑ w ∈ S.W_mult A, S.logN_w A w := by
      rw [S.W_mult_norm_sum A]
      unfold PublishedArithmeticInputs.S_mult
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro p hp
      rw [← div_eq_mul_inv]
      have hp2 : 2 ≤ p := S.bad_prime_ge_two A p (S.B_mult_sub A hp)
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have he_pos : (0 : ℝ) < (S.e_mult A p : ℝ) := by exact_mod_cast S.e_mult_pos A p
      have he_le : (S.e_mult A p : ℝ) ≤ (S.D_G g : ℝ) := by
        exact_mod_cast le_trans (S.e_mult_le A p hp) (S.d_K'_le A)
      exact div_le_div_of_nonneg_left hlog_nn he_pos he_le
    -- Apply Cauchy--Schwarz to f w and g w on W_mult A
    let f : ℕ → ℝ := fun w =>
      ((S.phiCard_w A w : ℝ) ^ ((1 : ℝ) / (2 * (S.toricRank_w A w : ℝ)))) *
        Real.sqrt (S.logN_w A w)
    let k : ℕ → ℝ := fun w =>
      ((S.phiCard_w A w : ℝ) ^ (-(1 : ℝ) / (2 * (S.toricRank_w A w : ℝ)))) *
        Real.sqrt (S.logN_w A w)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S.W_mult A) f k
    have hfg : ∑ w ∈ S.W_mult A, f w * k w = ∑ w ∈ S.W_mult A, S.logN_w A w := by
      apply Finset.sum_congr rfl
      intro w _
      dsimp only [f, k]
      have hphi_pos : (0 : ℝ) < (S.phiCard_w A w : ℝ) := by exact_mod_cast S.phiCard_w_pos A w
      have hrpow_one :
          (S.phiCard_w A w : ℝ) ^ ((1 : ℝ) / (2 * (S.toricRank_w A w : ℝ))) *
          (S.phiCard_w A w : ℝ) ^ (-(1 : ℝ) / (2 * (S.toricRank_w A w : ℝ))) = 1 := by
        rw [← Real.rpow_add hphi_pos]
        have hzero : (1 : ℝ) / (2 * (S.toricRank_w A w : ℝ)) +
            -(1 : ℝ) / (2 * (S.toricRank_w A w : ℝ)) = 0 := by ring
        rw [hzero, Real.rpow_zero]
      have hsq : Real.sqrt (S.logN_w A w) * Real.sqrt (S.logN_w A w) = S.logN_w A w :=
        Real.mul_self_sqrt (S.logN_w_nonneg A w)
      calc _ = ((S.phiCard_w A w : ℝ) ^ ((1 : ℝ) / (2 * (S.toricRank_w A w : ℝ))) *
                (S.phiCard_w A w : ℝ) ^ (-(1 : ℝ) / (2 * (S.toricRank_w A w : ℝ)))) *
               (Real.sqrt (S.logN_w A w) * Real.sqrt (S.logN_w A w)) := by ring
        _ = 1 * S.logN_w A w := by rw [hrpow_one, hsq]
        _ = S.logN_w A w := one_mul _
    have hf2 : ∑ w ∈ S.W_mult A, (f w) ^ 2 =
        ∑ w ∈ S.W_mult A,
          ((S.phiCard_w A w : ℝ) ^ ((1 : ℝ) / (S.toricRank_w A w : ℝ))) * S.logN_w A w := by
      apply Finset.sum_congr rfl
      intro w _
      dsimp only [f]
      have hphi_nn : (0 : ℝ) ≤ (S.phiCard_w A w : ℝ) := Nat.cast_nonneg _
      rw [mul_pow, Real.sq_sqrt (S.logN_w_nonneg A w), ← Real.rpow_natCast,
          ← Real.rpow_mul hphi_nn]
      congr 2
      have hr_ne : (S.toricRank_w A w : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (S.toricRank_w_pos A w))
      push_cast; field_simp [hr_ne]
    have hk2 : ∑ w ∈ S.W_mult A, (k w) ^ 2 =
        ∑ w ∈ S.W_mult A,
          ((S.phiCard_w A w : ℝ) ^ (-(1 : ℝ) / (S.toricRank_w A w : ℝ))) * S.logN_w A w := by
      apply Finset.sum_congr rfl
      intro w _
      dsimp only [k]
      have hphi_nn : (0 : ℝ) ≤ (S.phiCard_w A w : ℝ) := Nat.cast_nonneg _
      rw [mul_pow, Real.sq_sqrt (S.logN_w_nonneg A w), ← Real.rpow_natCast,
          ← Real.rpow_mul hphi_nn]
      congr 2
      have hr_ne : (S.toricRank_w A w : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (S.toricRank_w_pos A w))
      push_cast; field_simp [hr_ne]
    rw [hfg, hf2, hk2] at hcs
    have hcs_norm : ((1 / (S.d_K' A : ℝ)) * ∑ w ∈ S.W_mult A, S.logN_w A w) ^ 2 ≤
        S.h_partial_fin_Bmult A * S.Δ_mult A := by
      unfold PublishedArithmeticInputs.h_partial_fin_Bmult PublishedArithmeticInputs.Δ_mult
      have hinv2 : (0 : ℝ) ≤ (1 / (S.d_K' A : ℝ)) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hcs hinv2
      linarith
    have hS_sq : (S.S_mult A / (S.D_G g : ℝ)) ^ 2 ≤ S.h_partial_fin_Bmult A * S.Δ_mult A := by
      have hS_nn : 0 ≤ S.S_mult A / (S.D_G g : ℝ) := div_nonneg (S_mult_nonneg S A) (le_of_lt hD_pos)
      exact le_trans (pow_le_pow_left₀ hS_nn hnorm_ge 2) hcs_norm
    have hbdry : S.h_partial_fin_Bmult A ≤ C_3 g * H := by
      have h96 := djs22_boundary_96_proved S A
      unfold C_3
      have hpi2 : 0 ≤ Real.log (Real.pi * Real.sqrt 2) := by
        apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith [Real.pi_gt_three]
      have hFal_le : S.hFal A ≤ H := le_max_left _ _
      have hterm_nn : 0 ≤ 96 * (g : ℝ) * Real.log (Real.pi * Real.sqrt 2) := by positivity
      nlinarith
    have hprod : (S.S_mult A / (S.D_G g : ℝ)) ^ 2 ≤ (C_3 g * H) * S.Δ_mult A :=
      le_trans hS_sq (mul_le_mul_of_nonneg_right hbdry (Δ_mult_nonneg S A))
    have hC3_pos : 0 < C_3 g := C_3_pos g
    have hden_pos : 0 < (S.D_G g : ℝ) ^ 2 * C_3 g * H := by positivity
    rw [div_le_iff₀ hden_pos]
    rw [div_pow] at hprod
    have hD2_pos : 0 < (S.D_G g : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hD2_pos] at hprod
    linarith
  · -- Part (2): Tame potentially good floor
    unfold PublishedArithmeticInputs.S_pg PublishedArithmeticInputs.Δ_pg
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    rw [← div_eq_mul_inv]
    have hp2 : 2 ≤ p := S.bad_prime_ge_two A p (S.B_pg_sub A hp)
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have he_pos : (0 : ℝ) < (S.e_pg A p : ℝ) := by exact_mod_cast S.e_pg_pos A p
    have he_le : (S.e_pg A p : ℝ) ≤ (S.D_G g : ℝ) := by
      exact_mod_cast le_trans (S.e_pg_le A p hp) (S.d_K'_le A)
    exact div_le_div_of_nonneg_left hlog_nn he_pos he_le
  · -- Part (3): Archimedean Siegel-reduction floor
    unfold PublishedArithmeticInputs.Δ_inf
    calc (Real.sqrt 3 / 2) * (g : ℝ)
        = ∑ _i : Fin g, (Real.sqrt 3 / 2) := by simp [mul_comm]
      _ ≤ ∑ i : Fin g, S.siegelDiag A L i := Finset.sum_le_sum fun i _ => S.siegelDiag_ge A L i

lemma c_star_pos (D_G : ℕ → ℕ) (hD : ∀ g, 1 ≤ D_G g) (P : SzpiroParams)
    (S_G_logsum : ℕ → ℝ) (_hSG : ∀ g, 0 ≤ S_G_logsum g) {g : ℕ} (hg : 1 ≤ g) :
    0 < c_star D_G P S_G_logsum g := by
  unfold c_star
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hD_pos : (0 : ℝ) < (D_G g : ℝ) := by exact_mod_cast hD g
  have hC1_pos : 0 < P.C1Q g := P.hC1Q_pos g hg
  have hH0_pos : 0 < H_0 P S_G_logsum g := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hC3_pos : 0 < C_3 g := C_3_pos g
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  apply lt_min
  · apply lt_min
    · positivity
    · positivity
  · positivity

/-- Absorbed Szpiro inequality eq. (4.1): `hFal(A) ≤ C1Q(g) (S_mult + S_pg) + C̃_2(g)`. -/
lemma szpiro_absorbed (S : PublishedArithmeticInputs) (P : SzpiroParams)
    {g : ℕ} (hg : 1 ≤ g) (hSzp : S.LinearSzpiroHyp g P) (A : S.AV S.Q g) :
    S.hFal A ≤ P.C1Q g * (S.S_mult A + S.S_pg A) + C2_tilde P S.S_G_logsum g := by
  have hraw := hSzp g hg le_rfl A
  have hsub : S.B_mult A ∪ S.B_pg A ⊆ S.badPrimes A :=
    Finset.union_subset (S.B_mult_sub A) (S.B_pg_sub A)
  have hsplit : ∑ p ∈ S.badPrimes A, Real.log (p : ℝ) =
      (∑ p ∈ S.B_mult A ∪ S.B_pg A, Real.log (p : ℝ)) +
      (∑ p ∈ S.badPrimes A \ (S.B_mult A ∪ S.B_pg A), Real.log (p : ℝ)) := by
    rw [← Finset.sum_sdiff hsub, add_comm]
  have hunion : ∑ p ∈ S.B_mult A ∪ S.B_pg A, Real.log (p : ℝ) = S.S_mult A + S.S_pg A := by
    unfold PublishedArithmeticInputs.S_mult PublishedArithmeticInputs.S_pg
    exact Finset.sum_union (S.B_mult_pg_disj A)
  have hSG := S.bad_SG_logsum_le A
  have hC1_nn : 0 ≤ P.C1Q g := le_of_lt (P.hC1Q_pos g hg)
  unfold C2_tilde
  rw [hsplit, hunion] at hraw
  nlinarith

/-- Proposition 4.2 (`prop:slope-floor`): Three-case universal linear slope floor. -/
theorem prop_4_2_slope_floor_proved (S : PublishedArithmeticInputs) (P : SzpiroParams)
    {g : ℕ} (hg : 1 ≤ g) (hSzp : S.LinearSzpiroHyp g P)
    (A : S.AV S.Q g) (L : S.SymAmple A) :
    0 < c_star S.D_G P S.S_G_logsum g ∧
    c_star S.D_G P S.S_G_logsum g * max (S.hFal A) 1 ≤ S.Δ_tot A L := by
  refine ⟨c_star_pos S.D_G S.D_G_pos P S.S_G_logsum S.S_G_logsum_nonneg hg, ?_⟩
  set H : ℝ := max (S.hFal A) 1
  have hH_ge1 : 1 ≤ H := le_max_right _ _
  have hH_pos : 0 < H := by linarith
  have hfloors := lem_4_1_local_floors_proved S hg A L
  rcases hfloors with ⟨hmult, hpg, hinf⟩
  have hΔ_mult_nn := Δ_mult_nonneg S A
  have hΔ_pg_nn := Δ_pg_nonneg S A
  have hΔ_inf_nn : 0 ≤ S.Δ_inf A L :=
    le_trans (by positivity : (0 : ℝ) ≤ (Real.sqrt 3 / 2) * (g : ℝ)) hinf
  have hH0_pos : 0 < H_0 P S.S_G_logsum g :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hD_pos : (0 : ℝ) < (S.D_G g : ℝ) := by exact_mod_cast S.D_G_pos g
  have hC1_pos : 0 < P.C1Q g := P.hC1Q_pos g hg
  have hC3_pos : 0 < C_3 g := C_3_pos g
  by_cases hcase1 : H ≤ H_0 P S.S_G_logsum g
  · -- Case 1: H ≤ H_0(g) (archimedean Siegel-reduction floor)
    have hc1 : c_star S.D_G P S.S_G_logsum g ≤ Real.sqrt 3 * (g : ℝ) / (2 * H_0 P S.S_G_logsum g) :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    have hstep : Real.sqrt 3 * (g : ℝ) / (2 * H_0 P S.S_G_logsum g) * H ≤
        (Real.sqrt 3 / 2) * (g : ℝ) := by
      have h1 : H / H_0 P S.S_G_logsum g ≤ 1 := (div_le_one hH0_pos).mpr hcase1
      have h2 : 0 ≤ (Real.sqrt 3 / 2) * (g : ℝ) := by positivity
      calc Real.sqrt 3 * (g : ℝ) / (2 * H_0 P S.S_G_logsum g) * H
          = ((Real.sqrt 3 / 2) * (g : ℝ)) * (H / H_0 P S.S_G_logsum g) := by ring
        _ ≤ ((Real.sqrt 3 / 2) * (g : ℝ)) * 1 := mul_le_mul_of_nonneg_left h1 h2
        _ = (Real.sqrt 3 / 2) * (g : ℝ) := mul_one _
    have htot : S.Δ_inf A L ≤ S.Δ_tot A L := by
      unfold PublishedArithmeticInputs.Δ_tot; linarith
    calc c_star S.D_G P S.S_G_logsum g * H
        ≤ Real.sqrt 3 * (g : ℝ) / (2 * H_0 P S.S_G_logsum g) * H :=
          mul_le_mul_of_nonneg_right hc1 (le_of_lt hH_pos)
      _ ≤ (Real.sqrt 3 / 2) * (g : ℝ) := hstep
      _ ≤ S.Δ_inf A L := hinf
      _ ≤ S.Δ_tot A L := htot
  · -- Cases 2 & 3: H > H_0(g) = max(2 C̃_2(g), 1)
    push Not at hcase1
    have hH_gt1 : 1 < H := lt_of_le_of_lt (le_max_right _ _) hcase1
    have hH_eq : H = S.hFal A := by
      unfold H
      rcases max_choice (S.hFal A) 1 with h | h
      · exact h
      · linarith
    have hC2_lt : C2_tilde P S.S_G_logsum g < H / 2 := by
      have h2 : 2 * C2_tilde P S.S_G_logsum g < H := lt_of_le_of_lt (le_max_left _ _) hcase1
      linarith
    have hszp := szpiro_absorbed S P hg hSzp A
    rw [← hH_eq] at hszp
    have hsum_gt : H / (2 * P.C1Q g) < S.S_mult A + S.S_pg A := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * P.C1Q g)]
      linarith
    by_cases hcase2 : H / (4 * P.C1Q g) ≤ S.S_pg A
    · -- Case 2: S_pg ≥ H / (4 C1Q)
      have hc2 : c_star S.D_G P S.S_G_logsum g ≤ 1 / (4 * (S.D_G g : ℝ) * P.C1Q g) :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      have htot : S.Δ_pg A ≤ S.Δ_tot A L := by
        unfold PublishedArithmeticInputs.Δ_tot; linarith
      calc c_star S.D_G P S.S_G_logsum g * H
          ≤ (1 / (4 * (S.D_G g : ℝ) * P.C1Q g)) * H :=
            mul_le_mul_of_nonneg_right hc2 (le_of_lt hH_pos)
        _ = (H / (4 * P.C1Q g)) / (S.D_G g : ℝ) := by ring
        _ ≤ S.S_pg A / (S.D_G g : ℝ) := div_le_div_of_nonneg_right hcase2 (le_of_lt hD_pos)
        _ ≤ S.Δ_pg A := hpg
        _ ≤ S.Δ_tot A L := htot
    · -- Case 3: S_mult ≥ H / (4 C1Q)
      push Not at hcase2
      have hcase3 : H / (4 * P.C1Q g) ≤ S.S_mult A := by
        have : H / (4 * P.C1Q g) + H / (4 * P.C1Q g) = H / (2 * P.C1Q g) := by ring
        linarith
      have hc3 : c_star S.D_G P S.S_G_logsum g ≤
          1 / (16 * (S.D_G g : ℝ) ^ 2 * (P.C1Q g) ^ 2 * C_3 g) :=
        min_le_right _ _
      have htot : S.Δ_mult A ≤ S.Δ_tot A L := by
        unfold PublishedArithmeticInputs.Δ_tot; linarith
      have hsq : (H / (4 * P.C1Q g)) ^ 2 ≤ (S.S_mult A) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcase3 2
      have hden_pos : 0 < (S.D_G g : ℝ) ^ 2 * C_3 g * H := by positivity
      calc c_star S.D_G P S.S_G_logsum g * H
          ≤ (1 / (16 * (S.D_G g : ℝ) ^ 2 * (P.C1Q g) ^ 2 * C_3 g)) * H :=
            mul_le_mul_of_nonneg_right hc3 (le_of_lt hH_pos)
        _ = (H / (4 * P.C1Q g)) ^ 2 / ((S.D_G g : ℝ) ^ 2 * C_3 g * H) := by
            field_simp [ne_of_gt hD_pos, ne_of_gt hC1_pos, ne_of_gt hC3_pos, ne_of_gt hH_pos]
            ring
        _ ≤ (S.S_mult A) ^ 2 / ((S.D_G g : ℝ) ^ 2 * C_3 g * H) :=
            div_le_div_of_nonneg_right hsq (le_of_lt hden_pos)
        _ ≤ S.Δ_mult A := hmult
        _ ≤ S.Δ_tot A L := htot

/-- Corollary 4.3 (`cor:min-pol-ratio`): Universal slope-ratio bound for minimal polarizations. -/
theorem cor_4_3_min_pol_ratio_proved (S : PublishedArithmeticInputs) (P : SzpiroParams)
    {g : ℕ} (hg : 1 ≤ g) (hSzp : S.LinearSzpiroHyp g P) (A : S.AV S.Q g) :
    (max (S.hFal A) 1 + Real.log (S.h0 (S.minBundle A) : ℝ)) / S.Δ_tot A (S.minBundle A) ≤
      Ξ_bound S.D_G P S.S_G_logsum g := by
  set H : ℝ := max (S.hFal A) 1
  have hH_ge1 : 1 ≤ H := le_max_right _ _
  have hH_pos : 0 < H := by linarith
  have hg_real : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  rcases S.gr14b_min_pol A hg with ⟨L_0, hL0⟩
  have hmin_le : (S.h0 (S.minBundle A) : ℝ) ≤ (S.h0 L_0 : ℝ) := by
    exact_mod_cast S.minBundle_le A L_0
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial g : ℝ) := by exact_mod_cast Nat.factorial_pos g
  have hmin_le_omega : (S.h0 (S.minBundle A) : ℝ) ≤
      ω_GR g (S.nfDeg S.Q) (S.hFal A - ((g : ℝ) / 2) * Real.log Real.pi) := by
    have h0_nn : (0 : ℝ) ≤ (S.h0 L_0 : ℝ) := Nat.cast_nonneg _
    calc (S.h0 (S.minBundle A) : ℝ) ≤ (S.h0 L_0 : ℝ) := hmin_le
      _ = 1 * (S.h0 L_0 : ℝ) := (one_mul _).symm
      _ ≤ (Nat.factorial g : ℝ) * (S.h0 L_0 : ℝ) := mul_le_mul_of_nonneg_right hfac_ge1 h0_nn
      _ ≤ _ := hL0
  have hM_le_H : max (max (S.hFal A - ((g : ℝ) / 2) * Real.log Real.pi)
      (Real.log (S.nfDeg S.Q : ℝ))) 1 ≤ H := by
    rw [S.nfDeg_Q]
    simp only [Nat.cast_one, Real.log_one]
    apply max_le
    · apply max_le
      · have hpi_nn : 0 ≤ ((g : ℝ) / 2) * Real.log Real.pi := by positivity [le_of_lt log_pi_pos]
        have hFal_le : S.hFal A ≤ H := le_max_left _ _
        linarith
      · linarith
    · exact hH_ge1
  have homega_le : ω_GR g (S.nfDeg S.Q) (S.hFal A - ((g : ℝ) / 2) * Real.log Real.pi) ≤
      (((14 * (g : ℝ)) ^ (64 * g ^ 2)) * H ^ 2) ^ (α_GR g) := by
    unfold ω_GR
    rw [S.nfDeg_Q]
    simp only [Nat.cast_one, mul_one]
    apply pow_le_pow_left₀
    · positivity
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      simpa [S.nfDeg_Q] using hM_le_H
  have h0_pos : (0 : ℝ) < (S.h0 (S.minBundle A) : ℝ) := by exact_mod_cast S.h0_pos (S.minBundle A)
  have hlog_h0 : Real.log (S.h0 (S.minBundle A) : ℝ) ≤ C_pol g * H := by
    have h1 := Real.log_le_log h0_pos (le_trans hmin_le_omega homega_le)
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at h1
    have hlogH : Real.log H ≤ H := by linarith [Real.log_le_sub_one_of_pos hH_pos]
    have hlog14_nn : 0 ≤ Real.log (14 * (g : ℝ)) := Real.log_nonneg (by linarith)
    unfold C_pol α_GR at *
    push_cast at h1 ⊢
    have hinner : 64 * (g : ℝ) ^ 2 * Real.log (14 * (g : ℝ)) + 2 * Real.log H ≤
        (64 * (g : ℝ) ^ 2 * Real.log (14 * (g : ℝ)) + 2) * H := by
      have hA_nn : 0 ≤ 64 * (g : ℝ) ^ 2 * Real.log (14 * (g : ℝ)) := by positivity
      nlinarith
    have hcoef_nn : (0 : ℝ) ≤ (2 ^ 10 : ℝ) * (g : ℝ) ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hinner hcoef_nn
    linarith
  rcases prop_4_2_slope_floor_proved S P hg hSzp A (S.minBundle A) with ⟨hc_pos, hslope⟩
  have hΔ_pos : 0 < S.Δ_tot A (S.minBundle A) := lt_of_lt_of_le (mul_pos hc_pos hH_pos) hslope
  unfold Ξ_bound
  rw [div_le_div_iff₀ hΔ_pos hc_pos]
  have hnum_le : H + Real.log (S.h0 (S.minBundle A) : ℝ) ≤ (1 + C_pol g) * H := by linarith
  have hCpol_nn : 0 ≤ 1 + C_pol g := by
    unfold C_pol
    have hlog14_nn : 0 ≤ Real.log (14 * (g : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  calc (H + Real.log (S.h0 (S.minBundle A) : ℝ)) * c_star S.D_G P S.S_G_logsum g
      ≤ ((1 + C_pol g) * H) * c_star S.D_G P S.S_G_logsum g :=
        mul_le_mul_of_nonneg_right hnum_le (le_of_lt hc_pos)
    _ = (1 + C_pol g) * (c_star S.D_G P S.S_G_logsum g * H) := by ring
    _ ≤ (1 + C_pol g) * S.Δ_tot A (S.minBundle A) :=
        mul_le_mul_of_nonneg_left hslope hCpol_nn

end MerelLS
