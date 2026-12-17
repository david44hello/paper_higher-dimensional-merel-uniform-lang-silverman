/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MerelLS.Defs.Core
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jet Combinatorics, Local Perturbations, Voronoi Constant, and Bost Bound (§2.1 & §§3.2–3.4)

Unconditional pure-Mathlib formalization of the standalone combinatorial,
analytic, and geometric inequalities:
1. `hockey_stick_sum` & `sum_choose_conormal` (Lemma 3.3 eq. (3.6)).
2. `pg_jet_valuation_floor` (Lemma 3.3 eq. (3.7)).
3. `choose_le_mul_pow` & `pg_vol_gain_ineq` (eq. (3.8)).
4. `finite_pert_cosine_bounds` & `finitePertFun_convex_with_quad` (Lemma 3.4).
5. `archimedean_bump_bounds`, `minkowski_geom_sum`, `exists_disjoint_interval_of_sorted_arcs`,
   `integral_sin4Bump`, `archimedean_hessian_lt_half_pi`, `archimedean_safety_margin` (Lemma 3.5).
6. `voronoi_ball_const_ge` (§2.1(5)).
7. `κ_Bost_lt` (§2.1(1)): `κ_Bost = (1/2) log(2π) < 92/100`.
-/

namespace MerelLS

@[expose] public section

/-! ### Part 1: §2.1(1) Bost Constant Bound & §2.1(5) Voronoi Constant (`1/12`) -/

/-- §2.1(1): `κ_Bost = (1/2) * log(2π) < 0.92`. -/
theorem κ_Bost_lt : κ_Bost < 92 / 100 := by
  unfold κ_Bost
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hexp_sum :
      ∑ k ∈ Finset.range 8, ((46 / 25 : ℝ) ^ k) / (Nat.factorial k : ℝ) ≤
        Real.exp (46 / 25 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 46 / 25) 8
  have hsum_gt : (6.2832 : ℝ) <
      ∑ k ∈ Finset.range 8, ((46 / 25 : ℝ) ^ k) / (Nat.factorial k : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2pi_lt : 2 * Real.pi < Real.exp (46 / 25 : ℝ) := by linarith
  have hlog : Real.log (2 * Real.pi) < 46 / 25 := by
    rw [Real.log_lt_iff_lt_exp h2pi_pos]
    exact h2pi_lt
  linarith

/-- For `r ≥ 1` and `0 < v_r ≤ 2^r`, `v_r ^ (2 / r) ≤ 4`. -/
theorem unitBallVol_rpow_le_four {r : ℕ} (hr : 1 ≤ r) {v_r : ℝ}
    (hv_pos : 0 < v_r) (hv_le : v_r ≤ (2 : ℝ) ^ r) :
    v_r ^ ((2 : ℝ) / (r : ℝ)) ≤ 4 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
  have h2r_nonneg : (0 : ℝ) ≤ (2 : ℝ) / (r : ℝ) := by positivity
  calc v_r ^ ((2 : ℝ) / (r : ℝ))
      ≤ ((2 : ℝ) ^ r) ^ ((2 : ℝ) / (r : ℝ)) :=
        Real.rpow_le_rpow (le_of_lt hv_pos) hv_le h2r_nonneg
    _ = ((2 : ℝ) ^ (r : ℝ)) ^ ((2 : ℝ) / (r : ℝ)) := by
        rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((r : ℝ) * ((2 : ℝ) / (r : ℝ))) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = (2 : ℝ) ^ (2 : ℝ) := by
        congr 1
        field_simp [ne_of_gt hr_pos]
    _ = 4 := by norm_num

/-- **§2.1(5) Voronoi constant:** for `r ≥ 1` and `0 < v_r ≤ 2^r`,
`1 / 12 ≤ r / ((r + 2) * v_r ^ (2 / r))`. -/
theorem voronoi_ball_const_ge (r : ℕ) (hr : 1 ≤ r) (v_r : ℝ)
    (hv_pos : 0 < v_r) (hv_le : v_r ≤ (2 : ℝ) ^ r) :
    (1 / 12 : ℝ) ≤ (r : ℝ) / (((r + 2 : ℕ) : ℝ) * v_r ^ ((2 : ℝ) / (r : ℝ))) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hv_rpow_pos : 0 < v_r ^ ((2 : ℝ) / (r : ℝ)) := Real.rpow_pos_of_pos hv_pos _
  have hv_rpow_le : v_r ^ ((2 : ℝ) / (r : ℝ)) ≤ 4 := unitBallVol_rpow_le_four hr hv_pos hv_le
  have hcast : ((r + 2 : ℕ) : ℝ) = (r : ℝ) + 2 := by push_cast; rfl
  rw [hcast]
  have hden_pos : 0 < ((r : ℝ) + 2) * v_r ^ ((2 : ℝ) / (r : ℝ)) := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 12) hden_pos]
  nlinarith

/-! ### Part 2: Lemma 3.3 (`lem:index-jet`) & Determinant Log-Volume Gain (`eq:pg-vol-gain`) -/

/-- Conormal filtration rank identity:
`∑_{j=0}^i C(j + q - 1, q - 1) = C(i + q, q)` for `q ≥ 1`. -/
theorem sum_choose_conormal (i q : ℕ) (hq : 1 ≤ q) :
    ∑ j ∈ Finset.range (i + 1), Nat.choose (j + q - 1) (q - 1) = Nat.choose (i + q) q := by
  induction i with
  | zero =>
    simp [Nat.choose_self]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : i + 1 + q - 1 = i + q := by omega
    have h2 : i + 1 + q = (i + q) + 1 := by omega
    rw [h1, h2]
    have hpascal := Nat.choose_succ_succ (i + q) (q - 1)
    have hq_succ : (q - 1).succ = q := by omega
    rw [hq_succ] at hpascal
    linarith

/-- Hockey-stick length sum in Lemma 3.3 (`lem:index-jet`, eq. (3.6)):
`∑_{i=0}^{n-1} C(i + q, q) = C(n + q, q + 1)`. -/
theorem hockey_stick_sum (n q : ℕ) :
    ∑ i ∈ Finset.range n, Nat.choose (i + q) q = Nat.choose (n + q) (q + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : n + 1 + q = (n + q) + 1 := by omega
    rw [h, Nat.choose_succ_succ]
    ring

/-- Exact valuation floor in Lemma 3.3 (`eq:pg-jet`, eq. (3.7)):
`⌈n/2⌉ - ℓ ≤ max(n - ℓ, 0) - ⌊n/2⌋` for all `n, ℓ : ℕ`. -/
theorem pg_jet_valuation_floor (n ℓ : ℕ) :
    (((n + 1) / 2 : ℕ) : ℤ) - (ℓ : ℤ) ≤
      max ((n : ℤ) - (ℓ : ℤ)) 0 - ((n / 2 : ℕ) : ℤ) := by
  have hsplit : ((n / 2 : ℕ) : ℤ) + (((n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) := by omega
  have hmax : (n : ℤ) - (ℓ : ℤ) ≤ max ((n : ℤ) - (ℓ : ℤ)) 0 := le_max_left _ _
  linarith

/-- Binomial upper bound used in eq. (3.8) (`eq:pg-vol-gain`):
`C(n + q, q + 1) ≤ ((g + 1) * n)^(q + 1)` for `1 ≤ q ≤ g` and `1 ≤ n`. -/
theorem choose_le_mul_pow (g q n : ℕ) (_hq1 : 1 ≤ q) (hqg : q ≤ g) (hn : 1 ≤ n) :
    Nat.choose (n + q) (q + 1) ≤ ((g + 1) * n) ^ (q + 1) := by
  have hle_pow : Nat.choose (n + q) (q + 1) ≤ (n + q) ^ (q + 1) := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact le_trans (Nat.div_le_self _ _) (Nat.descFactorial_le_pow (n + q) (q + 1))
  calc Nat.choose (n + q) (q + 1)
      ≤ (n + q) ^ (q + 1) := hle_pow
    _ ≤ ((g + 1) * n) ^ (q + 1) := by
        apply Nat.pow_le_pow_left
        nlinarith

/-- Helper: `(⌊x⌋₊ / 2 : ℝ) ≥ x / 2 - 1`. -/
theorem floor_div_two_ge (x : ℝ) :
    x / 2 - 1 ≤ ((Nat.floor x / 2 : ℕ) : ℝ) := by
  have h1 : x - 1 < (Nat.floor x : ℝ) := by
    have := Nat.lt_floor_add_one x
    linarith
  have hdiv : ((Nat.floor x : ℕ) : ℝ) ≤ 2 * ((Nat.floor x / 2 : ℕ) : ℝ) + 1 := by
    have hnat : Nat.floor x ≤ 2 * (Nat.floor x / 2) + 1 := by omega
    exact_mod_cast hnat
  linarith

/-- **Determinant log-volume gain inequality (`eq:pg-vol-gain`, eq. (3.8)):**
For `1 ≤ g`, `1 ≤ q ≤ g`, `1 ≤ e ≤ D_G g`, `1 ≤ h`, `0 < λ ≤ min(1/2, 1/(16 C_deg D_G g))`,
`n = ⌊λ m⌋₊`, `m ≥ 8 / λ`:
`⌊n/2⌋ * (m^g * h) - C(n+q, q+1) * 3^q * e^(q+1) * (g! / (g-q)!) * m^(g-q) * h ≥ (λ/4) * m * (m^g * h)`. -/
theorem pg_vol_gain_ineq (D_G : ℕ → ℕ) (g q e m h : ℕ) (lam : ℝ)
    (_hg : 1 ≤ g) (hq1 : 1 ≤ q) (hqg : q ≤ g) (_he1 : 1 ≤ e) (heD : e ≤ D_G g) (_hh : 1 ≤ h)
    (hD : 1 ≤ D_G g)
    (hlam_pos : 0 < lam)
    (hlam_le1 : lam ≤ 1 / 2)
    (hlam_le2 : lam ≤ 1 / (16 * C_deg D_G g))
    (hm : 8 / lam ≤ (m : ℝ)) :
    let n := Nat.floor (lam * (m : ℝ))
    let R_m : ℝ := ((m : ℝ) ^ g) * (h : ℝ)
    (lam / 4) * (m : ℝ) * R_m ≤
      ((n / 2 : ℕ) : ℝ) * R_m -
        (Nat.choose (n + q) (q + 1) : ℝ) *
          ((3 : ℝ) ^ q * (e : ℝ) ^ (q + 1) *
            ((Nat.factorial g : ℝ) / (Nat.factorial (g - q) : ℝ)) *
            ((m : ℝ) ^ (g - q)) * (h : ℝ)) := by
  dsimp only
  set n : ℕ := Nat.floor (lam * (m : ℝ))
  set R_m : ℝ := (m : ℝ) ^ g * (h : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (0 : ℝ) < 8 / lam := by positivity
    linarith
  have hlam_m_ge8 : (8 : ℝ) ≤ lam * (m : ℝ) := by
    have := (div_le_iff₀ hlam_pos).mp hm
    linarith
  have hn_ge1 : 1 ≤ n := by
    have h1 : ((1 : ℕ) : ℝ) ≤ lam * (m : ℝ) := by norm_num; linarith
    exact Nat.le_floor h1
  have hn_le : (n : ℝ) ≤ lam * (m : ℝ) := Nat.floor_le (by positivity)
  have hchoose : (Nat.choose (n + q) (q + 1) : ℝ) ≤ (((g + 1) : ℝ) * (n : ℝ)) ^ (q + 1) := by
    exact_mod_cast choose_le_mul_pow g q n hq1 hqg hn_ge1
  have hfact_le : (Nat.factorial g : ℝ) / (Nat.factorial (g - q) : ℝ) ≤ (Nat.factorial g : ℝ) := by
    have hfac_pos : (1 : ℝ) ≤ (Nat.factorial (g - q) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (g - q)
    exact div_le_self (Nat.cast_nonneg _) hfac_pos
  have hcoeff_le :
      ((g + 1 : ℝ) ^ (q + 1)) * (3 : ℝ) ^ q * (e : ℝ) ^ (q + 1) * (Nat.factorial g : ℝ) ≤
        C_deg D_G g := by
    unfold C_deg
    have hg1 : (1 : ℝ) ≤ (g + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) g]
    have he_le : (e : ℝ) ≤ (D_G g : ℝ) := by exact_mod_cast heD
    have hD1 : (1 : ℝ) ≤ (D_G g : ℝ) := by exact_mod_cast hD
    have hp1 : (g + 1 : ℝ) ^ (q + 1) ≤ (g + 1 : ℝ) ^ (g + 1) :=
      pow_le_pow_right₀ hg1 (Nat.add_le_add_right hqg 1)
    have hp2 : (3 : ℝ) ^ q ≤ (3 : ℝ) ^ g :=
      pow_le_pow_right₀ (by norm_num) hqg
    have hp3 : (e : ℝ) ^ (q + 1) ≤ (D_G g : ℝ) ^ (g + 1) :=
      le_trans (pow_le_pow_left₀ (by positivity) he_le _)
        (pow_le_pow_right₀ hD1 (Nat.add_le_add_right hqg 1))
    gcongr
  have hpow_m : (m : ℝ) ^ (q + 1) * (m : ℝ) ^ (g - q) = (m : ℝ) * (m : ℝ) ^ g := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  have hlam_pow : lam ^ (q + 1) ≤ lam ^ 2 := by
    have hq2 : 2 ≤ q + 1 := by omega
    exact pow_le_pow_of_le_one (le_of_lt hlam_pos) (by linarith) hq2
  have hCdeg_pos : (0 : ℝ) < C_deg D_G g := by
    unfold C_deg
    have hDpos : (0 : ℝ) < (D_G g : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)
    have hfacpos : (0 : ℝ) < (Nat.factorial g : ℝ) := by exact_mod_cast Nat.factorial_pos g
    positivity
  have hClam_le : C_deg D_G g * lam ^ 2 ≤ lam / 16 := by
    have h1 : lam * (16 * C_deg D_G g) ≤ 1 := (le_div_iff₀ (by positivity)).mp hlam_le2
    nlinarith
  have hlen_le :
      (Nat.choose (n + q) (q + 1) : ℝ) *
        ((3 : ℝ) ^ q * (e : ℝ) ^ (q + 1) * ((Nat.factorial g : ℝ) / (Nat.factorial (g - q) : ℝ)) *
          (m : ℝ) ^ (g - q) * (h : ℝ)) ≤
      (lam / 16) * (m : ℝ) * R_m := by
    have hR_nonneg : 0 ≤ R_m := by positivity
    calc (Nat.choose (n + q) (q + 1) : ℝ) *
          ((3 : ℝ) ^ q * (e : ℝ) ^ (q + 1) * ((Nat.factorial g : ℝ) / (Nat.factorial (g - q) : ℝ)) *
            (m : ℝ) ^ (g - q) * (h : ℝ))
        ≤ (((g + 1 : ℝ) * (n : ℝ)) ^ (q + 1)) *
          ((3 : ℝ) ^ q * (e : ℝ) ^ (q + 1) * (Nat.factorial g : ℝ) * (m : ℝ) ^ (g - q) * (h : ℝ)) := by
          gcongr
      _ ≤ (((g + 1 : ℝ) * (lam * (m : ℝ))) ^ (q + 1)) *
          ((3 : ℝ) ^ q * (e : ℝ) ^ (q + 1) * (Nat.factorial g : ℝ) * (m : ℝ) ^ (g - q) * (h : ℝ)) := by
          gcongr
      _ = (((g + 1 : ℝ) ^ (q + 1)) * (3 : ℝ) ^ q * (e : ℝ) ^ (q + 1) * (Nat.factorial g : ℝ)) *
          lam ^ (q + 1) * ((m : ℝ) ^ (q + 1) * (m : ℝ) ^ (g - q)) * (h : ℝ) := by
          rw [mul_pow, mul_pow]
          ring
      _ = (((g + 1 : ℝ) ^ (q + 1)) * (3 : ℝ) ^ q * (e : ℝ) ^ (q + 1) * (Nat.factorial g : ℝ)) *
          lam ^ (q + 1) * ((m : ℝ) * R_m) := by
          rw [hpow_m]
          simp only [R_m]
          ring
      _ ≤ C_deg D_G g * lam ^ 2 * ((m : ℝ) * R_m) := by
          gcongr
      _ ≤ (lam / 16) * ((m : ℝ) * R_m) := by
          gcongr
      _ = (lam / 16) * (m : ℝ) * R_m := by ring
  have hfloor : lam * (m : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) :=
    floor_div_two_ge (lam * (m : ℝ))
  have hR_nonneg : 0 ≤ R_m := by positivity
  have h1 : (5 * lam / 16) * (m : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by linarith
  have h2 : (5 * lam / 16) * (m : ℝ) * R_m ≤ ((n / 2 : ℕ) : ℝ) * R_m :=
    mul_le_mul_of_nonneg_right h1 hR_nonneg
  linarith

/-! ### Part 3: Lemma 3.4 (`lem:finite-pert`) — Cosine Perturbation Properties -/

/-- The 1D cosine perturbation `f(t) = (1 - cos(2πt)) / (4π²ρ)` of Lemma 3.4. -/
noncomputable def finitePertFun (ρ t : ℝ) : ℝ :=
  (1 - Real.cos (2 * Real.pi * t)) / (4 * Real.pi ^ 2 * ρ)

theorem finitePertFun_hasDerivAt (ρ t : ℝ) :
    HasDerivAt (finitePertFun ρ)
      (Real.sin (2 * Real.pi * t) / (2 * Real.pi * ρ)) t := by
  unfold finitePertFun
  have hinner : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hcos := hinner.cos
  have hsub : HasDerivAt (fun s : ℝ => 1 - Real.cos (2 * Real.pi * s))
      (0 - (-Real.sin (2 * Real.pi * t) * (2 * Real.pi))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hcos
  have hdiv := hsub.div_const (4 * Real.pi ^ 2 * ρ)
  convert hdiv using 1
  by_cases hρ : ρ = 0
  · simp [hρ]
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hρ]
    ring

theorem finitePertFun_hasDerivAt2 (ρ t : ℝ) :
    HasDerivAt (fun s => Real.sin (2 * Real.pi * s) / (2 * Real.pi * ρ))
      (Real.cos (2 * Real.pi * t) / ρ) t := by
  have hinner : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hsin := hinner.sin
  have hdiv := hsin.div_const (2 * Real.pi * ρ)
  convert hdiv using 1
  by_cases hρ : ρ = 0
  · simp [hρ]
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hρ]

/-- **Lemma 3.4 core cosine & Cauchy--Schwarz bounds (`finite_pert_cosine_bounds`):**
nonnegativity, vanishing at integers, unit-interval integral `= 1`, and the
directional second-derivative bound `≥ -Q(v, v)` whenever `⟨u, v⟩² ≤ ρ * Q(v, v)`. -/
theorem finite_pert_cosine_bounds :
    (∀ t : ℝ, 0 ≤ 1 - Real.cos (2 * Real.pi * t)) ∧
    (∀ k : ℤ, 1 - Real.cos (2 * Real.pi * (k : ℝ)) = 0) ∧
    (∫ t in (0 : ℝ)..1, (1 - Real.cos (2 * Real.pi * t)) = 1) ∧
    (∀ (ρ uv qvv t : ℝ), 0 < ρ → uv ^ 2 ≤ ρ * qvv →
      -qvv ≤ (Real.cos (2 * Real.pi * t) / ρ) * uv ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    linarith [Real.cos_le_one (2 * Real.pi * t)]
  · intro k
    have hmul : 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := by ring
    rw [hmul, Real.cos_int_mul_two_pi, sub_self]
  · let F : ℝ → ℝ := fun t => t - Real.sin (2 * Real.pi * t) / (2 * Real.pi)
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (1 - Real.cos (2 * Real.pi * t)) t := by
      intro t _
      have hinner : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hsin := hinner.sin.div_const (2 * Real.pi)
      have hsub := (hasDerivAt_id t).sub hsin
      have hfun : F = id - fun x => Real.sin (2 * Real.pi * x) / (2 * Real.pi) := rfl
      rw [hfun]
      convert hsub using 1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    have hint : IntervalIntegrable (fun t => 1 - Real.cos (2 * Real.pi * t))
        MeasureTheory.volume 0 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp [F, Real.sin_two_pi, Real.sin_zero]
  · intro ρ uv qvv t hρ hcs
    have hcos : -1 ≤ Real.cos (2 * Real.pi * t) := Real.neg_one_le_cos _
    have h1 : -(uv ^ 2 / ρ) ≤ (Real.cos (2 * Real.pi * t) / ρ) * uv ^ 2 := by
      have hstep : (-1 / ρ) * uv ^ 2 ≤ (Real.cos (2 * Real.pi * t) / ρ) * uv ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg uv)
        exact div_le_div_of_nonneg_right hcos (le_of_lt hρ)
      linarith [show (-1 / ρ) * uv ^ 2 = -(uv ^ 2 / ρ) by ring]
    have h2 : uv ^ 2 / ρ ≤ qvv := (div_le_iff₀ hρ).mpr (by linarith)
    linarith

/-- Convexity along every line in Lemma 3.4: for `ρ > 0` and `a ≥ 1 / ρ`,
`t ↦ (a / 2) * t^2 + finitePertFun ρ t` is convex on `ℝ`. -/
theorem finitePertFun_convex_with_quad {ρ a : ℝ} (hρ : 0 < ρ) (ha : 1 / ρ ≤ a) :
    ConvexOn ℝ Set.univ (fun t : ℝ => (a / 2) * t ^ 2 + finitePertFun ρ t) := by
  have hderiv1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (a / 2) * s ^ 2 + finitePertFun ρ s)
      (a * t + Real.sin (2 * Real.pi * t) / (2 * Real.pi * ρ)) t := by
    intro t
    have hq : HasDerivAt (fun s : ℝ => (a / 2) * s ^ 2) (a * t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      convert hsq.const_mul (a / 2) using 1
      ring
    exact hq.add (finitePertFun_hasDerivAt ρ t)
  have hderiv2 : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => a * s + Real.sin (2 * Real.pi * s) / (2 * Real.pi * ρ))
      (a + Real.cos (2 * Real.pi * t) / ρ) t := by
    intro t
    have hl : HasDerivAt (fun s : ℝ => a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    exact hl.add (finitePertFun_hasDerivAt2 ρ t)
  have hderiv_eq : deriv (fun s : ℝ => (a / 2) * s ^ 2 + finitePertFun ρ s) =
      fun t : ℝ => a * t + Real.sin (2 * Real.pi * t) / (2 * Real.pi * ρ) :=
    funext fun t => (hderiv1 t).deriv
  apply convexOn_of_deriv2_nonneg convex_univ
  · exact (continuous_iff_continuousAt.mpr fun t => (hderiv1 t).differentiableAt.continuousAt).continuousOn
  · exact fun t _ => (hderiv1 t).differentiableAt.differentiableWithinAt
  · rw [hderiv_eq]
    exact fun t _ => (hderiv2 t).differentiableAt.differentiableWithinAt
  · intro x _
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hderiv_eq, (hderiv2 x).deriv]
    have hcos : -1 ≤ Real.cos (2 * Real.pi * x) := Real.neg_one_le_cos _
    have hlow : -(1 / ρ) ≤ Real.cos (2 * Real.pi * x) / ρ := by
      rw [show -(1 / ρ) = (-1) / ρ by ring]
      exact div_le_div_of_nonneg_right hcos (le_of_lt hρ)
    linarith

/-! ### Part 4: Lemma 3.5 (`lem:inf-pert`) — Minkowski Induction, Arc Avoidance, and `sin^4` Bump -/

/-- Geometric sum identity in the Minkowski-reduction induction of Lemma 3.5:
`1 + (1/2) * ∑_{j=0}^{i-1} (3/2)^j = (3/2)^i`. -/
theorem minkowski_geom_sum (i : ℕ) :
    (1 : ℝ) + (1 / 2 : ℝ) * ∑ j ∈ Finset.range i, (3 / 2 : ℝ) ^ j = (3 / 2 : ℝ) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hpow : (3 / 2 : ℝ) ^ (i + 1) = (3 / 2 : ℝ) ^ i + (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ i := by
      rw [pow_succ]
      ring
    linarith

/-- Total-length arithmetic for the `g + 1` forbidden arcs of length `≤ 1 / (2(g + 2))`
in Lemma 3.5. -/
theorem arc_complement_length_ge_half (g : ℕ) :
    (1 : ℝ) / 2 ≤ 1 - ((g : ℝ) + 1) * (1 / (2 * ((g : ℝ) + 2))) := by
  have hg2 : (0 : ℝ) < 2 * ((g : ℝ) + 2) := by positivity
  rw [le_sub_iff_add_le, mul_one_div]
  have h1 : ((g : ℝ) + 1) / (2 * ((g : ℝ) + 2)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hg2 (by norm_num : (0 : ℝ) < 2)]
    linarith
  linarith

private def runningMax (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => max (runningMax b m) (b m)

private theorem le_runningMax_of_lt {b : ℕ → ℝ} {i m : ℕ} (hi : i < m) :
    b i ≤ runningMax b m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [runningMax]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact le_trans (ih hlt) (le_max_left _ _)
    · exact le_max_right _ _

private theorem runningMax_le_sum {a b : ℕ → ℝ}
    (hab : ∀ i, a i ≤ b i) (m : ℕ) :
    runningMax b m ≤
      (∑ j ∈ Finset.range m, (b j - a j)) +
        (∑ j ∈ Finset.range m, max (a j - runningMax b j) 0) := by
  induction m with
  | zero => simp [runningMax]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [runningMax]
    apply max_le
    · have h1 : 0 ≤ b m - a m := sub_nonneg.mpr (hab m)
      have h2 : 0 ≤ max (a m - runningMax b m) 0 := le_max_right _ _
      linarith
    · have hgap : a m - runningMax b m ≤ max (a m - runningMax b m) 0 := le_max_left _ _
      linarith

/-- **Circle arc avoidance gap lemma (Lemma 3.5):**
Given `k ≥ 1` sorted closed intervals `[a_j, b_j]` (`0 = a_0 ≤ a_1 ≤ ... ≤ a_{k-1}`,
`a_j ≤ b_j ≤ 1`) whose total length satisfies `∑_{j < k} (b_j - a_j) ≤ 1 / 2`,
there exists a subinterval `[c, d] ⊆ [0, 1]` of length `d - c ≥ 1 / (2 k)`
whose open interior `(c, d)` is disjoint from every `[a_j, b_j]`. -/
theorem exists_disjoint_interval_of_sorted_arcs {k : ℕ} (hk : 1 ≤ k)
    (a b : ℕ → ℝ)
    (ha0 : a 0 = 0)
    (ha_mono : ∀ i j, i ≤ j → j < k → a i ≤ a j)
    (hab : ∀ i, a i ≤ b i)
    (hb1 : ∀ i, i < k → b i ≤ 1)
    (hlen : ∑ j ∈ Finset.range k, (b j - a j) ≤ 1 / 2) :
    ∃ c d : ℝ, 0 ≤ c ∧ d ≤ 1 ∧ (1 : ℝ) / (2 * (k : ℝ)) ≤ d - c ∧
      ∀ j, j < k → b j ≤ c ∨ d ≤ a j := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hM_nonneg : ∀ m, 0 ≤ runningMax b m := by
    intro m
    induction m with
    | zero => simp [runningMax]
    | succ m ih => exact le_trans ih (le_max_left _ _)
  let gapStart : Fin k → ℝ := fun j =>
    if j.1 = 0 then runningMax b k else runningMax b j.1
  let gapEnd : Fin k → ℝ := fun j =>
    if j.1 = 0 then 1 else a j.1
  let gapLen : Fin k → ℝ := fun j => max (gapEnd j - gapStart j) 0
  have hsum_gaps : (1 : ℝ) / 2 ≤ ∑ j : Fin k, gapLen j := by
    have hM := runningMax_le_sum hab k
    have h0_zero : max (a 0 - runningMax b 0) 0 = 0 := by simp [ha0, runningMax]
    have hsum_eq : ∑ j : Fin k, gapLen j =
        max (1 - runningMax b k) 0 + ∑ j ∈ Finset.range k, max (a j - runningMax b j) 0 := by
      have hfin := Fin.sum_univ_eq_sum_range (fun i =>
        if i = 0 then max (1 - runningMax b k) 0 else max (a i - runningMax b i) 0) k
      have hlhs : ∑ j : Fin k, gapLen j =
          ∑ j : Fin k, (if j.1 = 0 then max (1 - runningMax b k) 0 else max (a j.1 - runningMax b j.1) 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j.1 = 0 <;> simp [gapLen, gapStart, gapEnd, hj]
      rw [hlhs, hfin]
      cases k with
      | zero => omega
      | succ k' =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp [h0_zero]
        ring
    have h1_le : 1 - runningMax b k ≤ max (1 - runningMax b k) 0 := le_max_left _ _
    linarith
  have hex : ∃ j : Fin k, (1 : ℝ) / (2 * (k : ℝ)) ≤ gapLen j := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt : ∑ j : Fin k, gapLen j < ∑ _j : Fin k, ((1 : ℝ) / (2 * (k : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty hne (fun j _ => hall j)
    have hconst : ∑ _j : Fin k, ((1 : ℝ) / (2 * (k : ℝ))) = 1 / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hk_pos]
    linarith
  obtain ⟨j, hj⟩ := hex
  have hpos_len : (0 : ℝ) < (1 : ℝ) / (2 * (k : ℝ)) := by positivity
  have hgap_eq : gapLen j = gapEnd j - gapStart j := by
    unfold gapLen at hj ⊢
    rcases max_choice (gapEnd j - gapStart j) 0 with h | h
    · exact h
    · linarith
  have hlen_j : (1 : ℝ) / (2 * (k : ℝ)) ≤ gapEnd j - gapStart j := by linarith
  refine ⟨gapStart j, gapEnd j, ?_, ?_, hlen_j, ?_⟩
  · by_cases h0 : j.1 = 0 <;> simp [gapStart, h0, hM_nonneg]
  · by_cases h0 : j.1 = 0
    · simp [gapEnd, h0]
    · simp only [gapEnd, h0, ↓reduceIte]
      exact le_trans (hab j.1) (hb1 j.1 j.2)
  · intro i hi
    by_cases h0 : j.1 = 0
    · left
      simp only [gapStart, h0, ↓reduceIte]
      exact le_runningMax_of_lt hi
    · simp only [gapStart, gapEnd, h0, ↓reduceIte]
      rcases lt_or_ge i j.1 with hlt | hge
      · left
        exact le_runningMax_of_lt hlt
      · right
        exact ha_mono j.1 i hge hi

/-- Smooth bump formula `ψ₀(b) = sin^4(π(b - b_*)/a_0)`. -/
noncomputable def sin4Raw (bStar a0 b : ℝ) : ℝ :=
  (Real.sin (Real.pi * (b - bStar) / a0)) ^ 4

/-- First derivative formula of `sin4Raw`. -/
noncomputable def sin4RawDeriv1 (bStar a0 b : ℝ) : ℝ :=
  4 * (Real.pi / a0) * (Real.sin (Real.pi * (b - bStar) / a0)) ^ 3 *
    Real.cos (Real.pi * (b - bStar) / a0)

/-- Second derivative formula of `sin4Raw`. -/
noncomputable def sin4RawDeriv2 (bStar a0 b : ℝ) : ℝ :=
  (Real.pi / a0) ^ 2 *
    (12 * (Real.sin (Real.pi * (b - bStar) / a0)) ^ 2 * (Real.cos (Real.pi * (b - bStar) / a0)) ^ 2 -
      4 * (Real.sin (Real.pi * (b - bStar) / a0)) ^ 4)

/-- Compactly supported bump `ψ(b) = sin^4(π(b - b_*)/a_0)` on `[b_*, b_* + a_0]`, `0` outside. -/
noncomputable def sin4Bump (bStar a0 b : ℝ) : ℝ :=
  if bStar ≤ b ∧ b ≤ bStar + a0 then sin4Raw bStar a0 b else 0

theorem sin4Raw_hasDerivAt (bStar a0 b : ℝ) :
    HasDerivAt (sin4Raw bStar a0) (sin4RawDeriv1 bStar a0 b) b := by
  unfold sin4Raw sin4RawDeriv1
  have hinner : HasDerivAt (fun s : ℝ => Real.pi * (s - bStar) / a0) (Real.pi / a0) b := by
    have h1 : HasDerivAt (fun s : ℝ => s - bStar) 1 b := (hasDerivAt_id b).sub_const bStar
    have h2 : HasDerivAt (fun s : ℝ => Real.pi * (s - bStar)) Real.pi b := by
      simpa using h1.const_mul Real.pi
    exact h2.div_const a0
  have hsin := hinner.sin
  have hpow := hsin.pow 4
  convert hpow using 1
  ring

theorem sin4RawDeriv1_hasDerivAt (bStar a0 b : ℝ) :
    HasDerivAt (sin4RawDeriv1 bStar a0) (sin4RawDeriv2 bStar a0 b) b := by
  unfold sin4RawDeriv1 sin4RawDeriv2
  have hinner : HasDerivAt (fun s : ℝ => Real.pi * (s - bStar) / a0) (Real.pi / a0) b := by
    have h1 : HasDerivAt (fun s : ℝ => s - bStar) 1 b := (hasDerivAt_id b).sub_const bStar
    have h2 : HasDerivAt (fun s : ℝ => Real.pi * (s - bStar)) Real.pi b := by
      simpa using h1.const_mul Real.pi
    exact h2.div_const a0
  have hsin := hinner.sin
  have hcos := hinner.cos
  have hsin3 := hsin.pow 3
  have hprod := hsin3.mul hcos
  have hmul := hprod.const_mul (4 * (Real.pi / a0))
  have hfun : (fun s => 4 * (Real.pi / a0) * Real.sin (Real.pi * (s - bStar) / a0) ^ 3 *
      Real.cos (Real.pi * (s - bStar) / a0)) =
      (fun y => 4 * (Real.pi / a0) *
        ((fun x => Real.sin (Real.pi * (x - bStar) / a0)) ^ 3 *
          fun x => Real.cos (Real.pi * (x - bStar) / a0)) y) := by
    funext y
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  rw [hfun]
  convert hmul using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  ring

theorem abs_sin4RawDeriv2_le {a0 : ℝ} (bStar b : ℝ) :
    |sin4RawDeriv2 bStar a0 b| ≤ 4 * Real.pi ^ 2 / a0 ^ 2 := by
  unfold sin4RawDeriv2
  set θ := Real.pi * (b - bStar) / a0
  have hpyth : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
  have ht0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have ht1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  set t := Real.sin θ ^ 2
  have hpoly : 12 * Real.sin θ ^ 2 * Real.cos θ ^ 2 - 4 * Real.sin θ ^ 4 =
      12 * t - 16 * t ^ 2 := by
    rw [hpyth]
    simp only [t]
    ring
  rw [hpoly, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have habs : |12 * t - 16 * t ^ 2| ≤ 4 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (t - 1)]
    · nlinarith [sq_nonneg (4 * t - 3 / 2)]
  calc (Real.pi / a0) ^ 2 * |12 * t - 16 * t ^ 2|
      ≤ (Real.pi / a0) ^ 2 * 4 := by gcongr
    _ = 4 * Real.pi ^ 2 / a0 ^ 2 := by rw [div_pow]; ring

theorem integral_sin4Bump {bStar a0 : ℝ} (ha0 : 0 < a0) :
    ∫ b in bStar..(bStar + a0), sin4Bump bStar a0 b = 3 * a0 / 8 := by
  have heq : Set.EqOn (sin4Bump bStar a0) (sin4Raw bStar a0) (Set.uIcc bStar (bStar + a0)) := by
    intro b hb
    rw [Set.uIcc_of_le (by linarith)] at hb
    simp [sin4Bump, hb.1, hb.2]
  rw [intervalIntegral.integral_congr heq]
  let G : ℝ → ℝ := fun b =>
    (3 / 8) * (b - bStar) -
      (a0 / (4 * Real.pi)) * Real.sin (2 * Real.pi * (b - bStar) / a0) +
      (a0 / (32 * Real.pi)) * Real.sin (4 * Real.pi * (b - bStar) / a0)
  have hG : ∀ b ∈ Set.uIcc bStar (bStar + a0), HasDerivAt G (sin4Raw bStar a0 b) b := by
    intro b _
    have h1 : HasDerivAt (fun s : ℝ => (3 / 8) * (s - bStar)) (3 / 8) b := by
      simpa using ((hasDerivAt_id b).sub_const bStar).const_mul (3 / 8 : ℝ)
    have hin2 : HasDerivAt (fun s : ℝ => 2 * Real.pi * (s - bStar) / a0) (2 * Real.pi / a0) b := by
      have h := ((hasDerivAt_id b).sub_const bStar).const_mul (2 * Real.pi)
      simpa using h.div_const a0
    have h2 := hin2.sin.const_mul (a0 / (4 * Real.pi))
    have hin4 : HasDerivAt (fun s : ℝ => 4 * Real.pi * (s - bStar) / a0) (4 * Real.pi / a0) b := by
      have h := ((hasDerivAt_id b).sub_const bStar).const_mul (4 * Real.pi)
      simpa using h.div_const a0
    have h3 := hin4.sin.const_mul (a0 / (32 * Real.pi))
    have hsum := (h1.sub h2).add h3
    convert hsum using 1
    unfold sin4Raw
    set θ := Real.pi * (b - bStar) / a0
    have h2θ : 2 * Real.pi * (b - bStar) / a0 = 2 * θ := by simp [θ]; ring
    have h4θ : 4 * Real.pi * (b - bStar) / a0 = 2 * (2 * θ) := by simp [θ]; ring
    rw [h2θ, h4θ, Real.cos_two_mul (2 * θ), Real.cos_two_mul θ, Real.cos_sq']
    have ha0' : a0 ≠ 0 := ne_of_gt ha0
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [ha0', hpi]
    ring
  have hint : IntervalIntegrable (sin4Raw bStar a0) MeasureTheory.volume bStar (bStar + a0) := by
    apply Continuous.intervalIntegrable
    unfold sin4Raw
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  have ha0' : a0 ≠ 0 := ne_of_gt ha0
  have hs2 : 2 * Real.pi * (bStar + a0 - bStar) / a0 = 2 * Real.pi := by
    field_simp [ha0']
    ring
  have hs4 : 4 * Real.pi * (bStar + a0 - bStar) / a0 = 2 * (2 * Real.pi) := by
    field_simp [ha0']
    ring
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [Real.sin_two_mul, Real.sin_two_pi]
    ring
  simp only [G, sub_self, mul_zero, zero_div, Real.sin_zero, sub_zero, add_zero,
    hs2, hs4, Real.sin_two_pi, hsin4]
  ring

/-- Complex Hessian operator norm check in Lemma 3.5:
`(a0² y_gg / (4 π D'_g)) * (1 / 4) * (4 π² / a0²) * (D'_g / y_gg) = π / 4 < π / 2`. -/
theorem archimedean_hessian_lt_half_pi {a0 y_gg D'_g : ℝ}
    (ha0 : 0 < a0) (hy : 0 < y_gg) (hD : 0 < D'_g) :
    (a0 ^ 2 * y_gg / (4 * Real.pi * D'_g)) * (1 / 4) * (4 * Real.pi ^ 2 / a0 ^ 2) * (D'_g / y_gg) =
      Real.pi / 4 ∧ Real.pi / 4 < Real.pi / 2 := by
  have ha0' : a0 ≠ 0 := ne_of_gt ha0
  have hy' : y_gg ≠ 0 := ne_of_gt hy
  have hD' : D'_g ≠ 0 := ne_of_gt hD
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · field_simp [ha0', hy', hD', hpi]
  · linarith [Real.pi_pos]

/-- **Lemma 3.5 core archimedean bump bundle (`archimedean_bump_bounds`):**
Minkowski geometric induction sum, `ψ(t) = sin(π t)^4` range `[0, 1]`, integral `3/8`,
second-derivative bound `|ψ''(t)| ≤ 4π²`, and complex Hessian cancellation `π/4 < π/2`. -/
theorem archimedean_bump_bounds :
    (∀ i : ℕ, (1 : ℝ) + (1 / 2 : ℝ) * ∑ j ∈ Finset.range i, (3 / 2 : ℝ) ^ j = (3 / 2 : ℝ) ^ i) ∧
    (∀ t : ℝ, 0 ≤ (Real.sin (Real.pi * t)) ^ 4 ∧ (Real.sin (Real.pi * t)) ^ 4 ≤ 1) ∧
    (∫ t in (0 : ℝ)..1, (Real.sin (Real.pi * t)) ^ 4 = 3 / 8) ∧
    (∀ t : ℝ, |deriv (deriv (fun s : ℝ => (Real.sin (Real.pi * s)) ^ 4)) t| ≤ 4 * Real.pi ^ 2) ∧
    (∀ a0 y_gg D'_g : ℝ, 0 < a0 → 0 < y_gg → 0 < D'_g →
      (a0 ^ 2 * y_gg / (4 * Real.pi * D'_g)) * (1 / 4) *
        (4 * Real.pi ^ 2 / a0 ^ 2) * (D'_g / y_gg) = Real.pi / 4 ∧
      Real.pi / 4 < Real.pi / 2) := by
  refine ⟨minkowski_geom_sum, ?_, ?_, ?_, ?_⟩
  · intro t
    constructor
    · positivity
    · have h1 : (Real.sin (Real.pi * t)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have h0 : 0 ≤ (Real.sin (Real.pi * t)) ^ 2 := sq_nonneg _
      nlinarith
  · have h := integral_sin4Bump (bStar := 0) (a0 := 1) (by norm_num : (0 : ℝ) < 1)
    have heq : Set.EqOn (fun t : ℝ => (Real.sin (Real.pi * t)) ^ 4)
        (sin4Bump 0 1) (Set.uIcc 0 1) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      simp [sin4Bump, sin4Raw, ht.1, ht.2]
    rw [intervalIntegral.integral_congr heq]
    simpa using h
  · intro t
    have hfun : (fun s : ℝ => (Real.sin (Real.pi * s)) ^ 4) = sin4Raw 0 1 := by
      funext s
      simp [sin4Raw]
    have hd1 : deriv (sin4Raw 0 1) = sin4RawDeriv1 0 1 :=
      funext fun s => (sin4Raw_hasDerivAt 0 1 s).deriv
    rw [hfun, hd1, (sin4RawDeriv1_hasDerivAt 0 1 t).deriv]
    simpa using abs_sin4RawDeriv2_le (a0 := 1) 0 t
  · intro a0 y_gg D'_g ha0 hy hD
    exact archimedean_hessian_lt_half_pi ha0 hy hD

/-- Safety-margin displacement check in Lemma 3.5:
for `r_0 = (a0 / 4) * √((√3 / 2) / D'_g)` and `y_gg ≥ √3 / 2`,
`r_0 * √(D'_g / y_gg) ≤ a0 / 4`. -/
theorem archimedean_safety_margin {a0 y_gg D'_g : ℝ}
    (ha0 : 0 ≤ a0) (hD : 0 < D'_g) (hy : Real.sqrt 3 / 2 ≤ y_gg) :
    ((a0 / 4) * Real.sqrt ((Real.sqrt 3 / 2) / D'_g)) * Real.sqrt (D'_g / y_gg) ≤ a0 / 4 := by
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hy_pos : 0 < y_gg := lt_of_lt_of_le hsqrt3_pos hy
  have hprod : Real.sqrt ((Real.sqrt 3 / 2) / D'_g) * Real.sqrt (D'_g / y_gg) ≤ 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : (Real.sqrt 3 / 2) / D'_g * (D'_g / y_gg) = (Real.sqrt 3 / 2) / y_gg := by
      field_simp [ne_of_gt hD, ne_of_gt hy_pos]
    rw [hmul]
    have hle1 : (Real.sqrt 3 / 2) / y_gg ≤ 1 := (div_le_one hy_pos).mpr hy
    calc Real.sqrt ((Real.sqrt 3 / 2) / y_gg) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle1
      _ = 1 := Real.sqrt_one
  calc ((a0 / 4) * Real.sqrt ((Real.sqrt 3 / 2) / D'_g)) * Real.sqrt (D'_g / y_gg)
      = (a0 / 4) * (Real.sqrt ((Real.sqrt 3 / 2) / D'_g) * Real.sqrt (D'_g / y_gg)) := by ring
    _ ≤ (a0 / 4) * 1 := mul_le_mul_of_nonneg_left hprod (by linarith)
    _ = a0 / 4 := mul_one _

end

end MerelLS
