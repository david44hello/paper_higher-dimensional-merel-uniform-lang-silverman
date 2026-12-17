/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MerelLS.Defs.Core
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice Box Coset Covering Obstruction in `ℤ^8` (Lemma 5.3(2)–(3) & Proposition 5.4)

Unconditional pure-Mathlib formalization of:
1. Coordinate projection injectivity on any `ℚ`-subspace `V ≤ (Fin n → ℚ)`:
   there exists `J : Finset (Fin n)` with `J.card = Module.finrank ℚ V` such that
   `pr_J` is injective on `V`.
2. Pure lattice finite-index coset span (`subgroup_finite_index_coset_span`, Lemma 5.3(2)):
   for any `Λ : AddSubgroup (Fin n → ℤ)` with `r = subgroupCorank Λ`, there exist
   `k₀ ≥ 1` and `w : Fin r → (Fin n → ℤ)` such that every `u : Fin n → ℤ` satisfies
   `(k₀ : ℤ) • u = (∑ k, c k • w k) + l` with `l ∈ Λ`.
3. Coset-box intersection bound (`box_coset_card_le`, Lemma 5.3(3), eq. (5.6)):
   every coset `v + Λ` meets `{0, ..., R}^n` in at most `(R + 1)^(n - subgroupCorank Λ)` points.
4. The exact `ℤ^8` union-bound covering obstruction (`z8_box_union_obstruction`, Proposition 5.4).
-/

namespace MerelLS

open scoped Classical

@[expose] public section

/-- Canonical embedding `ℤ^n → ℚ^n`. -/
def intVecToRat {n : ℕ} (v : Fin n → ℤ) : Fin n → ℚ :=
  fun i => (v i : ℚ)

theorem intVecToRat_injective {n : ℕ} : Function.Injective (@intVecToRat n) := by
  intro u v h
  ext i
  have hi : (u i : ℚ) = (v i : ℚ) := congr_fun h i
  exact_mod_cast hi

/-- The `ℚ`-subspace spanned by an additive subgroup `Λ ≤ ℤ^n`. -/
def ratSpan {n : ℕ} (Λ : AddSubgroup (Fin n → ℤ)) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ (intVecToRat '' (Λ : Set (Fin n → ℤ)))

theorem subgroupCorank_eq {n : ℕ} (Λ : AddSubgroup (Fin n → ℤ)) :
    subgroupCorank Λ = n - Module.finrank ℚ (ratSpan Λ) := rfl

/-- The integer lattice box `{0, 1, ..., R}^n ⊂ ℤ^n`. -/
def latticeBox (n R : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Icc (0 : ℤ) (R : ℤ))

@[simp]
theorem mem_latticeBox {n R : ℕ} {a : Fin n → ℤ} :
    a ∈ latticeBox n R ↔ ∀ i : Fin n, 0 ≤ a i ∧ a i ≤ (R : ℤ) := by
  simp [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Exact cardinality `#({0, ..., R}^n) = (R + 1)^n`. -/
theorem card_latticeBox (n R : ℕ) : (latticeBox n R).card = (R + 1) ^ n := by
  rw [latticeBox, Fintype.card_piFinset]
  have hcard : (Finset.Icc (0 : ℤ) (R : ℤ)).card = R + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hcard]

/-- Coordinate projection lemma over `ℚ`: for every subspace `V ≤ (Fin n → ℚ)`,
there exists a subset `J ⊆ Fin n` of size `J.card ≤ finrank ℚ V` on which
projection `x ↦ (x j)_{j ∈ J}` is injective on `V`. -/
theorem exists_coord_subset_injective_le {n : ℕ} :
    ∀ (k : ℕ) (V : Submodule ℚ (Fin n → ℚ)),
      Module.finrank ℚ V = k →
      ∃ J : Finset (Fin n),
        J.card ≤ k ∧ ∀ x ∈ V, (∀ j ∈ J, x j = 0) → x = 0 := by
  intro k
  induction k with
  | zero =>
    intro V hV
    refine ⟨∅, by simp, ?_⟩
    intro x hx _
    have hbot : V = ⊥ := (Submodule.finrank_eq_zero).mp hV
    rw [hbot] at hx
    exact hx
  | succ k ih =>
    intro V hV
    have hne : V ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hV
      exact Nat.succ_ne_zero k hV.symm
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    obtain ⟨i, hi⟩ := hex
    let f : V →ₗ[ℚ] ℚ := (LinearMap.proj i).comp V.subtype
    have hrange_top : LinearMap.range f = ⊤ := by
      rw [eq_top_iff]
      intro q _
      refine ⟨(q / v i) • ⟨v, hv⟩, ?_⟩
      simp [f, div_mul_cancel₀ q hi]
    have hfr_range : Module.finrank ℚ (LinearMap.range f) = 1 := by
      rw [hrange_top, finrank_top, Module.finrank_self]
    have hfr_quot : Module.finrank ℚ (V ⧸ LinearMap.ker f) = Module.finrank ℚ (LinearMap.range f) :=
      LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange f)
    have hnull : Module.finrank ℚ (V ⧸ LinearMap.ker f) + Module.finrank ℚ (LinearMap.ker f) =
        Module.finrank ℚ V := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
    have hfr_ker : Module.finrank ℚ (LinearMap.ker f) = k := by
      omega
    let V' : Submodule ℚ (Fin n → ℚ) := (LinearMap.ker f).map V.subtype
    have hfr_V' : Module.finrank ℚ V' = k := by
      rw [Submodule.finrank_map_subtype_eq, hfr_ker]
    obtain ⟨J', hJ'_card, hJ'_inj⟩ := ih V' hfr_V'
    refine ⟨insert i J', ?_, ?_⟩
    · exact le_trans (Finset.card_insert_le i J') (Nat.succ_le_succ hJ'_card)
    · intro x hx hzero
      have hxi : x i = 0 := hzero i (Finset.mem_insert_self i J')
      have hx_ker : (⟨x, hx⟩ : V) ∈ LinearMap.ker f := by
        simpa [f] using hxi
      have hx_V' : x ∈ V' := ⟨⟨x, hx⟩, hx_ker, rfl⟩
      exact hJ'_inj x hx_V' (fun j hj => hzero j (Finset.mem_insert_of_mem hj))

/-- Exact-size version of coordinate projection injectivity: `J.card = finrank ℚ V`. -/
theorem exists_coord_subset_injective {n : ℕ} (V : Submodule ℚ (Fin n → ℚ)) :
    ∃ J : Finset (Fin n),
      J.card = Module.finrank ℚ V ∧ ∀ x ∈ V, (∀ j ∈ J, x j = 0) → x = 0 := by
  obtain ⟨J, hJ_le, hJ_inj⟩ := exists_coord_subset_injective_le (Module.finrank ℚ V) V rfl
  refine ⟨J, le_antisymm hJ_le ?_, hJ_inj⟩
  let prJ : V →ₗ[ℚ] (J → ℚ) :=
    { toFun := fun v j => v.1 j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hprJ_inj : Function.Injective prJ := by
    intro u v huv
    apply Subtype.ext
    have hsub : u.1 - v.1 ∈ V := V.sub_mem u.2 v.2
    have hzero : ∀ j ∈ J, (u.1 - v.1) j = 0 := by
      intro j hj
      have := congr_fun huv ⟨j, hj⟩
      exact sub_eq_zero.mpr this
    exact sub_eq_zero.mp (hJ_inj (u.1 - v.1) hsub hzero)
  have hle := LinearMap.finrank_le_finrank_of_injective hprJ_inj
  simpa [Module.finrank_pi] using hle

/-- Helper: every element of `ratSpan Λ` becomes an element of `Λ` after clearing a
positive integer denominator. -/
theorem exists_pos_nat_smul_mem_of_mem_ratSpan {n : ℕ} {Λ : AddSubgroup (Fin n → ℤ)}
    {y : Fin n → ℚ} (hy : y ∈ ratSpan Λ) :
    ∃ (D : ℕ) (l : Fin n → ℤ), 1 ≤ D ∧ l ∈ Λ ∧ (D : ℚ) • y = intVecToRat l := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    exact ⟨1, l, le_rfl, hl, by simp⟩
  | zero =>
    exact ⟨1, 0, le_rfl, Λ.zero_mem, by ext i; simp [intVecToRat]⟩
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨D₁, l₁, hD₁, hl₁, hx₁⟩
    rcases ih₂ with ⟨D₂, l₂, hD₂, hl₂, hx₂⟩
    refine ⟨D₁ * D₂, (D₂ : ℤ) • l₁ + (D₁ : ℤ) • l₂, Nat.mul_pos hD₁ hD₂,
      Λ.add_mem (Λ.zsmul_mem hl₁ _) (Λ.zsmul_mem hl₂ _), ?_⟩
    ext i
    have h1 := congr_fun hx₁ i
    have h2 := congr_fun hx₂ i
    simp only [intVecToRat, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast] at h1 h2 ⊢
    linear_combination (D₂ : ℚ) * h1 + (D₁ : ℚ) * h2
  | smul q x _ ih =>
    rcases ih with ⟨D, l, hD, hl, hx⟩
    refine ⟨q.den * D, q.num • l, Nat.mul_pos q.pos hD, Λ.zsmul_mem hl _, ?_⟩
    ext i
    have h1 := congr_fun hx i
    simp only [intVecToRat, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul] at h1 ⊢
    have hq : (q.den : ℚ) * q = (q.num : ℚ) := Rat.mul_den_eq_num q |>.symm ▸ by ring
    calc (q.den : ℚ) * (D : ℚ) * (q * x i)
        = ((q.den : ℚ) * q) * ((D : ℚ) * x i) := by ring
      _ = (q.num : ℚ) * (l i : ℚ) := by rw [hq, h1]

/-- **Pure lattice basis / finite-index saturation step for Lemma 5.3(2):**
For any subgroup `Λ : AddSubgroup (Fin n → ℤ)` with `r = subgroupCorank Λ`, there exist
`k₀ : ℕ` (`1 ≤ k₀`) and `w : Fin r → (Fin n → ℤ)` such that for every `u : Fin n → ℤ`,
there exist `c : Fin r → ℤ` and `l ∈ Λ` with `(k₀ : ℤ) • u = (∑ k, c k • w k) + l`. -/
theorem subgroup_finite_index_coset_span {n : ℕ} (Λ : AddSubgroup (Fin n → ℤ)) :
    ∃ (k₀ : ℕ) (w : Fin (subgroupCorank Λ) → (Fin n → ℤ)),
      1 ≤ k₀ ∧ ∀ u : Fin n → ℤ, ∃ (c : Fin (subgroupCorank Λ) → ℤ) (l : Fin n → ℤ),
        l ∈ Λ ∧ (k₀ : ℤ) • u = (∑ k, c k • w k) + l := by
  set V := ratSpan Λ
  set d := Module.finrank ℚ V
  set r := subgroupCorank Λ
  obtain ⟨J, hJ_card, hJ_inj⟩ := exists_coord_subset_injective V
  have hd_le : d ≤ n := by
    have := Submodule.finrank_le V
    simpa [Module.finrank_pi] using this
  let Jc : Finset (Fin n) := Finset.univ \ J
  have hJc_card : Jc.card = r := by
    simp only [Jc, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hJ_card]
    rfl
  let e : Fin r ≃ {i : Fin n // i ∈ Jc} := (Fintype.equivFinOfCardEq (by simp [hJc_card])).symm
  let w : Fin r → (Fin n → ℤ) := fun k => Pi.single (e k).1 (1 : ℤ)
  -- Coordinate subspace W of vectors supported on Jc (i.e. vanishing on J).
  let W : Submodule ℚ (Fin n → ℚ) :=
    { carrier := {x | ∀ j ∈ J, x j = 0}
      add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ hx j hj => by simp [hx j hj] }
  have hVW_inf : V ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact hJ_inj x hx.1 hx.2
  have hW_finrank : Module.finrank ℚ W = r := by
    let φ : W ≃ₗ[ℚ] (Fin r → ℚ) :=
      { toFun := fun x k => x.1 (e k).1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y =>
          ⟨fun i => if hi : i ∈ Jc then y (e.symm ⟨i, hi⟩) else 0, by
            intro j hj
            have hjc : j ∉ Jc := by simp [Jc, hj]
            simp [hjc]⟩
        left_inv := fun x => by
          apply Subtype.ext
          ext i
          by_cases hi : i ∈ Jc
          · simp [hi]
          · have hj : i ∈ J := by
              by_contra hnot
              exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩)
            simp [hi, x.2 i hj]
        right_inv := fun y => by
          ext k
          simp [(e k).2] }
    rw [φ.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hVW_sup : V ⊔ W = ⊤ := by
    let addMap : (V × W) →ₗ[ℚ] (Fin n → ℚ) :=
      { toFun := fun p => p.1.1 + p.2.1
        map_add' := fun p q => by simp [add_add_add_comm]
        map_smul' := fun c p => by simp [smul_add] }
    have hadd_inj : Function.Injective addMap := by
      intro p q hpq
      have hdiff : p.1.1 - q.1.1 = -(p.2.1 - q.2.1) := by
        have h1 : p.1.1 + p.2.1 = q.1.1 + q.2.1 := hpq
        have h2 : (p.1.1 - q.1.1) + (p.2.1 - q.2.1) = 0 := by
          calc (p.1.1 - q.1.1) + (p.2.1 - q.2.1)
              = (p.1.1 + p.2.1) - (q.1.1 + q.2.1) := by abel
            _ = 0 := sub_eq_zero.mpr h1
        exact eq_neg_of_add_eq_zero_left h2
      have hmemV : p.1.1 - q.1.1 ∈ V := V.sub_mem p.1.2 q.1.2
      have hmemW : p.1.1 - q.1.1 ∈ W := by
        rw [hdiff]
        exact W.neg_mem (W.sub_mem p.2.2 q.2.2)
      have h0 : p.1.1 - q.1.1 = 0 := by
        have hinf : p.1.1 - q.1.1 ∈ V ⊓ W := ⟨hmemV, hmemW⟩
        rw [hVW_inf] at hinf
        exact hinf
      have hp1 : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp h0)
      have hp2 : p.2 = q.2 := by
        apply Subtype.ext
        have h0' : -(p.2.1 - q.2.1) = 0 := hdiff.symm.trans h0
        exact sub_eq_zero.mp (neg_eq_zero.mp h0')
      exact Prod.ext hp1 hp2
    have hrange_eq : LinearMap.range addMap = V ⊔ W := by
      apply le_antisymm
      · rintro _ ⟨⟨v, w⟩, rfl⟩
        exact Submodule.add_mem_sup v.2 w.2
      · rw [sup_le_iff]
        exact ⟨fun x hx => ⟨⟨⟨x, hx⟩, 0⟩, by simp [addMap]⟩,
               fun y hy => ⟨⟨0, ⟨y, hy⟩⟩, by simp [addMap]⟩⟩
    have hfr_range : Module.finrank ℚ (LinearMap.range addMap) = n := by
      have hfr_prod : Module.finrank ℚ (V × W) = d + r := by
        rw [Module.finrank_prod, hW_finrank]
      have hfr_eq : Module.finrank ℚ (LinearMap.range addMap) = Module.finrank ℚ (V × W) :=
        (LinearEquiv.ofInjective addMap hadd_inj).symm.finrank_eq
      have hr_add : d + r = n := by
        have : r = n - d := rfl
        omega
      omega
    have hfin_sup : Module.finrank ℚ ↥(V ⊔ W) = n := hrange_eq ▸ hfr_range
    have hqn := Submodule.finrank_quotient_add_finrank (V ⊔ W)
    have htop : Module.finrank ℚ (Fin n → ℚ) = n := by simp
    have hq0 : Module.finrank ℚ ((Fin n → ℚ) ⧸ (V ⊔ W)) = 0 := by omega
    have hsubsing : Subsingleton ((Fin n → ℚ) ⧸ (V ⊔ W)) :=
      Module.finrank_zero_iff.mp hq0
    rw [eq_top_iff]
    intro x _
    exact (Submodule.Quotient.mk_eq_zero (V ⊔ W)).mp (Subsingleton.elim _ 0)
  -- Decompose each standard basis vector e_m = y_m + z_m with y_m ∈ V, z_m ∈ W, and clear denominators.
  have hbasis_clear : ∀ m : Fin n,
      ∃ (K : ℕ) (c : Fin r → ℤ) (l : Fin n → ℤ),
        1 ≤ K ∧ l ∈ Λ ∧ (K : ℤ) • Pi.single m (1 : ℤ) = (∑ k : Fin r, c k • w k) + l := by
    intro m
    have hmem : (Pi.single m (1 : ℚ) : Fin n → ℚ) ∈ V ⊔ W := by
      rw [hVW_sup]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨y, hy, z, hz, hyz⟩
    obtain ⟨D, l, hD, hl, hDy⟩ := exists_pos_nat_smul_mem_of_mem_ratSpan hy
    let E : ℕ := ∏ k : Fin r, (z (e k).1).den
    have hE_pos : 1 ≤ E := Finset.prod_pos (fun k _ => (z (e k).1).pos)
    have hdiv : ∀ k : Fin r, (z (e k).1).den ∣ E :=
      fun k => Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    let c : Fin r → ℤ := fun k => (D : ℤ) * ((E / (z (e k).1).den : ℕ) : ℤ) * (z (e k).1).num
    refine ⟨D * E, c, (E : ℤ) • l, Nat.mul_pos hD hE_pos, Λ.zsmul_mem hl _, ?_⟩
    apply intVecToRat_injective
    ext i
    have hsum_i : y i + z i = (Pi.single m (1 : ℚ) : Fin n → ℚ) i := congr_fun hyz i
    have hDy_i : (D : ℚ) * y i = (l i : ℚ) := congr_fun hDy i
    have hz_repr : (D : ℚ) * (E : ℚ) * z i = ∑ k : Fin r, (c k : ℚ) * intVecToRat (w k) i := by
      by_cases hi : i ∈ Jc
      · let k₀ : Fin r := e.symm ⟨i, hi⟩
        have hk₀ : (e k₀).1 = i := by simp [k₀]
        rw [Finset.sum_eq_single k₀]
        · have hwk : intVecToRat (w k₀) i = 1 := by simp [intVecToRat, w, hk₀]
          rw [hwk, mul_one]
          have hden_mul : ((E / (z i).den : ℕ) : ℚ) * ((z i).den : ℚ) = (E : ℚ) := by
            have hnat : (E / (z i).den) * (z i).den = E :=
              Nat.div_mul_cancel (by simpa [hk₀] using hdiv k₀)
            exact_mod_cast hnat
          have hq : ((z i).den : ℚ) * z i = ((z i).num : ℚ) := by
            have := Rat.mul_den_eq_num (z i)
            linarith
          simp only [c, hk₀, Int.cast_mul, Int.cast_natCast]
          calc (D : ℚ) * (E : ℚ) * z i
              = (D : ℚ) * (((E / (z i).den : ℕ) : ℚ) * ((z i).den : ℚ)) * z i := by rw [hden_mul]
            _ = (D : ℚ) * ((E / (z i).den : ℕ) : ℚ) * (((z i).den : ℚ) * z i) := by ring
            _ = (D : ℚ) * ((E / (z i).den : ℕ) : ℚ) * ((z i).num : ℚ) := by rw [hq]
        · intro k _ hkne
          have hne_i : (e k).1 ≠ i := by
            intro heq
            apply hkne
            have : e k = ⟨i, hi⟩ := Subtype.ext heq
            simpa [k₀] using congrArg e.symm this
          simp [intVecToRat, w, Pi.single_eq_of_ne (Ne.symm hne_i)]
        · intro hnot
          exact absurd (Finset.mem_univ k₀) hnot
      · have hj : i ∈ J := by
          by_contra hnot
          exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩)
        have hzi : z i = 0 := hz i hj
        rw [hzi, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro k _
        have hne_i : (e k).1 ≠ i := by
          intro heq
          exact hi (heq ▸ (e k).2)
        simp [intVecToRat, w, Pi.single_eq_of_ne (Ne.symm hne_i)]
    have hsingle : intVecToRat ((D * E : ℤ) • Pi.single m (1 : ℤ)) i =
        (D : ℚ) * (E : ℚ) * (Pi.single m (1 : ℚ) : Fin n → ℚ) i := by
      by_cases him : i = m <;> simp [intVecToRat, him]
    have hrhs_cast : intVecToRat ((∑ k : Fin r, c k • w k) + (E : ℤ) • l) i =
        (∑ k : Fin r, (c k : ℚ) * intVecToRat (w k) i) + (E : ℚ) * (l i : ℚ) := by
      simp [intVecToRat, Finset.sum_apply, zsmul_eq_mul]
    rw [show ((D * E : ℕ) : ℤ) = (D : ℤ) * (E : ℤ) by push_cast; rfl, hsingle, hrhs_cast,
      ← hsum_i, ← hz_repr]
    linear_combination (E : ℚ) * hDy_i
  choose Km cm lm hKm_pos hlm_mem hKm_eq using hbasis_clear
  let k₀ : ℕ := ∏ m : Fin n, Km m
  have hk₀_pos : 1 ≤ k₀ := Nat.succ_le_of_lt (Finset.prod_pos (fun m _ => hKm_pos m))
  refine ⟨k₀, w, hk₀_pos, ?_⟩
  intro u
  have hdiv_m : ∀ m : Fin n, Km m ∣ k₀ := fun m => Finset.dvd_prod_of_mem _ (Finset.mem_univ m)
  let qm : Fin n → ℤ := fun m => ((k₀ / Km m : ℕ) : ℤ)
  refine ⟨fun k => ∑ m : Fin n, u m * qm m * cm m k,
    ∑ m : Fin n, (u m * qm m) • lm m,
    Λ.sum_mem (fun m _ => Λ.zsmul_mem (hlm_mem m) _), ?_⟩
  have hu_decomp : u = ∑ m : Fin n, u m • Pi.single m (1 : ℤ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc (k₀ : ℤ) • u
      = ∑ m : Fin n, (k₀ : ℤ) • (u m • Pi.single m (1 : ℤ)) := by
        conv_lhs => rw [hu_decomp]
        rw [Finset.smul_sum]
    _ = ∑ m : Fin n, (u m * qm m) • ((Km m : ℤ) • Pi.single m (1 : ℤ)) := by
        apply Finset.sum_congr rfl
        intro m _
        have hnat : (k₀ / Km m) * Km m = k₀ := Nat.div_mul_cancel (hdiv_m m)
        have hint : qm m * (Km m : ℤ) = (k₀ : ℤ) := by
          simp only [qm]
          exact_mod_cast hnat
        ext i
        simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination u m * (Pi.single m (1 : ℤ) : Fin n → ℤ) i * (-hint)
    _ = ∑ m : Fin n, (u m * qm m) • ((∑ k : Fin r, cm m k • w k) + lm m) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [hKm_eq m]
    _ = (∑ m : Fin n, ∑ k : Fin r, (u m * qm m * cm m k) • w k) +
          ∑ m : Fin n, (u m * qm m) • lm m := by
        simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
    _ = (∑ k : Fin r, (∑ m : Fin n, u m * qm m * cm m k) • w k) +
          ∑ m : Fin n, (u m * qm m) • lm m := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_smul]

/-- **Lemma 5.3(3) (General `n`-dimensional coset-box slice bound, eq. (5.6)):**
Every coset `v + Λ` meets `{0, ..., R}^n` in at most `(R + 1)^(n - subgroupCorank Λ)` points. -/
theorem box_coset_card_le {n : ℕ} (Λ : AddSubgroup (Fin n → ℤ)) (v : Fin n → ℤ) (R : ℕ) :
    ((Fintype.piFinset (fun _ : Fin n => Finset.Icc (0 : ℤ) (R : ℤ))).filter
      (fun a => a - v ∈ Λ)).card ≤ (R + 1) ^ (n - subgroupCorank Λ) := by
  obtain ⟨J, hJ_card, hJ_inj⟩ := exists_coord_subset_injective (ratSpan Λ)
  let S := (Fintype.piFinset (fun _ : Fin n => Finset.Icc (0 : ℤ) (R : ℤ))).filter
    (fun a => a - v ∈ Λ)
  let prJ : (Fin n → ℤ) → (J → ℤ) := fun u j => u j.1
  let target : Finset (J → ℤ) := Fintype.piFinset (fun _ : J => Finset.Icc (0 : ℤ) (R : ℤ))
  have hmaps : Set.MapsTo prJ (S : Set (Fin n → ℤ)) (target : Set (J → ℤ)) := by
    intro u hu
    have hu_box := (Finset.mem_filter.mp hu).1
    simp only [Finset.mem_coe, target, Fintype.mem_piFinset, Finset.mem_Icc, prJ]
    intro j
    exact Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu_box j.1)
  have hinj : Set.InjOn prJ (S : Set (Fin n → ℤ)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : u₁ - v ∈ Λ := (Finset.mem_filter.mp hu₁).2
    have h2 : u₂ - v ∈ Λ := (Finset.mem_filter.mp hu₂).2
    have hdiff_mem : u₁ - u₂ ∈ Λ := by
      have := Λ.sub_mem h1 h2
      simpa [sub_sub_sub_cancel_right] using this
    have hdiff_span : intVecToRat (u₁ - u₂) ∈ ratSpan Λ :=
      Submodule.subset_span ⟨u₁ - u₂, hdiff_mem, rfl⟩
    have hzero : ∀ j ∈ J, intVecToRat (u₁ - u₂) j = 0 := by
      intro j hj
      have hj_eq : u₁ j = u₂ j := congr_fun heq ⟨j, hj⟩
      simp [intVecToRat, hj_eq]
    have hrat0 : intVecToRat (u₁ - u₂) = 0 := hJ_inj _ hdiff_span hzero
    have hzero0 : intVecToRat (0 : Fin n → ℤ) = 0 := funext fun _ => by simp [intVecToRat]
    exact sub_eq_zero.mp (intVecToRat_injective (hrat0.trans hzero0.symm))
  have hcard_le : S.card ≤ target.card := Finset.card_le_card_of_injOn prJ hmaps hinj
  have htarget_card : target.card = (R + 1) ^ J.card := by
    rw [Fintype.card_piFinset]
    have hIcc : (Finset.Icc (0 : ℤ) (R : ℤ)).card = R + 1 := by
      rw [Int.card_Icc]
      omega
    simp [hIcc]
  have hd_le : Module.finrank ℚ (ratSpan Λ) ≤ n := by
    have := Submodule.finrank_le (ratSpan Λ)
    simpa [Module.finrank_pi] using this
  have hJ_eq : J.card = n - subgroupCorank Λ := by
    rw [hJ_card, subgroupCorank_eq]
    omega
  simpa [htarget_card, hJ_eq] using hcard_le

/-- **Proposition 5.4 combinatorial union-bound obstruction in `ℤ^8`:**
For `N_cell ≥ 1`, `C_cos ≥ 1`, `g ≥ 1`, `R₀ ≥ 2 * N_cell * C_cos^g`,
if `{0, ..., R₀}^8` is covered by `N_cell` families `j`, where family `j` consists of
at most `M_j ≤ C_cos^(g * r_j)` cosets of a subgroup `Λ_j ⊆ ℤ^8` with
`1 ≤ r_j ≤ subgroupCorank Λ_j`, then we derive `False`. -/
theorem z8_box_union_obstruction
    (N_cell g : ℕ) (hN : 1 ≤ N_cell) (_hg : 1 ≤ g)
    (C_cos : ℝ) (hC : 1 ≤ C_cos)
    (R₀ : ℕ) (hR₀ : (2 * (N_cell : ℝ) * C_cos ^ g) ≤ (R₀ : ℝ))
    (Λ : Fin N_cell → AddSubgroup (Fin 8 → ℤ))
    (r : Fin N_cell → ℕ)
    (hr_pos : ∀ j, 1 ≤ r j)
    (hr_le : ∀ j, r j ≤ subgroupCorank (Λ j))
    (centers : Fin N_cell → Finset (Fin 8 → ℤ))
    (hcard : ∀ j, ((centers j).card : ℝ) ≤ C_cos ^ (g * r j))
    (hcover : ∀ a : Fin 8 → ℤ, (∀ i, 0 ≤ a i ∧ a i ≤ (R₀ : ℤ)) →
      ∃ j : Fin N_cell, ∃ v ∈ centers j, a - v ∈ Λ j) :
    False := by
  let B := latticeBox 8 R₀
  have hN_pos : (0 : ℝ) < (N_cell : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hCg_pos : (0 : ℝ) < C_cos ^ g := pow_pos (lt_of_lt_of_le zero_lt_one hC) g
  have hR1_pos : (0 : ℝ) < (R₀ : ℝ) + 1 := by positivity
  have hratio_lt : C_cos ^ g / ((R₀ : ℝ) + 1) < 1 / (2 * (N_cell : ℝ)) := by
    rw [div_lt_div_iff₀ hR1_pos (by positivity)]
    nlinarith
  have hratio_le_one : C_cos ^ g / ((R₀ : ℝ) + 1) ≤ 1 := by
    have h1 : 1 / (2 * (N_cell : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (N_cell : ℝ) := by exact_mod_cast hN
      linarith
    exact le_of_lt (lt_of_lt_of_le hratio_lt h1)
  have hB_sub : B ⊆ Finset.univ.biUnion
      (fun j : Fin N_cell => (centers j).biUnion (fun v => B.filter (fun a => a - v ∈ Λ j))) := by
    intro a ha
    obtain ⟨j, v, hv, hav⟩ := hcover a (mem_latticeBox.mp ha)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨ha, hav⟩⟩⟩
  have hcell_bound : ∀ j : Fin N_cell,
      (((centers j).biUnion (fun v => B.filter (fun a => a - v ∈ Λ j))).card : ℝ) <
        ((R₀ : ℝ) + 1) ^ 8 * (1 / (2 * (N_cell : ℝ))) := by
    intro j
    have hcor8 : subgroupCorank (Λ j) ≤ 8 := Nat.sub_le _ _
    have hr8 : r j ≤ 8 := le_trans (hr_le j) hcor8
    have hcard_nat :
        ((centers j).biUnion (fun v => B.filter (fun a => a - v ∈ Λ j))).card ≤
          (centers j).card * (R₀ + 1) ^ (8 - r j) := by
      calc ((centers j).biUnion (fun v => B.filter (fun a => a - v ∈ Λ j))).card
          ≤ ∑ v ∈ centers j, (B.filter (fun a => a - v ∈ Λ j)).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ centers j, (R₀ + 1) ^ (8 - r j) := by
            apply Finset.sum_le_sum
            intro v _
            calc (B.filter (fun a => a - v ∈ Λ j)).card
                ≤ (R₀ + 1) ^ (8 - subgroupCorank (Λ j)) := box_coset_card_le (Λ j) v R₀
              _ ≤ (R₀ + 1) ^ (8 - r j) :=
                  Nat.pow_le_pow_right (Nat.succ_pos R₀) (Nat.sub_le_sub_left (hr_le j) 8)
        _ = (centers j).card * (R₀ + 1) ^ (8 - r j) := by simp
    have hpow_split : ((R₀ : ℝ) + 1) ^ (8 - r j) =
        ((R₀ : ℝ) + 1) ^ 8 / ((R₀ : ℝ) + 1) ^ (r j) := by
      rw [eq_div_iff (pow_ne_zero _ (ne_of_gt hR1_pos)), ← pow_add, Nat.sub_add_cancel hr8]
    have hcard_real :
        (((centers j).biUnion (fun v => B.filter (fun a => a - v ∈ Λ j))).card : ℝ) ≤
          ((R₀ : ℝ) + 1) ^ 8 * (C_cos ^ g / ((R₀ : ℝ) + 1)) ^ (r j) := by
      calc (((centers j).biUnion (fun v => B.filter (fun a => a - v ∈ Λ j))).card : ℝ)
          ≤ ((centers j).card : ℝ) * ((R₀ : ℝ) + 1) ^ (8 - r j) := by exact_mod_cast hcard_nat
        _ ≤ C_cos ^ (g * r j) * ((R₀ : ℝ) + 1) ^ (8 - r j) := by
            have := hcard j
            gcongr
        _ = (C_cos ^ g) ^ (r j) * (((R₀ : ℝ) + 1) ^ 8 / ((R₀ : ℝ) + 1) ^ (r j)) := by
            rw [pow_mul, hpow_split]
        _ = ((R₀ : ℝ) + 1) ^ 8 * (C_cos ^ g / ((R₀ : ℝ) + 1)) ^ (r j) := by
            rw [div_pow]; ring
    have hpow_le : (C_cos ^ g / ((R₀ : ℝ) + 1)) ^ (r j) ≤ C_cos ^ g / ((R₀ : ℝ) + 1) := by
      calc (C_cos ^ g / ((R₀ : ℝ) + 1)) ^ (r j)
          ≤ (C_cos ^ g / ((R₀ : ℝ) + 1)) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) hratio_le_one (hr_pos j)
        _ = C_cos ^ g / ((R₀ : ℝ) + 1) := pow_one _
    have hpow8_pos : (0 : ℝ) < ((R₀ : ℝ) + 1) ^ 8 := pow_pos hR1_pos 8
    calc (((centers j).biUnion (fun v => B.filter (fun a => a - v ∈ Λ j))).card : ℝ)
        ≤ ((R₀ : ℝ) + 1) ^ 8 * (C_cos ^ g / ((R₀ : ℝ) + 1)) ^ (r j) := hcard_real
      _ ≤ ((R₀ : ℝ) + 1) ^ 8 * (C_cos ^ g / ((R₀ : ℝ) + 1)) := by gcongr
      _ < ((R₀ : ℝ) + 1) ^ 8 * (1 / (2 * (N_cell : ℝ))) := by gcongr
  have hB_le : (B.card : ℝ) ≤
      ∑ j : Fin N_cell, (((centers j).biUnion (fun v => B.filter (fun a => a - v ∈ Λ j))).card : ℝ) := by
    have hnat : B.card ≤
        ∑ j : Fin N_cell, ((centers j).biUnion (fun v => B.filter (fun a => a - v ∈ Λ j))).card :=
      le_trans (Finset.card_le_card hB_sub) Finset.card_biUnion_le
    exact_mod_cast hnat
  have hne_univ : (Finset.univ : Finset (Fin N_cell)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_lt :
      ∑ j : Fin N_cell, (((centers j).biUnion (fun v => B.filter (fun a => a - v ∈ Λ j))).card : ℝ) <
        ∑ _j : Fin N_cell, (((R₀ : ℝ) + 1) ^ 8 * (1 / (2 * (N_cell : ℝ)))) :=
    Finset.sum_lt_sum_of_nonempty hne_univ (fun j _ => hcell_bound j)
  have hsum_eq :
      ∑ _j : Fin N_cell, (((R₀ : ℝ) + 1) ^ 8 * (1 / (2 * (N_cell : ℝ)))) =
        ((R₀ : ℝ) + 1) ^ 8 / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hN_pos]
  have hB_card : (B.card : ℝ) = ((R₀ : ℝ) + 1) ^ 8 := by
    simp [B, card_latticeBox]
  have hpow8_pos : (0 : ℝ) < ((R₀ : ℝ) + 1) ^ 8 := pow_pos hR1_pos 8
  linarith

end

end MerelLS
