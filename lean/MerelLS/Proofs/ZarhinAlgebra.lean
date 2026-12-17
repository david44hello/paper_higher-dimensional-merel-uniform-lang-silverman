/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Zarhin's Trick Algebra (Lemma 5.1)

Unconditional pure-Mathlib formalization of the algebraic core of Lemma 5.1
(`lem:zarhin`):
1. The `4 × 4` integer skew-quaternion matrix `zarhinMatrix a₁ a₂ a₃ a₄`
   built from Lagrange's four-square theorem (`Nat.sum_four_squares`),
   satisfying `J * Jᵀ = Jᵀ * J = (h - 1) • 1`.
2. The `8 × 8` (`Fin 4 ⊕ Fin 4`) block polarization identities
   `ΦM * Π = fromBlocks 0 (-(φL • I₄)) I₄ Jᵀ` and
   `Πdual * ΦM * Π = fromBlocks (φL • I₄) 0 0 (φL • I₄)`.
3. The degree-cancellation step `h^8 * dM * h^8 = h^16 → dM = 1` for `h ≥ 1`.
-/

namespace MerelLS

open scoped Matrix

@[expose] public section

/-- Explicit `4 × 4` skew-quaternion integer matrix `J(a₁, a₂, a₃, a₄)`. -/
def zarhinMatrix (a₁ a₂ a₃ a₄ : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a₁, -a₂, -a₃, -a₄;
     a₂,  a₁,  a₄, -a₃;
     a₃, -a₄,  a₁,  a₂;
     a₄,  a₃, -a₂,  a₁]

/-- `J * Jᵀ = (a₁² + a₂² + a₃² + a₄²) • I₄` for the `4 × 4` quaternion matrix `J`. -/
theorem zarhinMatrix_mul_transpose (a₁ a₂ a₃ a₄ : ℤ) :
    zarhinMatrix a₁ a₂ a₃ a₄ * (zarhinMatrix a₁ a₂ a₃ a₄)ᵀ =
      (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zarhinMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- `Jᵀ * J = (a₁² + a₂² + a₃² + a₄²) • I₄` for the `4 × 4` quaternion matrix `J`. -/
theorem zarhinMatrix_transpose_mul (a₁ a₂ a₃ a₄ : ℤ) :
    (zarhinMatrix a₁ a₂ a₃ a₄)ᵀ * zarhinMatrix a₁ a₂ a₃ a₄ =
      (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zarhinMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Lagrange 4-square Zarhin matrix: for every `h ≥ 1`, there exist `a₁, a₂, a₃, a₄ ∈ ℤ`
such that `J = zarhinMatrix a₁ a₂ a₃ a₄` satisfies `J * Jᵀ = (h - 1) • 1` and
`Jᵀ * J = (h - 1) • 1`. -/
theorem exists_zarhin_matrix (h : ℕ) (hh : 1 ≤ h) :
    ∃ a₁ a₂ a₃ a₄ : ℤ,
      let J := zarhinMatrix a₁ a₂ a₃ a₄
      J * Jᵀ = ((h : ℤ) - 1) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
      Jᵀ * J = ((h : ℤ) - 1) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  obtain ⟨b₁, b₂, b₃, b₄, hsq⟩ := Nat.sum_four_squares (h - 1)
  refine ⟨(b₁ : ℤ), (b₂ : ℤ), (b₃ : ℤ), (b₄ : ℤ), ?_⟩
  dsimp only
  have hsqZ : (b₁ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 + (b₃ : ℤ) ^ 2 + (b₄ : ℤ) ^ 2 = (h : ℤ) - 1 := by
    have h1 : (b₁ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 + (b₃ : ℤ) ^ 2 + (b₄ : ℤ) ^ 2 = ((h - 1 : ℕ) : ℤ) := by
      exact_mod_cast hsq
    rw [h1, Nat.cast_sub hh, Nat.cast_one]
  exact ⟨by rw [zarhinMatrix_mul_transpose, hsqZ], by rw [zarhinMatrix_transpose_mul, hsqZ]⟩

/-- Casting an integer `4 × 4` matrix into `M₄(R)` commutes with any scalar matrix `c • 1`. -/
theorem map_intCast_comm_scalar {R : Type*} [Ring R]
    (M : Matrix (Fin 4) (Fin 4) ℤ) (c : R) :
    M.map (Int.castRingHom R) * (c • (1 : Matrix (Fin 4) (Fin 4) R)) =
      (c • (1 : Matrix (Fin 4) (Fin 4) R)) * M.map (Int.castRingHom R) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, Int.cast_comm]

/-- Exact `8 × 8` block matrix Zarhin polarization identity over any commutative ring `R`
: given `φL, φLdag : R` with `φLdag * φL = (h : R)` and
`a₁² + a₂² + a₃² + a₄² = h - 1`, the block matrices
`ΦM = [[φL·I₄, -J], [-Jᵀ, φLdag·I₄]]`, `Π = [[J, -I₄], [φL·I₄, 0]]`,
`Πdual = [[Jᵀ, φL·I₄], [-I₄, 0]]` satisfy
`ΦM * Π = [[0, -φL·I₄], [I₄, Jᵀ]]` and `Πdual * ΦM * Π = [[φL·I₄, 0], [0, φL·I₄]]`. -/
theorem zarhin_block_polarization_identity
    {R : Type*} [CommRing R] (h : ℕ) (φL φLdag : R) (hprod : φLdag * φL = (h : R))
    (a₁ a₂ a₃ a₄ : ℤ)
    (hsq : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 = (h : ℤ) - 1) :
    let J : Matrix (Fin 4) (Fin 4) R := (zarhinMatrix a₁ a₂ a₃ a₄).map (Int.castRingHom R)
    let I₄ : Matrix (Fin 4) (Fin 4) R := 1
    let ΦM := Matrix.fromBlocks (φL • I₄) (-J) (-Jᵀ) (φLdag • I₄)
    let PiM := Matrix.fromBlocks J (-I₄) (φL • I₄) 0
    let PiDual := Matrix.fromBlocks Jᵀ (φL • I₄) (-I₄) 0
    ΦM * PiM = Matrix.fromBlocks 0 (-(φL • I₄)) I₄ Jᵀ ∧
    PiDual * ΦM * PiM = Matrix.fromBlocks (φL • I₄) 0 0 (φL • I₄) := by
  dsimp only
  set JZ : Matrix (Fin 4) (Fin 4) ℤ := zarhinMatrix a₁ a₂ a₃ a₄
  set J : Matrix (Fin 4) (Fin 4) R := JZ.map (Int.castRingHom R)
  set I₄ : Matrix (Fin 4) (Fin 4) R := 1
  have hJtZ : JZᵀ * JZ = ((h : ℤ) - 1) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    rw [zarhinMatrix_transpose_mul, hsq]
  have hJt_eq : Jᵀ = JZᵀ.map (Int.castRingHom R) := by
    ext i j
    rfl
  have hJ_comm : J * (φL • I₄) = (φL • I₄) * J := map_intCast_comm_scalar JZ φL
  have hJt_comm : Jᵀ * (φL • I₄) = (φL • I₄) * Jᵀ := by
    rw [hJt_eq]
    exact map_intCast_comm_scalar JZᵀ φL
  have hJtJ_R : Jᵀ * J = ((h : R) - 1) • I₄ := by
    have hmap : (JZᵀ * JZ).map (Int.castRingHom R) = Jᵀ * J := by
      ext i j
      simp [J, Matrix.mul_apply]
    rw [← hmap, hJtZ]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      map_mul, map_sub, map_natCast, map_one, I₄]
    by_cases hij : i = j <;> simp [hij]
  have hφ4 : (φLdag • I₄) * (φL • I₄) = (h : R) • I₄ := by
    ext i j
    simp [I₄, Matrix.mul_apply, Matrix.one_apply, hprod]
  have h10 : -Jᵀ * J + (φLdag • I₄) * (φL • I₄) = I₄ := by
    rw [Matrix.neg_mul, hJtJ_R, hφ4]
    ext i j
    by_cases hij : i = j <;> simp [I₄, hij]
  have h00 : (φL • I₄) * J + -J * (φL • I₄) = 0 := by
    rw [← hJ_comm, Matrix.neg_mul, add_neg_cancel]
  have hFirst :
      Matrix.fromBlocks (φL • I₄) (-J) (-Jᵀ) (φLdag • I₄) *
        Matrix.fromBlocks J (-I₄) (φL • I₄) 0 =
      Matrix.fromBlocks 0 (-(φL • I₄)) I₄ Jᵀ := by
    rw [Matrix.fromBlocks_multiply, h00, h10]
    simp [I₄]
  refine ⟨hFirst, ?_⟩
  rw [Matrix.mul_assoc, hFirst, Matrix.fromBlocks_multiply]
  simp [I₄, hJt_comm]

/-- Degree cancellation in Lemma 5.1: `h^8 * deg(φ_M) * h^8 = h^16` forces `deg(φ_M) = 1`. -/
theorem zarhin_degree_eq_one {h dM : ℕ} (hh : 1 ≤ h)
    (hdeg : h ^ 8 * dM * h ^ 8 = h ^ 16) : dM = 1 := by
  have hpos : 0 < h ^ 16 := pow_pos (by omega) 16
  have hrewrite : h ^ 16 * dM = h ^ 16 * 1 := by
    calc h ^ 16 * dM = h ^ 8 * dM * h ^ 8 := by ring
      _ = h ^ 16 := hdeg
      _ = h ^ 16 * 1 := by ring
  exact Nat.eq_of_mul_eq_mul_left hpos hrewrite

end

end MerelLS
