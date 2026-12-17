/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Card

/-! # Core Definitions for Higher-Dimensional Merel and Uniform Lang--Silverman

Defines all explicit dimension-only constants, recursive bounds, the linear generalized Szpiro
hypothesis `(S_r)`, the `PublishedArithmeticInputs` interface (Mathlib-absent arithmetic-geometry
objects and named published peer-reviewed external theorems), the separately named paper-specific
scheme/Arakelov bridges (`Section3JetBridge`, `ZarhinBundleBridge`) for parts Mathlib cannot
construct directly, and the explicit UNREFEREED companion input (`CompanionSzpiroOAI26`) for
Corollary 1.3. -/

@[expose] public section
noncomputable section

namespace MerelLS

open Real Finset

/-! ## §2.1 & §2.2 Explicit Dimension-Only Constants -/

/-- Bost's universal lower-bound constant `κ_Bost = (1/2) log(2π) < 0.92`. -/
def κ_Bost : ℝ := (1 / 2 : ℝ) * Real.log (2 * Real.pi)

/-- Gaudron--Rémond exponent `α(g) = 2^{10} g^3`. -/
def α_GR (g : ℕ) : ℕ := 2 ^ 10 * g ^ 3

/-- Gaudron--Rémond minimal polarization / isogeny degree bound `ω(A)` (eq. (2.5)). -/
def ω_GR (g d_k : ℕ) (hF : ℝ) : ℝ :=
  (((14 * (g : ℝ)) ^ (64 * g ^ 2)) * (d_k : ℝ) *
    (max (max hF (Real.log (d_k : ℝ))) 1) ^ 2) ^ (α_GR g)

/-- Non-archimedean boundary height constant `C_3(g) = 96 + 96 g log(π √2)`. -/
def C_3 (g : ℕ) : ℝ := 96 + 96 * (g : ℝ) * Real.log (Real.pi * Real.sqrt 2)

/-- Zarhin dimension `G = 8g`. -/
def dimG (g : ℕ) : ℕ := 8 * g

/-- Semistable level `n_G = 24(4G + 1) = 768g + 24`. -/
def n_G (g : ℕ) : ℕ := 24 * (4 * dimG g + 1)

/-- Number of archimedean cells `N_cell(g) = (2g(g + 2))^g`. -/
def N_cell (g : ℕ) : ℕ := (2 * g * (g + 2)) ^ g

/-- Archimedean Siegel-reduction floor `y_*(g) = (√3 / 2) g`. -/
def y_star (g : ℕ) : ℝ := (Real.sqrt 3 / 2) * (g : ℝ)

/-! ## §3 Explicit Jet, Perturbation, and Evaluation Constants -/

/-- Degree constant `C_deg(g) = (g + 1)^{g+1} 3^g D_G^{g+1} g!`. -/
def C_deg (D_G : ℕ → ℕ) (g : ℕ) : ℝ :=
  ((g + 1 : ℝ) ^ (g + 1)) * (3 : ℝ) ^ g * ((D_G g : ℝ) ^ (g + 1)) * (Nat.factorial g : ℝ)

/-- Gaudron cotangent slope constant `C_cot(g) = 0.6 g + 1 + g^2 log(15.2 g) + 2 g log g`. -/
def C_cot (g : ℕ) : ℝ :=
  (6 / 10 : ℝ) * (g : ℝ) + 1 + (g : ℝ) ^ 2 * Real.log ((152 / 10 : ℝ) * (g : ℝ)) +
    2 * (g : ℝ) * Real.log (g : ℝ)

/-- Bundle of explicit Section 3 evaluation constants derived from `(D_G, b_mult, b_inf, r_0)`. -/
structure EvalConstants (D_G : ℕ → ℕ) where
  b_mult : ℕ → ℝ
  b_inf : ℕ → ℝ
  r_0 : ℕ → ℝ
  hb_mult_pos : ∀ g, 1 ≤ g → 0 < b_mult g
  hb_inf_pos : ∀ g, 1 ≤ g → 0 < b_inf g
  hr_0_pos : ∀ g, 1 ≤ g → 0 < r_0 g

namespace EvalConstants

variable {D_G : ℕ → ℕ} (E : EvalConstants D_G)

def β (g : ℕ) : ℝ := min (E.b_mult g) (E.b_inf g) / (4 * ((g + 1 : ℕ) : ℝ))

def r_star (g : ℕ) : ℝ :=
  min (min (E.r_0 g) (1 / 2)) (Real.sqrt (E.β g * y_star g / (2 * Real.pi)))

def U_g (g : ℕ) : ℝ := 1 + Real.log (Real.sqrt (g : ℝ) / E.r_star g)

def lambda0 (g : ℕ) : ℝ :=
  min (min (1 / 2) (1 / (16 * C_deg D_G g))) (E.β g * y_star g / (2 * E.U_g g))

def α_mult (g : ℕ) : ℝ := E.β g / 2
def α_inf (g : ℕ) : ℝ := E.β g / 2
def α_pg (g : ℕ) : ℝ := E.lambda0 g / 4

def α_min (g : ℕ) : ℝ := min (min (E.α_mult g) (E.α_pg g)) (E.α_inf g)

def N_thresh (g : ℕ) : ℝ := 8 * (g : ℝ) ^ 2 / E.lambda0 g

def c_sm (g : ℕ) : ℝ := E.α_min g / (2 * (g : ℝ) ^ 2)

def C_eval (g : ℕ) : ℝ := 2 * (g : ℝ) ^ 2 * C_cot g / E.α_min g

end EvalConstants

/-! ## §4 & §5 Explicit Recursive Constants from Linear Szpiro `(C1Q, C2)` -/

/-- Parameters for Hypothesis `(S_r)` (eq. (1.1)). -/
structure SzpiroParams where
  C1Q : ℕ → ℝ
  C2 : ℕ → ℝ
  hC1Q_pos : ∀ g, 1 ≤ g → 0 < C1Q g
  hC2_pos : ∀ g, 1 ≤ g → 0 < C2 g

/-- Absorbed constant `C̃_2(g) = C_2(g) + C_1^ℚ(g) ∑_{p ∈ S_G \ {∞}} log p` (eq. (4.1)). -/
def C2_tilde (P : SzpiroParams) (S_G_logsum : ℕ → ℝ) (g : ℕ) : ℝ :=
  P.C2 g + P.C1Q g * S_G_logsum g

/-- Height threshold `H_0(g) = max(2 C̃_2(g), 1)` (Proposition 4.2). -/
def H_0 (P : SzpiroParams) (S_G_logsum : ℕ → ℝ) (g : ℕ) : ℝ :=
  max (2 * C2_tilde P S_G_logsum g) 1

/-- Universal linear slope floor constant `c_*(g)` (eq. (4.5)). -/
def c_star (D_G : ℕ → ℕ) (P : SzpiroParams) (S_G_logsum : ℕ → ℝ) (g : ℕ) : ℝ :=
  min (min (Real.sqrt 3 * (g : ℝ) / (2 * H_0 P S_G_logsum g))
           (1 / (4 * (D_G g : ℝ) * P.C1Q g)))
      (1 / (16 * (D_G g : ℝ) ^ 2 * (P.C1Q g) ^ 2 * C_3 g))

/-- Minimal polarization degree constant `C_pol(g)` (eq. (4.7)). -/
def C_pol (g : ℕ) : ℝ :=
  (2 ^ 10 : ℝ) * (g : ℝ) ^ 3 * (64 * (g : ℝ) ^ 2 * Real.log (14 * (g : ℝ)) + 2)

/-- Minimal polarization slope-ratio bound `Ξ(g) = (1 + C_pol(g)) / c_*(g)` (eq. (4.7)). -/
def Ξ_bound (D_G : ℕ → ℕ) (P : SzpiroParams) (S_G_logsum : ℕ → ℝ) (g : ℕ) : ℝ :=
  (1 + C_pol g) / c_star D_G P S_G_logsum g

/-- Cell evaluation constant `C_g^cell = max(1, N_thresh(g), C_eval(g))` (Proposition 4.4). -/
def C_cell {D_G : ℕ → ℕ} (E : EvalConstants D_G) (g : ℕ) : ℝ :=
  max (max 1 (E.N_thresh g)) (E.C_eval g)

/-- Torsion cell-coset constant `K_*(g) = C_g^cell * max(1, Ξ(g))` (Proposition 4.4). -/
def K_star {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (S_G_logsum : ℕ → ℝ) (g : ℕ) : ℝ :=
  C_cell E g * max 1 (Ξ_bound D_G P S_G_logsum g)

/-- Structural-recursion helper: maximum of `f : Fin n → ℝ` (returns `0` if `n = 0`). -/
def maxFin : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, f => max (maxFin (fun i => f i.castSucc)) (f (Fin.last _))

/-- Structural-recursion helper: maximum of `f r` over `1 ≤ r ≤ n` (returns `1` if `n = 0`). -/
def maxPos (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => f 1
  | n + 1 => max (maxPos f n) (f (n + 1))

/-- Structural-recursion helper: minimum of `f r` over `1 ≤ r ≤ n` (returns `1` if `n = 0`). -/
def minPos (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => f 1
  | n + 1 => min (minPos f n) (f (n + 1))

/-- Structural-recursion vector for `B_0(0), ..., B_0(r)` (avoids `WellFounded.fix`). -/
def B_0_vec {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (S_G_logsum : ℕ → ℝ) : (r : ℕ) → Fin (r + 1) → ℝ
  | 0, _ => 1
  | r + 1, i =>
      if h : i.val ≤ r then B_0_vec E P S_G_logsum r ⟨i.val, Nat.lt_succ_of_le h⟩
      else
        (N_cell (r + 1) : ℝ) *
          maxFin (fun j : Fin (r + 1) =>
            (K_star E P S_G_logsum (r + 1)) ^ (r + 1 - j.val) * B_0_vec E P S_G_logsum r j)

/-- Recursive torsion constant `B_0(r)` over `ℚ` (Theorem 1.1, Step 1). -/
def B_0 {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (S_G_logsum : ℕ → ℝ) (r : ℕ) : ℝ :=
  B_0_vec E P S_G_logsum r (Fin.last r)

/-- Uniform rational torsion bound `B(g', 1) = B_0(8g')^{1/4}` over `ℚ` (eq. (4.11); `1` at `g' = 0`). -/
def B_Q {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (S_G_logsum : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | g' + 1 => (B_0 E P S_G_logsum (8 * (g' + 1))) ^ ((1 : ℝ) / 4)

/-- Higher-dimensional Merel bound `B(g, d) = max_{1 ≤ r ≤ d} B(gr, 1)` (Theorem 1.1, Step 3). -/
def B_merel {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (S_G_logsum : ℕ → ℝ) (g d : ℕ) : ℝ :=
  if g = 0 then 1 else maxPos (fun r => B_Q E P S_G_logsum (g * r)) d

/-- Small-point threshold `ε_0(G) = c_sm(G) c_*(G)` (Proposition 5.2). -/
def ε_0 {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (S_G_logsum : ℕ → ℝ) (G : ℕ) : ℝ :=
  E.c_sm G * c_star D_G P S_G_logsum G

/-- Small-point coset constant `C_cos(G) = max(1, N_thresh(G), C_eval(G)/c_*(G))` (Proposition 5.2). -/
def C_cos {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (S_G_logsum : ℕ → ℝ) (G : ℕ) : ℝ :=
  max (max 1 (E.N_thresh G)) (E.C_eval G / c_star D_G P S_G_logsum G)

/-- Lattice box radius `R_0(g) = ⌈2 N_cell(8g) C_cos(8g)^g⌉` (Proposition 5.4). -/
def R_0 {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (S_G_logsum : ℕ → ℝ) (g : ℕ) : ℕ :=
  Nat.ceil (2 * (N_cell (8 * g) : ℝ) * (C_cos E P S_G_logsum (8 * g)) ^ g)

/-- Uniform Lang--Silverman constant over `ℚ`: `κ(g, 1) = ε_0(8g) / (8 R_0(g)^2)` (Proposition 5.4). -/
def κ_Q {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (S_G_logsum : ℕ → ℝ) (g : ℕ) : ℝ :=
  ε_0 E P S_G_logsum (8 * g) / (8 * (R_0 E P S_G_logsum g : ℝ) ^ 2)

/-- Auxiliary Weil-restriction constant `C_0(g, d)` (Lemma 5.5). -/
def C_0_WR (g d : ℕ) : ℝ :=
  max (1 + κ_Bost * (g : ℝ) * ((d - 1 : ℕ) : ℝ)) (Real.log (Nat.factorial d : ℝ))

/-- Uniform Weil-restriction Faltings height constant `C_WR(g, d)` (Lemma 5.5). -/
def C_WR (g d : ℕ) : ℝ :=
  C_0_WR g d +
    (α_GR g : ℝ) *
      (32 * (g : ℝ) ^ 2 * Real.log (14 * (g : ℝ)) +
        (1 / 2 : ℝ) * Real.log (Nat.factorial d : ℝ) +
        Real.log (C_0_WR g d) + 1)

/-- `B_max(N) = max_{0 ≤ r ≤ N} B(r, 1)` (Theorem 1.2). -/
def B_max {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (S_G_logsum : ℕ → ℝ) (N : ℕ) : ℝ :=
  max 1 (maxPos (fun r => B_Q E P S_G_logsum r) N)

/-- `κ_min(N) = min_{1 ≤ r ≤ N} κ(r, 1)` (Theorem 1.2). -/
def κ_min {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (S_G_logsum : ℕ → ℝ) (N : ℕ) : ℝ :=
  minPos (fun r => κ_Q E P S_G_logsum r) N

/-- Uniform Lang--Silverman constant `κ(g, d)` (Theorem 1.2(1)). -/
def κ_LS {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (S_G_logsum : ℕ → ℝ) (g d : ℕ) : ℝ :=
  if d ≤ 1 then κ_Q E P S_G_logsum g
  else κ_min E P S_G_logsum (g * d) /
    ((d : ℝ) * (B_max E P S_G_logsum (g * d)) ^ 2 * C_WR g d)

/-- Non-torsion height constant `κ_nt(g, d)` (Theorem 1.2(2)). -/
def κ_nt {D_G : ℕ → ℕ} (E : EvalConstants D_G) (P : SzpiroParams)
    (S_G_logsum : ℕ → ℝ) (g d : ℕ) : ℝ :=
  minPos (fun g' => κ_LS E P S_G_logsum g' d / (B_merel E P S_G_logsum (g - g') d) ^ 2) g

/-! ## Lattice Helpers (Pure Mathlib) -/

/-- Additive group homomorphism `ℤ^8 →+ G^8` sending `(a_1, ..., a_8)` to `(a_1 • P, ..., a_8 • P)`. -/
def zsmulVecHom {G : Type} [AddCommGroup G] (P : G) : (Fin 8 → ℤ) →+ (Fin 8 → G) where
  toFun a i := a i • P
  map_zero' := funext fun _ => zero_zsmul P
  map_add' a b := funext fun i => add_zsmul P (a i) (b i)

/-- Corank of an additive subgroup `Λ ⊆ ℤ^n`: `n - dim_ℚ(span_ℚ(Λ))`. -/
def subgroupCorank {n : ℕ} (Λ : AddSubgroup (Fin n → ℤ)) : ℕ :=
  n - Module.finrank ℚ
    (Submodule.span ℚ ((fun v : Fin n → ℤ => (fun i => (v i : ℚ))) '' (Λ : Set (Fin n → ℤ))))

/-! ## Explicit Interface 1: Published External Literature & Mathlib-Absent AG Objects (A2/A4) -/

/-- Packages ONLY Mathlib-absent arithmetic-geometry objects (A4) and named published peer-reviewed
external theorems (A2):
- Bost 1996 / Gaudron--Rémond 2014 Cor. 8.4 (universal Faltings height lower bound),
- Rémond 2022 Cor. 1.2 (exact-sequence superadditivity of `hFal`),
- Faltings 1983 Lem. 5 / Rémond 2022 Prop. 2.1 (isogeny height inequality),
- Gaudron--Rémond 2014 Thms. 1.1 & 1.4 (minimal polarization and minimal isogeny),
- combined de Jong--Shokrieh 2022 Thms. A & B, Cor. 7.2 + Voronoi ball-rearrangement +
  Grothendieck SGA7 IX §11.5 moment input on `W_mult` above `B_mult` (the restricted `96` bound
  of eq. (2.6) is PROVED in Lean),
- Raynaud 1985 (`hFal(Z(A)) = 8 hFal(A)`), SGA7 / Serre--Tate 1968, and basic canonical-height data.

Paper-specific scheme/Arakelov bridges (`Section3JetBridge`, `ZarhinBundleBridge`) and the
UNREFEREED companion input (`CompanionSzpiroOAI26`) are kept strictly separate below. -/
structure PublishedArithmeticInputs where
  /-- Number fields. -/
  NF : Type
  Q : NF
  nfDeg : NF → ℕ
  nfDeg_Q : nfDeg Q = 1
  nfDeg_pos : ∀ K, 1 ≤ nfDeg K
  galClosure : NF → NF
  nfDeg_galClosure : ∀ K, nfDeg (galClosure K) ≤ Nat.factorial (nfDeg K)

  /-- `g`-dimensional abelian varieties over `K`. -/
  AV : NF → ℕ → Type
  /-- Symmetric ample line bundles on `A/K`. -/
  SymAmple : ∀ {K g}, AV K g → Type
  h0 : ∀ {K g} {A : AV K g}, SymAmple A → ℕ
  h0_pos : ∀ {K g} {A : AV K g} (L : SymAmple A), 1 ≤ h0 L
  h0_zero : ∀ {K} {A : AV K 0} (L : SymAmple A), h0 L = 1
  /-- Minimal-degree `ℚ`-rational symmetric ample line bundle `M_A`. -/
  minBundle : ∀ {g} (A : AV Q g), SymAmple A
  minBundle_le : ∀ {g} (A : AV Q g) (L : SymAmple A), h0 (minBundle A) ≤ h0 L

  /-- Stable Faltings height `h_Fal(A)` in Deligne normalization (§2.1). -/
  hFal : ∀ {K g}, AV K g → ℝ

  /-- Mordell--Weil group `A(K)` and its finite torsion set `A(K)_tors`. -/
  Pts : ∀ {K g}, AV K g → Type
  ptsGroup : ∀ {K g} (A : AV K g), AddCommGroup (Pts A)
  torsSet : ∀ {K g} (A : AV K g), Finset (Pts A)
  mem_torsSet : ∀ {K g} {A : AV K g} (P : Pts A),
    letI := ptsGroup A
    P ∈ torsSet A ↔ ∃ n : ℕ, 0 < n ∧ n • P = 0
  torsSet_zero : ∀ {K} (A : AV K 0), (torsSet A).card = 1

  /-- Absolute canonical Néron--Tate height `hhat_L` (explicit basic canonical-height data:
  nonnegativity, quadratic scaling, parallelogram law, and vanishing on torsion). -/
  hhat : ∀ {K g} {A : AV K g}, SymAmple A → Pts A → ℝ
  hhat_nonneg : ∀ {K g} {A : AV K g} (L : SymAmple A) (P : Pts A), 0 ≤ hhat L P
  hhat_zsmul : ∀ {K g} {A : AV K g} (L : SymAmple A) (m : ℤ) (P : Pts A),
    letI := ptsGroup A
    hhat L (m • P) = (m : ℝ) ^ 2 * hhat L P
  hhat_parallelogram : ∀ {K g} {A : AV K g} (L : SymAmple A) (P Q' : Pts A),
    letI := ptsGroup A
    hhat L (P + Q') + hhat L (P - Q') = 2 * hhat L P + 2 * hhat L Q'
  hhat_tors : ∀ {K g} {A : AV K g} (L : SymAmple A) {P : Pts A}, P ∈ torsSet A → hhat L P = 0

  /-- Proper `K`-abelian subvarieties `A' ⊊ A` (with `subDim A' < g`). -/
  ProperSubAV : ∀ {K g}, AV K g → Type
  subDim : ∀ {K g} {A : AV K g}, ProperSubAV A → ℕ
  subDim_lt : ∀ {K g} {A : AV K g} (A' : ProperSubAV A), subDim A' < g
  subObj : ∀ {K g} {A : AV K g} (A' : ProperSubAV A), AV K (subDim A')
  subIncl : ∀ {K g} {A : AV K g} (A' : ProperSubAV A),
    letI := ptsGroup (subObj A'); letI := ptsGroup A
    Pts (subObj A') →+ Pts A
  subIncl_injective : ∀ {K g} {A : AV K g} (A' : ProperSubAV A),
    Function.Injective (subIncl A')
  subRestr : ∀ {K g} {A : AV K g} (A' : ProperSubAV A), SymAmple A → SymAmple (subObj A')
  hhat_subRestr : ∀ {K g} {A : AV K g} (A' : ProperSubAV A) (L : SymAmple A)
    (P : Pts (subObj A')),
    hhat (subRestr A' L) P = hhat L (subIncl A' P)
  zeroSub : ∀ {K g} (A : AV K g), 0 < g → ProperSubAV A
  subDim_zeroSub : ∀ {K g} (A : AV K g) (hg : 0 < g), subDim (zeroSub A hg) = 0
  quotObj : ∀ {K g} {A : AV K g} (A' : ProperSubAV A), AV K (g - subDim A')
  quotProj : ∀ {K g} {A : AV K g} (A' : ProperSubAV A),
    letI := ptsGroup A; letI := ptsGroup (quotObj A')
    Pts A →+ Pts (quotObj A')
  quotProj_ker : ∀ {K g} {A : AV K g} (A' : ProperSubAV A) (x : Pts A),
    letI := ptsGroup (quotObj A')
    quotProj A' x = 0 ↔ ∃ z : Pts (subObj A'), subIncl A' z = x

  /-- Zariski density and identity component of the Zariski closure `A' = (overline{ℤ·P})^∘`. -/
  ZarDense : ∀ {K g} {A : AV K g}, Pts A → Prop
  zarClosureDim : ∀ {K g} {A : AV K g} (P : Pts A), P ∉ torsSet A → ℕ
  zarClosureDim_pos : ∀ {K g} {A : AV K g} (P : Pts A) (h : P ∉ torsSet A),
    1 ≤ zarClosureDim P h
  zarClosureDim_le : ∀ {K g} {A : AV K g} (P : Pts A) (h : P ∉ torsSet A),
    zarClosureDim P h ≤ g
  zarClosureObj : ∀ {K g} {A : AV K g} (P : Pts A) (h : P ∉ torsSet A),
    AV K (zarClosureDim P h)
  zarClosureIncl : ∀ {K g} {A : AV K g} (P : Pts A) (h : P ∉ torsSet A),
    letI := ptsGroup (zarClosureObj P h); letI := ptsGroup A
    Pts (zarClosureObj P h) →+ Pts A
  zarClosureRestr : ∀ {K g} {A : AV K g} (P : Pts A) (h : P ∉ torsSet A),
    SymAmple A → SymAmple (zarClosureObj P h)
  hhat_zarClosureRestr : ∀ {K g} {A : AV K g} (P : Pts A) (h : P ∉ torsSet A)
    (L : SymAmple A) (Q' : Pts (zarClosureObj P h)),
    hhat (zarClosureRestr P h L) Q' = hhat L (zarClosureIncl P h Q')
  zarClosureQuot : ∀ {K g} {A : AV K g} (P : Pts A) (h : P ∉ torsSet A),
    AV K (g - zarClosureDim P h)
  zarClosureOrder : ∀ {K g} {A : AV K g} (P : Pts A), P ∉ torsSet A → ℕ
  zarClosureOrder_pos : ∀ {K g} {A : AV K g} (P : Pts A) (h : P ∉ torsSet A),
    1 ≤ zarClosureOrder P h
  zarClosureOrder_le_tors : ∀ {K g} {A : AV K g} (P : Pts A) (h : P ∉ torsSet A),
    zarClosureOrder P h ≤ (torsSet (zarClosureQuot P h)).card
  zarClosureLift : ∀ {K g} {A : AV K g} (P : Pts A) (h : P ∉ torsSet A),
    Pts (zarClosureObj P h)
  zarClosureLift_eq : ∀ {K g} {A : AV K g} (P : Pts A) (h : P ∉ torsSet A),
    letI := ptsGroup A
    zarClosureIncl P h (zarClosureLift P h) = (zarClosureOrder P h : ℤ) • P
  zarClosureLift_dense : ∀ {K g} {A : AV K g} (P : Pts A) (h : P ∉ torsSet A),
    ZarDense (zarClosureLift P h)
  zarDense_not_tors : ∀ {K g} {A : AV K g} {P : Pts A}, 1 ≤ g → ZarDense P → P ∉ torsSet A

  /-- Degree-1 field identification (`[K : ℚ] = 1 ⇒ K ≅ ℚ`). -/
  degOneTransfer : ∀ {K g} (A : AV K g) (L : SymAmple A) (P : Pts A),
    nfDeg K = 1 →
    ∃ (A_Q : AV Q g) (L_Q : SymAmple A_Q) (P_Q : Pts A_Q),
      hFal A_Q = hFal A ∧ hhat L_Q P_Q = hhat L P ∧ (ZarDense P → ZarDense P_Q)

  /-- Semistable level degree `D_G(g) = #GSp_{2G}(ℤ/n_G ℤ)` and finite prime set `S_G` (§2.2). -/
  D_G : ℕ → ℕ
  D_G_pos : ∀ g, 1 ≤ D_G g
  S_G_logsum : ℕ → ℝ
  S_G_logsum_nonneg : ∀ g, 0 ≤ S_G_logsum g

  /-- Bad primes over `ℚ` partitioned into `S_G`, `B_mult`, and `B_pg` (§2.2). -/
  badPrimes : ∀ {g}, AV Q g → Finset ℕ
  B_mult : ∀ {g}, AV Q g → Finset ℕ
  B_pg : ∀ {g}, AV Q g → Finset ℕ
  bad_prime_ge_two : ∀ {g} (A : AV Q g), ∀ p ∈ badPrimes A, 2 ≤ p
  B_mult_sub : ∀ {g} (A : AV Q g), B_mult A ⊆ badPrimes A
  B_pg_sub : ∀ {g} (A : AV Q g), B_pg A ⊆ badPrimes A
  B_mult_pg_disj : ∀ {g} (A : AV Q g), Disjoint (B_mult A) (B_pg A)
  bad_SG_logsum_le : ∀ {g} (A : AV Q g),
    ∑ p ∈ (badPrimes A \ (B_mult A ∪ B_pg A)), Real.log (p : ℝ) ≤ S_G_logsum g

  /-- Semistable Galois level field `K'` over `ℚ` (Raynaud SGA7 IX Prop. 4.7). -/
  d_K' : ∀ {g}, AV Q g → ℕ
  d_K'_pos : ∀ {g} (A : AV Q g), 1 ≤ d_K' A
  d_K'_le : ∀ {g} (A : AV Q g), d_K' A ≤ D_G g
  e_pg : ∀ {g}, AV Q g → ℕ → ℕ
  e_pg_pos : ∀ {g} (A : AV Q g) (p : ℕ), 1 ≤ e_pg A p
  e_pg_le : ∀ {g} (A : AV Q g) (p : ℕ), p ∈ B_pg A → e_pg A p ≤ d_K' A
  e_mult : ∀ {g}, AV Q g → ℕ → ℕ
  e_mult_pos : ∀ {g} (A : AV Q g) (p : ℕ), 1 ≤ e_mult A p
  e_mult_le : ∀ {g} (A : AV Q g) (p : ℕ), p ∈ B_mult A → e_mult A p ≤ d_K' A

  /-- Places `w | p ∈ B_mult` of `K'` with local norm, component group `#Φ_w`, toric rank `r_w`. -/
  W_mult : ∀ {g}, AV Q g → Finset ℕ
  logN_w : ∀ {g}, AV Q g → ℕ → ℝ
  logN_w_nonneg : ∀ {g} (A : AV Q g) (w : ℕ), 0 ≤ logN_w A w
  phiCard_w : ∀ {g}, AV Q g → ℕ → ℕ
  phiCard_w_pos : ∀ {g} (A : AV Q g) (w : ℕ), 1 ≤ phiCard_w A w
  toricRank_w : ∀ {g}, AV Q g → ℕ → ℕ
  toricRank_w_pos : ∀ {g} (A : AV Q g) (w : ℕ), 1 ≤ toricRank_w A w
  W_mult_norm_sum : ∀ {g} (A : AV Q g),
    (1 / (d_K' A : ℝ)) * ∑ w ∈ W_mult A, logN_w A w =
      ∑ p ∈ B_mult A, Real.log (p : ℝ) / (e_mult A p : ℝ)

  /-- Archimedean Siegel-reduced diagonal `y_1, ..., y_g` with `y_i ≥ √3/2` (§3.1). -/
  siegelDiag : ∀ {g} (A : AV Q g), SymAmple A → Fin g → ℝ
  siegelDiag_ge : ∀ {g} (A : AV Q g) (L : SymAmple A) (i : Fin g),
    Real.sqrt 3 / 2 ≤ siegelDiag A L i

  /-- Archimedean cell partition of `A(ℚ)` into `N_cell(g)` cells (§3.1). -/
  cellIdx : ∀ {g} (A : AV Q g), SymAmple A → Pts A → Fin (N_cell g)

  /-- Zarhin eightfold `Z(A) = A^4 × (A^∨)^4` over `ℚ` and Raynaud's identity (`[Ray85]`). -/
  zarhinObj : ∀ {g}, AV Q g → AV Q (8 * g)
  hFal_zarhin : ∀ {g} (A : AV Q g), hFal (zarhinObj A) = 8 * hFal A
  tors_zarhin_embed : ∀ {g} (A : AV Q g),
    (torsSet A).card ^ 4 ≤ (torsSet (zarhinObj A)).card

  /-- Published Theorem 1 (refereed): Bost's universal lower bound `[Bos96]`, `[GR14a Cor. 8.4]`. -/
  bost_lower : ∀ {K g} (A : AV K g), -(κ_Bost * (g : ℝ)) ≤ hFal A

  /-- Published Theorem 2 (refereed): Gaudron--Rémond minimal polarization `[GR14b Thm. 1.1]`. -/
  gr14b_min_pol : ∀ {K g} (A : AV K g), 1 ≤ g →
    ∃ L_0 : SymAmple A,
      (Nat.factorial g : ℝ) * (h0 L_0 : ℝ) ≤
        ω_GR g (nfDeg K) (hFal A - ((g : ℝ) / 2) * Real.log Real.pi)

  /-- Combined de Jong--Shokrieh `[dJS22 Thms. A & B, Cor. 7.2]` + Voronoi ball-rearrangement
  + Grothendieck monodromy `[SGA7 IX §11.5]` input on the principally polarized semistable
  eightfold `B = Z(A)` (dim `8g`) over `K'`, restricted to `W_mult` above `B_mult`.
  The derived `96` bound (eq. (2.6)) is PROVED in `SlopeFloor.lean` from this combined input. -/
  djs22_ppav_voronoi : ∀ {g} (A : AV Q g),
    ∃ (I_w v_w : ℕ → ℝ),
      (∀ w ∈ W_mult A,
        0 < v_w w ∧ v_w w ≤ (2 : ℝ) ^ (8 * toricRank_w A w) ∧
        (((8 * toricRank_w A w : ℕ) : ℝ) /
          (((8 * toricRank_w A w + 2 : ℕ) : ℝ) *
            (v_w w) ^ ((2 : ℝ) / ((8 * toricRank_w A w : ℕ) : ℝ)))) *
          ((phiCard_w A w : ℝ) ^ ((1 : ℝ) / (toricRank_w A w : ℝ))) ≤ 2 * I_w w) ∧
      -(8 * (g : ℝ)) * Real.log (Real.pi * Real.sqrt 2) +
        (1 / (d_K' A : ℝ)) * ∑ w ∈ W_mult A, (2 * I_w w) * logN_w A w ≤
        hFal (zarhinObj A) - ((8 * g : ℕ) : ℝ) / 2 * Real.log Real.pi

  /-- Northcott finiteness for bounded-height rational points (explicit basic geometry data). -/
  smallPointsSet : ∀ {g} (B : AV Q g), SymAmple B → ℝ → Finset (Pts B)
  mem_smallPointsSet : ∀ {g} (B : AV Q g) (M : SymAmple B) (T : ℝ) (x : Pts B),
    x ∈ smallPointsSet B M T ↔ hhat M x ≤ T

  /-- Weil restriction `Res_{K/ℚ}(A)` and canonical height sum (explicit basic geometry data). -/
  weilRes : ∀ {K g}, AV K g → AV Q (g * nfDeg K)
  weilResPts : ∀ {K g} (A : AV K g),
    letI := ptsGroup A; letI := ptsGroup (weilRes A)
    Pts A ≃+ Pts (weilRes A)
  weilResBundle : ∀ {K g} {A : AV K g}, SymAmple A → SymAmple (weilRes A)
  hhat_weilResBundle : ∀ {K g} {A : AV K g} (L : SymAmple A) (P : Pts A),
    hhat (weilResBundle L) (weilResPts A P) = (nfDeg K : ℝ) * hhat L P

  /-- Combined Weil-restriction projection, exact sequence `0 → K_σ → (A'_1)_{K̃} → Q_σ → 0`,
  and published height inequalities (`[Rem22 Cor. 1.2]`, `[GR14b Thm. 1.4]`, `[Fal83 Lem. 5]`)
  specialized to the connected Zariski closure `A'_1` of `Res_{K/ℚ}(P)`.
  The numerical comparison `C_WR(g, d)` (Lemma 5.5, eq. (5.8)) is PROVED in `WeilResHeight.lean`. -/
  weilRes_surj_decomp : ∀ {K g} (A : AV K g) (P : Pts A),
    ZarDense P →
    ∀ (hnt : weilResPts A P ∉ torsSet (weilRes A)),
    1 ≤ g →
    ∃ (K_σ : AV (galClosure K) (zarClosureDim (weilResPts A P) hnt - g))
      (Q_σ : AV (galClosure K) g) (N_isog : ℕ),
      zarClosureDim (weilResPts A P) hnt ≤ g * nfDeg K ∧
      g ≤ zarClosureDim (weilResPts A P) hnt ∧
      1 ≤ N_isog ∧
      hFal K_σ + hFal Q_σ ≤ hFal (zarClosureObj (weilResPts A P) hnt) ∧
      (N_isog : ℝ) ≤ ω_GR g (nfDeg (galClosure K)) (hFal Q_σ - ((g : ℝ) / 2) * Real.log Real.pi) ∧
      |hFal A - hFal Q_σ| ≤ (1 / 2 : ℝ) * Real.log (N_isog : ℝ)

  /-- Bounded-degree torsion extension (`F = K(P)`, `[F : ℚ] ≤ d d'`) for Corollary 4.5. -/
  torsPointField : ∀ {K g}, AV K g → (d' : ℕ) → 1 ≤ d' → Type
  torsPointOrder : ∀ {K g} {A : AV K g} {d' : ℕ} {hd' : 1 ≤ d'},
    torsPointField A d' hd' → ℕ
  torsPointLift : ∀ {K g} {A : AV K g} {d' : ℕ} {hd' : 1 ≤ d'}
    (pt : torsPointField A d' hd'),
    ∃ (F : NF) (A_F : AV F g), nfDeg F ≤ nfDeg K * d' ∧ torsPointOrder pt ≤ (torsSet A_F).card

/-! ## Explicit Interface 2: Paper-Specific Scheme/Arakelov Bridges (Mathlib-Absent, Explicitly Separated) -/

/-- Paper-specific scheme/Picard-functor bridge for **Lemma 5.1** (Line-bundle Zarhin's trick;
independently proved in the UNREFEREED preprint `[GG26, Lemma B.1]`):
explicitly supplies a `ℚ`-rational symmetric ample principal bundle `M` on `Z(A)` (`h^0(Z(A), M) = 1`),
an `L`-dependent `ℚ`-isogeny `π_L : A^8 → Z(A)` satisfying `hhat_M(π_L(x_1, ..., x_8)) = ∑ hhat_L(x_j)`,
and the generic A4 image-dimension bound for `π_L`. The matrix algebra in `ZarhinAlgebra.lean` is
proved independently and is not formally linked to this structure. -/
structure ZarhinBundleBridge (S : PublishedArithmeticInputs) where
  zarhinBundle : ∀ {g} {A : S.AV S.Q g}, S.SymAmple A → S.SymAmple (S.zarhinObj A)
  h0_zarhinBundle : ∀ {g} {A : S.AV S.Q g} (L : S.SymAmple A), S.h0 (zarhinBundle L) = 1
  zarhinPi : ∀ {g} {A : S.AV S.Q g} (_L : S.SymAmple A),
    letI := S.ptsGroup A; letI := S.ptsGroup (S.zarhinObj A)
    (Fin 8 → S.Pts A) →+ S.Pts (S.zarhinObj A)
  hhat_zarhinPi : ∀ {g} {A : S.AV S.Q g} (L : S.SymAmple A) (x : Fin 8 → S.Pts A),
    S.hhat (zarhinBundle L) (zarhinPi L x) = ∑ i : Fin 8, S.hhat L (x i)
  /-- Generic A4 algebraic-geometry image-dimension bound for the surjective isogeny `π_L`
  (used in Lemma 5.3(2)): if `P ∈ A(ℚ)` is Zariski dense and `k₀ • ℤ^8` maps into the subgroup
  generated by `r` homomorphisms `Φ_k : A → Z(A)/A'` evaluated at `P` modulo `A'`, then the closed
  image `im(Φ : A^r → Z(A)/A')` equals `Z(A)/A'`, forcing `8g - dim A' ≤ g * r`.
  The finite-index lattice spanning step (`k₀` and `w_1, ..., w_r`) is PROVED unconditionally in Lean. -/
  zarhinPi_dense_quot_dim_le : ∀ {g} {A : S.AV S.Q g} (L : S.SymAmple A) (P : S.Pts A),
    1 ≤ g → S.ZarDense P →
    ∀ (A' : S.ProperSubAV (S.zarhinObj A)) (r k₀ : ℕ) (w : Fin r → (Fin 8 → ℤ)),
      1 ≤ k₀ →
      (letI := S.ptsGroup A; letI := S.ptsGroup (S.zarhinObj A); letI := S.ptsGroup (S.quotObj A')
       ∀ u : Fin 8 → ℤ, ∃ (c : Fin r → ℤ) (l : Fin 8 → ℤ),
         l ∈ (((S.quotProj A').comp (zarhinPi L)).comp (zsmulVecHom P)).ker ∧
         (k₀ : ℤ) • u = (∑ k, c k • w k) + l) →
      8 * g - S.subDim A' ≤ g * r

/-- Paper-specific Arakelov/scheme bridge for **Sections 3.2--3.4** (Lemmas 3.2--3.6 + norm descent):
Mathlib lacks abelian schemes, N\'eron models, Berkovich/Chambert-Loir metrics, and arithmetic
Hilbert--Samuel (`[CM24]`). This structure explicitly isolates the unformalized paper-specific
large-jet evaluation hypothesis (numerical portions of eqs. (3.3) and (3.13), alongside Gaudron
`[Gau08 Thm. 7.1(2)]` and `[Gau19 Prop. 4.6]`). Every subsequent step of Proposition 3.1 (slope
comparison, quadratic-form Cauchy--Schwarz, `m → ∞` limit, and eq. (3.4)) is PROVED in
`MasterEval.lean`. The standalone scalar/combinatorial lemmas in `JetCombinatorics.lean` are
proved independently and are not formally linked to this structure. -/
structure Section3JetBridge (S : PublishedArithmeticInputs) where
  evalConst : EvalConstants S.D_G
  jet_eval_asymp : ∀ {g} (A : S.AV S.Q g) (L : S.SymAmple A) (Γ : Finset (S.Pts A))
    (j : Fin (N_cell g)),
    1 ≤ g →
    Γ.Nonempty →
    (∀ y ∈ Γ, S.cellIdx A L y = j) →
    ∀ N_val : ℝ, 0 < N_val →
    (∀ A' : S.ProperSubAV A,
      letI := S.ptsGroup A; letI := S.ptsGroup (S.quotObj A')
      letI := Classical.decEq (S.Pts (S.quotObj A'))
      N_val ≤ ((((Γ.image (S.quotProj A')).card : ℝ) * (S.h0 (S.subRestr A' L) : ℝ)) /
        (S.h0 L : ℝ)) ^ ((1 : ℝ) / ((g - S.subDim A' : ℕ) : ℝ))) →
    evalConst.N_thresh g < N_val →
    ∃ M₀ : ℕ, ∀ m ≥ M₀,
      ∃ (xs : Fin g → S.Pts A) (ℓ : ℕ) (jetNegLogNorm μ_max_E : ℝ),
        letI := S.ptsGroup A
        (∀ i, xs i ∈ Γ ∨ xs i = 0) ∧
        (ℓ : ℝ) ≤ ((g : ℝ) ^ 2 * (m : ℝ)) / N_val + (g : ℝ) / (S.d_K' A : ℝ) ∧
        (m : ℝ) * (evalConst.α_mult g *
            ((1 / (S.d_K' A : ℝ)) *
              ∑ w ∈ S.W_mult A,
                ((S.phiCard_w A w : ℝ) ^ (-(1 : ℝ) / (S.toricRank_w A w : ℝ))) * S.logN_w A w) +
          evalConst.α_pg g * (∑ p ∈ S.B_pg A, Real.log (p : ℝ) / (S.e_pg A p : ℝ)) +
          evalConst.α_inf g * (∑ i : Fin g, S.siegelDiag A L i)) ≤ jetNegLogNorm ∧
        jetNegLogNorm ≤
          (m : ℝ) * S.hhat L (∑ i : Fin g, xs i) +
            (ℓ : ℝ) * (μ_max_E + 2 * (g : ℝ) * Real.log (g : ℝ)) ∧
        μ_max_E ≤ (6 / 10 : ℝ) * (g : ℝ) * (S.hFal A - ((g : ℝ) / 2) * Real.log Real.pi) +
            (S.hFal A - ((g : ℝ) / 2) * Real.log Real.pi) +
            (1 / 2 : ℝ) * ((g : ℝ) / 2 + 1) * Real.log (S.h0 L : ℝ) +
            (g : ℝ) ^ 2 * Real.log ((152 / 10 : ℝ) * (g : ℝ))

/-! ## Explicit Local Slope Sums & Hypothesis `(S_r)` -/

namespace PublishedArithmeticInputs

variable (S : PublishedArithmeticInputs)

/-- Bad-prime log sum on `B_mult(A/ℚ)`. -/
def S_mult {g : ℕ} (A : S.AV S.Q g) : ℝ :=
  ∑ p ∈ S.B_mult A, Real.log (p : ℝ)

/-- Bad-prime log sum on `B_pg(A/ℚ)`. -/
def S_pg {g : ℕ} (A : S.AV S.Q g) : ℝ :=
  ∑ p ∈ S.B_pg A, Real.log (p : ℝ)

/-- Normalized multiplicative local slope total `Δ_mult(A)` (eq. (3.1)). -/
def Δ_mult {g : ℕ} (A : S.AV S.Q g) : ℝ :=
  (1 / (S.d_K' A : ℝ)) *
    ∑ w ∈ S.W_mult A,
      ((S.phiCard_w A w : ℝ) ^ (-(1 : ℝ) / (S.toricRank_w A w : ℝ))) * S.logN_w A w

/-- Normalized potentially good local slope total `Δ_pg(A)` (eq. (3.1)). -/
def Δ_pg {g : ℕ} (A : S.AV S.Q g) : ℝ :=
  ∑ p ∈ S.B_pg A, Real.log (p : ℝ) / (S.e_pg A p : ℝ)

/-- Normalized archimedean local slope total `Δ_∞(A, L) = Tr(Y)` (eq. (3.1)). -/
def Δ_inf {g : ℕ} (A : S.AV S.Q g) (L : S.SymAmple A) : ℝ :=
  ∑ i : Fin g, S.siegelDiag A L i

/-- Total normalized slope `Δ_tot(A, L) = Δ_mult + Δ_pg + Δ_∞` (eq. (3.1)). -/
def Δ_tot {g : ℕ} (A : S.AV S.Q g) (L : S.SymAmple A) : ℝ :=
  S.Δ_mult A + S.Δ_pg A + S.Δ_inf A L

/-- Restricted non-archimedean boundary height contribution over `W_mult` above `B_mult ⊆ Bad`
(restricted contribution bounded by eq. (2.6)). -/
def h_partial_fin_Bmult {g : ℕ} (A : S.AV S.Q g) : ℝ :=
  (1 / (S.d_K' A : ℝ)) *
    ∑ w ∈ S.W_mult A,
      ((S.phiCard_w A w : ℝ) ^ ((1 : ℝ) / (S.toricRank_w A w : ℝ))) * S.logN_w A w

/-- Distinct cosets `#((Γ + A'(ℚ)) / A'(ℚ))` represented by `Γ` modulo `A'`. -/
def cosetCard {K : S.NF} {g : ℕ} {A : S.AV K g} (A' : S.ProperSubAV A) (Γ : Finset (S.Pts A)) : ℕ :=
  letI := S.ptsGroup A
  letI := S.ptsGroup (S.quotObj A')
  letI := Classical.decEq (S.Pts (S.quotObj A'))
  (Γ.image (S.quotProj A')).card

/-- Normalized coset-degree ratio of `Γ` relative to `A' ⊊ A` (eq. (3.2)). -/
def cosetRatio {g : ℕ} (A : S.AV S.Q g) (L : S.SymAmple A)
    (Γ : Finset (S.Pts A)) (A' : S.ProperSubAV A) : ℝ :=
  (((S.cosetCard A' Γ : ℝ) * (S.h0 (S.subRestr A' L) : ℝ)) / (S.h0 L : ℝ)) ^
    ((1 : ℝ) / ((g - S.subDim A' : ℕ) : ℝ))

/-- Hypothesis `(S_r)` (eq. (1.1)): linear generalized Szpiro inequality over `ℚ` up to dimension `r`. -/
def LinearSzpiroHyp (r : ℕ) (P : SzpiroParams) : Prop :=
  ∀ g' : ℕ, 1 ≤ g' → g' ≤ r → ∀ A : S.AV S.Q g',
    S.hFal A ≤ P.C1Q g' * (∑ p ∈ S.badPrimes A, Real.log (p : ℝ)) + P.C2 g'

/-- Explicit UNREFEREED companion preprint input for **Corollary 1.3**:
`[Goe26a, Corollary 1.2(1), eq. (1.4)]` (December 12, 2026 preprint, building on the unrefereed
December 11, 2026 preprint `[OAI26, Theorems B and 14.1]`), supplying `h_Fal(A) ≤ ((g' + 1)/2) *
(S_mult(A) + S_pg(A)) + C_2(g')` for all `g' ≥ 1` and `A/ℚ`. -/
def CompanionSzpiroOAI26 : Prop :=
  ∃ C2 : ℕ → ℝ, (∀ g', 1 ≤ g' → 0 < C2 g') ∧
    ∀ g' : ℕ, 1 ≤ g' → ∀ A : S.AV S.Q g',
      S.hFal A ≤ ((g' + 1 : ℝ) / 2) * (S.S_mult A + S.S_pg A) + C2 g'

end PublishedArithmeticInputs

end MerelLS
