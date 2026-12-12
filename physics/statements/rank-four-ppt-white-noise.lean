import Mathlib

/-!
Formal statement of the physics problem rank-four-ppt-white-noise: For every PPT density matrix ρ on (C^2)^{⊗ 3} of rank exactly four, is (1-lam0)ρ + lam0 I8/8 fully separable at lam0 = 1 - 1/√2?
https://lefttosolve.com/physics/p/rank-four-ppt-white-noise
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* `H = Fin 3 → Fin 2`; matrices are `Matrix H H ℂ`.
* Partial transpose on qubit `r`: `ρ^{Γ_r}_{i,j} = ρ_{i[r ← j_r], j[r ← i_r]}` (`pt r ρ`).
* `IsDensity ρ := ρ.PosSemidef ∧ ρ.trace = 1`.
* PPT across all three cuts: `ρ`, `pt 0 ρ`, `pt 1 ρ`, `pt 2 ρ` are Hermitian positive semidefinite and `Tr ρ = 1` (`IsPPT`).
* Fully separable: `ρ = ∑ i, (p i) • outer (a i ⊗ b i ⊗ c i) (a i ⊗ b i ⊗ c i)` with `p i ≥ 0`,
  `∑ p i = 1`, and unit vectors `a b c : Fin N → Fin 2 → ℂ` (`∑ x, normSq (a i x) = 1` etc.),
  where `⊗` is `fun i j k => a i * b j * c k` (`tensor3`) and `outer v = fun i j => v i * conj (v j)`.
* The statement: for every PPT density matrix of rank exactly four,
  `(1 - lam0) • ρ + lam0 • (1/8 : ℂ) • 1` is fully separable at `lam0 = 1 - 1/√2`.
-/

namespace OMA.Physics.rank_four_ppt_white_noise

open scoped BigOperators ComplexOrder
open Matrix

/-- The three-qubit Hilbert space basis. -/
abbrev H := Fin 3 → Fin 2

/-- A density matrix. -/
def IsDensity (ρ : Matrix H H ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose on qubit `r`. -/
def pt (r : Fin 3) (ρ : Matrix H H ℂ) : Matrix H H ℂ :=
  fun i j => ρ (Function.update i r (j r)) (Function.update j r (i r))

/-- PPT across all three cuts. -/
def IsPPT (ρ : Matrix H H ℂ) : Prop :=
  IsDensity ρ ∧ (pt 0 ρ).PosSemidef ∧ (pt 1 ρ).PosSemidef ∧ (pt 2 ρ).PosSemidef

/-- The tensor `a ⊗ b ⊗ c` in the computational basis. -/
def tensor3 (a b c : Fin 2 → ℂ) : H → ℂ := fun i => a (i 0) * b (i 1) * c (i 2)

/-- The rank-one projector `|v⟩⟨v|`. -/
def outer (v : H → ℂ) : Matrix H H ℂ := fun i j => v i * starRingEnd ℂ (v j)

/-- A unit vector. -/
def IsUnit (v : Fin 2 → ℂ) : Prop := (∑ x, Complex.normSq (v x)) = 1

/-- Fully separable: a convex combination of three-qubit product projectors. -/
def FullySeparable (ρ : Matrix H H ℂ) : Prop :=
  ∃ (N : ℕ) (a b c : Fin N → Fin 2 → ℂ) (p : Fin N → ℝ),
    (∀ i, IsUnit (a i) ∧ IsUnit (b i) ∧ IsUnit (c i)) ∧
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    ρ = ∑ i, (p i) • outer (tensor3 (a i) (b i) (c i))

/-- The white-noise threshold value `lam0 = 1 - 1/√2`. -/
noncomputable def lam0 : ℝ := 1 - 1 / Real.sqrt 2

/-- The question: for every rank-four PPT density matrix, the state mixed with white noise at
`lam0` is fully separable. -/
theorem main :
    (∀ ρ : Matrix H H ℂ, IsPPT ρ → ρ.rank = 4 →
      FullySeparable (((1 - lam0 : ℝ) : ℂ) • ρ + (lam0 : ℂ) • ((1 / 8 : ℂ) • 1))) ∨
    ¬ (∀ ρ : Matrix H H ℂ, IsPPT ρ → ρ.rank = 4 →
      FullySeparable (((1 - lam0 : ℝ) : ℂ) • ρ + (lam0 : ℂ) • ((1 / 8 : ℂ) • 1))) := by
  sorry

end OMA.Physics.rank_four_ppt_white_noise
