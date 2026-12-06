import Mathlib

/-!
# Minimizing the spectral radius of a diagonally scaled inverse M-matrix

The MathOverflow question asks how to minimize the spectral radius of D A
when the nonnegative diagonal entries of D have a prescribed sum b.
Here A is nonnegative and invertible and its inverse B has nonpositive
off-diagonal entries. These are precisely the inverse M-matrix assumptions.

Maximize total B v over domain B. The minimum spectral radius is b divided
by that supremum. Each feasible v gives explicit diagonal weights with
exactly the indicated spectral radius. The original minimum is attained,
and the reconstruction approaches it to every positive tolerance, including
when an optimal diagonal has zero entries.

https://mathoverflow.net/questions/143567/optimize-spectral-radius
-/
open Finset Matrix
open scoped BigOperators
noncomputable section
namespace OMA.S_mo_143567

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The nonnegative diagonal weights whose sum is the budget. -/
def simplex (b:ℝ) (d:ι→ℝ) : Prop := (∀ i,0≤d i) ∧ ∑ i,d i=b

/-- Regard the real matrix as a complex matrix to take its full spectrum. -/
def complexify (A:Matrix ι ι ℝ) : Matrix ι ι ℂ := fun i j => (A i j:ℂ)

/-- The ordinary spectral radius of a real matrix. -/
def rho (A : Matrix ι ι ℝ) : ℝ := (spectralRadius ℂ (complexify A)).toReal

/-- The ith component of B exp(v), divided by exp(vᵢ). -/
def weight (B : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, B i j * Real.exp (v j - v i)

/-- Logarithmic coordinates for which all reconstructed coordinates are positive. -/
def domain (B : Matrix ι ι ℝ) : Set (ι → ℝ) := {v | ∀ i, 0 < weight B v i}

/-- The concave objective in logarithmic coordinates. -/
def total (B : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := ∑ i, weight B v i

/-- Recover a diagonal matrix with total budget b from a feasible v. -/
def scale (B : Matrix ι ι ℝ) (b : ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  b / total B v * weight B v i

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (b : ℝ),
    0 ≤ b → (∀ i j, 0 ≤ A i j) → A * B = 1 → B * A = 1 →
    (∀ i j, i ≠ j → B i j ≤ 0) →
    Convex ℝ (domain B) ∧ ConcaveOn ℝ (domain B) (total B) ∧
    (domain B).Nonempty ∧ BddAbove (total B '' domain B) ∧
    (∀ v ∈ domain B, simplex b (scale B b v) ∧
      rho (diagonal (scale B b v) * A) = b / total B v) ∧
    ∃ d : Fin (n + 1) → ℝ, simplex b d ∧
      (∀ e, simplex b e → rho (diagonal d * A) ≤ rho (diagonal e * A)) ∧
      rho (diagonal d * A) = b / sSup (total B '' domain B) ∧
      ∀ ε : ℝ, 0 < ε → ∃ v ∈ domain B,
        rho (diagonal (scale B b v) * A) < rho (diagonal d * A) + ε := by
  sorry

end OMA.S_mo_143567
