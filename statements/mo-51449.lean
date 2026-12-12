import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Noncommuting linear Stratonovich systems
Source: https://mathoverflow.net/questions/51449

Use the Stratonovich generator D_A + (1/2)∑ D_B D_B, where D_C is
differentiation along x ↦ Cx. The formula requires no commutators to
vanish. Applying the usual expectation identity to the first formula
gives a closed linear ODE for the mean. The second formula gives the
integrand in the evolution of the expected ratio. It is local off the
denominator hyperplane. Use stopping inside compact subsets of this
chart before taking expectations, and remove stops only with appropriate
integrability. In general the expression involves other moments.

For rotations (in particular the two cross products in dimension three),
each driving vector is perpendicular to x. The last conclusion gives a
pathwise first integral by the Stratonovich chain rule, since each
directional derivative vanishes separately. The stochastic generator
and chain rules are inputs to this method. The theorem computes the
actions of the differential operators from their derivative definitions.
-/

namespace OMA.S_mo_51449

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Vec n →ₗ[ℝ] Vec n

noncomputable def along {n : ℕ} (C : Mat n) (f : Vec n → ℝ) (x : Vec n) : ℝ :=
  deriv (fun s : ℝ => f (x + s • C x)) 0

noncomputable def gen {n m : ℕ} (A : Mat n) (B : Fin m → Mat n)
    (f : Vec n → ℝ) (x : Vec n) : ℝ :=
  along A f x + (∑ k, along (B k) (along (B k) f) x) / 2

noncomputable def quotientTerm {n : ℕ} (i j : Fin n) (x y : Vec n) : ℝ :=
  (y i * x j - x i * y j) / (x j)^2

noncomputable def radiusSq {n : ℕ} (x : Vec n) : ℝ := ∑ i, (x i)^2

theorem main : ∀ {n m : ℕ} (A : Mat n) (B : Fin m → Mat n) (x : Vec n),
    (∀ i, gen A B (fun y => y i) x = A x i + (∑ k, B k (B k x) i) / 2) ∧
    (∀ i j, x j ≠ 0 →
      gen A B (fun y => y i / y j) x = quotientTerm i j x (A x) +
        (∑ k, (quotientTerm i j x (B k (B k x)) -
          2 * (B k x j / x j) * quotientTerm i j x (B k x))) / 2) ∧
    (∀ C : Mat n, (∑ i, x i * C x i) = 0 → along C radiusSq x = 0) := by
  sorry

end OMA.S_mo_51449
