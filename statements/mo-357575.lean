import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace OMA.S_mo_357575

noncomputable def phase (s : ℝ) : ℂ :=
  Complex.exp (Complex.I * (s : ℂ))

noncomputable def gauge {X A : Type} [Semiring A] [Algebra ℂ A]
    (q : X → X → ℝ) (W : X → A) (x : X) : A :=
  phase (q x x / 2) • W x

noncomputable def angle (t : ℝ) : ℝ := Real.pi * (t^3-t) / 6

noncomputable def sample (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![1, phase (angle t)]

/--
The adjoint and commutation identities alone allow a family that fails
the projective group law. For an actual projective finite matrix family,
divisibility by the matrix size forces trivial commutators. A projective
multiplier arising by exponentiating a biadditive form is converted to
the alternating Weyl multiplier by an explicit phase change.
These are algebraic results for MathOverflow 357575.
-/
theorem main :
    ((∀ t : ℝ, sample (-t) = (sample t)ᴴ ∧ (sample t)ᴴ * sample t = 1) ∧
      (∀ t s : ℝ, sample t * sample s = sample s * sample t) ∧
      ¬ ∃ c : ℂ, sample 1 * sample 1 = c • sample (1+1)) ∧
    (∀ {X : Type} [AddCommGroup X] (n : ℕ) (W : X → Matrix (Fin (n+1)) (Fin (n+1)) ℂ),
      (∀ x : X, ∃ x' : X, (n+1) • x' = x) →
      (∀ x, (W x).det ≠ 0) →
      (∀ x y, ∃ c : ℂ, c ≠ 0 ∧ W x * W y = c • W (x+y)) →
      ∀ x y, W x * W y = W y * W x) ∧
    (∀ {X A : Type} [AddCommGroup X] [Ring A] [Algebra ℂ A]
      (q : X → X → ℝ) (W : X → A),
      (∀ x y z, q (x+y) z = q x z + q y z) →
      (∀ x y z, q x (y+z) = q x y + q x z) →
      (∀ x y, W x * W y = phase (q x y) • W (x+y)) →
      ∀ x y, gauge q W x * gauge q W y =
        phase ((q x y - q y x)/2) • gauge q W (x+y)) := by
  sorry

end OMA.S_mo_357575
