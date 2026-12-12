import Mathlib

/-!
# Riemann theta function with asymptotically large Toeplitz matrix

Source: https://mathoverflow.net/questions/234646
Credit: @treybeathard-jpg

The original asks what a fixed exponential scaling does as the dimensions
of a Toeplitz matrix tend to infinity, and how to evaluate a related circle
integral. For nested uniformly positive definite Toeplitz matrices, the
logarithm of the theta sum divided by dimension always converges. Even the
nested positive definite integer matrices 2I + J, where J has every entry
one, admit no fixed exponential scaling with a strictly positive finite
limit. Their exact critical scale is a one-dimensional theta sum.

The circle integral is over one full turn for each angle. Its value is
(2π)^n times the absolutely convergent sum of the constant terms in
the ordinary exponential series of the displayed Laurent polynomial.
The polynomial uses zᵀMz as in the question.
-/

open scoped BigOperators ComplexConjugate
open Complex Filter MeasureTheory Set Topology

namespace OMA.S_mo_234646

noncomputable def toeplitzQ (a : ℤ → ℝ) {n : ℕ} (x : Fin n → ℤ) : ℝ :=
  ∑ i, ∑ j, (x i : ℝ) * a ((i.val : ℤ) - (j.val : ℤ)) * (x j : ℝ)

noncomputable def theta (a : ℤ → ℝ) (n : ℕ) : ℝ :=
  ∑' x : Fin n → ℤ, Real.exp (-toeplitzQ a x)

def Coercive (a : ℤ → ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ (n : ℕ) (x : Fin n → ℤ), δ * (∑ i, (x i : ℝ)^2) ≤ toeplitzQ a x

noncomputable def counterSymbol (k : ℤ) : ℝ := if k = 0 then 3 else 1

noncomputable def thetaScale : ℝ := ∑' k : ℤ, Real.exp (-(2 * (k : ℝ)^2))

noncomputable def circleExponent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (y z : Fin n → ℂ) :
    ℂ := -(∑ i, ∑ j, z i * M i j * z j) + ((2 * (∑ i, z i * y i).re : ℝ) : ℂ)

noncomputable def circlePolynomial {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  -(∑ i, ∑ j, AddMonoidAlgebra.single (Pi.single i 1 + Pi.single j 1) (M i j))
    + (∑ i, AddMonoidAlgebra.single (Pi.single i 1) (y i))
    + (∑ i, AddMonoidAlgebra.single (-Pi.single i 1) (conj (y i)))

noncomputable def circleBox (n : ℕ) : Set (Fin n → ℝ) :=
  univ.pi (fun _ => Ioc 0 (2 * Real.pi))

noncomputable def circleTerm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ)
    (r : ℕ) : ℂ :=
  ((circlePolynomial M y) ^ r).coeff 0 / (r.factorial : ℂ)

theorem main :
    (∀ a : ℤ → ℝ, Coercive a → ∃ L : ℝ,
      Tendsto (fun n : ℕ => Real.log (theta a n) / n) atTop (𝓝 L)) ∧
    Coercive counterSymbol ∧
    (∀ R : ℝ, thetaScale ≤ R →
      Tendsto (fun n => theta counterSymbol n / R ^ n) atTop (𝓝 0)) ∧
    (∀ R : ℝ, 0 < R → R < thetaScale →
      Tendsto (fun n => theta counterSymbol (2*n) / R ^ (2*n)) atTop atTop) ∧
    (¬ ∃ R > (0 : ℝ), ∃ L > (0 : ℝ),
      Tendsto (fun n => theta counterSymbol n / R ^ n) atTop (𝓝 L)) ∧
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ),
      Summable (fun r => ‖circleTerm M y r‖) ∧
      (∫ x in circleBox n, Complex.exp
        (circleExponent M y (fun i => Complex.exp ((x i : ℂ) * I)))) =
        (((2 * Real.pi) ^ n : ℝ) : ℂ) * ∑' r, circleTerm M y r) := by
  sorry

end OMA.S_mo_234646
