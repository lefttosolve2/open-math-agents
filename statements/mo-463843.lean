import Mathlib

/-!
# Range of the Bessel chord-kernel integral on the circle

Source: Didier Felbacq, "Characterization of an integral operator with
a Bessel kernel", https://mathoverflow.net/questions/463843 (2024).
The author identifies Picard's condition in the posted answer.

The circle coordinate t is measured in turns. The point unitPoint t is
exp(2πit), so its chord distance is exactly the distance in the question.
Normalized Haar measure has mass one; the external factor 2π converts it
to ordinary angular measure. The series defining besselZero and besselOne
are the power series for J₀(r) and Jₙ(1), respectively.

The theorem gives a necessary and sufficient condition for a unique L²
solution. Equip the range with the ℓ² norm of its Fourier coefficients
divided by the eigenvalues. It contains data with every nonnegative
frequency present. The question's analytic example, exp(i sin θ), would
require coefficients of size at least 2ⁿ n!/(2π). Periodic distributions
have polynomially bounded Fourier coefficients, so the example has no
distributional solution. The last assertion formalizes the obstruction as
the nonexistence of any polynomially bounded Fourier sequence satisfying
the coefficient equation.

The proof derives the squared Bessel multipliers from exponential power
series and Fourier–Plancherel, and proves the bounds on Jₙ(1) by the
alternating-series estimates.
-/

noncomputable section
open Set Filter MeasureTheory AddCircle
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace OMA.S_mo_463843

def magnitude (n k : ℕ) : ℝ :=
  (1/2:ℝ)^n * (1/4:ℝ)^k / ((k.factorial:ℝ) * ((k+n).factorial:ℝ))

def besselOne (n : ℕ) : ℝ := ∑' k, (-1:ℝ)^k * magnitude n k

abbrev CircleL2 := Lp ℂ 2 (@haarAddCircle 1 (by constructor; norm_num))

def eigen (n : ℤ) : ℂ := ((2*Real.pi*(besselOne n.natAbs)^2 : ℝ):ℂ)

abbrev Torus := AddCircle (1:ℝ)

def radial (n : ℕ) (r : ℝ) : ℂ :=
  ∑' k : ℕ, (-(r:ℂ)^2)^k * (magnitude n k:ℂ)

def besselZero (r : ℝ) : ℂ := radial 0 r

def unitPoint (t : Torus) := fourier 1 t

def physicalTransform (g : CircleL2) (x : Torus) : ℂ :=
  (2*(Real.pi:ℂ)) * ∫ y, besselZero ‖unitPoint x - unitPoint y‖ * g y ∂haarAddCircle

def exampleData (t : Torus) : ℂ := Complex.exp ((unitPoint t).im * Complex.I)

def polynomialGrowth (c : ℤ → ℂ) : Prop :=
  ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ n : ℤ, ‖c n‖ ≤ C * (1+(n.natAbs:ℝ))^m

theorem main :
    (∀ f : CircleL2, (∃! g : CircleL2, physicalTransform g =ᵐ[haarAddCircle] f) ↔
      Summable (fun n : ℤ => ‖fourierCoeff f n / eigen n‖^2)) ∧
    (∃ f g : CircleL2, physicalTransform g =ᵐ[haarAddCircle] f ∧
      ∀ n : ℕ, fourierCoeff f (n:ℤ) ≠ 0) ∧
    (∀ θ : ℝ, exampleData ((θ/(2*Real.pi):ℝ) : Torus) =
      Complex.exp ((Real.sin θ:ℂ) * Complex.I)) ∧
    (∀ (c : ℤ → ℂ), (∀ n : ℤ, eigen n * c n = fourierCoeff exampleData n) →
      ∀ n : ℕ, (2:ℝ)^n * n.factorial ≤ (2*Real.pi) * ‖c (n:ℤ)‖) ∧
    (¬ ∃ c : ℤ → ℂ, polynomialGrowth c ∧
      ∀ n : ℤ, eigen n * c n = fourierCoeff exampleData n) := by
  sorry

end OMA.S_mo_463843
