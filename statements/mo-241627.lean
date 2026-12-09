import Mathlib

/-!
# Boundary behavior of harmonic function on the square

Source: https://mathoverflow.net/questions/241627
Credit: @xor2k

The question (MathOverflow 241627) reads:
  Is there a constant C such that if u:[0,1]^2 -> R is harmonic with u in L^infty(boundary [0,1]^2)
  (if you prefer you can also assume ||u||_infty = 1 on the boundary and u smooth on the part of
  the boundary where y>0) one has:
    | int_0^{1/2} u(t,0)dt - int_{1/2}^1 u(t,0)dt |
      <= C int_{[0,1]^4} |u(x_1,y_1)-u(x_2,y_2)| dx_1dx_2dy_1dy_2 ?

What is stated: `main` is the YES answer, there is a real constant C such that the inequality
holds for every u in the class below. (The answer on the page says NO; the proof file is a
disproof.)

Reading choices:
* The plane is identified with the complex numbers, the point (x, y) is `⟨x, y⟩ : ℂ`, and the
  closed unit square is `square`. Harmonic is Mathlib's `InnerProductSpace.HarmonicOnNhd`:
  twice continuously differentiable with vanishing Laplacian on a neighbourhood of every point of
  the closed square. This is the most restrictive natural reading of harmonic on [0,1]^2 with
  bounded boundary values: such a u is bounded and smooth on the whole closed square (so the
  optional assumption of smoothness on the boundary part y>0 holds), and the class is contained
  in every other reading; hence `main` is the weakest form of the claim, and its failure refutes
  the claim for every larger class.
* The optional normalization ||u||_infty = 1 on the boundary is not imposed: both sides of the
  inequality are homogeneous of degree 1 in u, so the claim with the normalization is equivalent
  to the claim without it (u = 0 on the boundary forces u = 0 on the square by the maximum
  principle).
* The integral over [0,1]^4 is written as the iterated interval integral over x_1, x_2, y_1, y_2
  in [0,1], outer to inner; for continuous integrands this equals the Lebesgue integral over
  [0,1]^4 by Fubini. C is any real number.
-/

namespace OMA.S_mo_241627

/-- The closed unit square [0,1]^2, as a subset of the complex plane. -/
def square : Set ℂ := {z | z.re ∈ Set.Icc (0 : ℝ) 1 ∧ z.im ∈ Set.Icc (0 : ℝ) 1}

/-- The YES answer: some constant C bounds the Haar coefficient of the bottom edge values by
C times the integral of |u(x_1,y_1) - u(x_2,y_2)| over [0,1]^4, for every u harmonic on a
neighbourhood of the closed unit square. -/
theorem main : ∃ C : ℝ, ∀ u : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd u square →
    |(∫ t in (0 : ℝ)..(1 / 2), u ⟨t, 0⟩) - ∫ t in (1 / 2 : ℝ)..1, u ⟨t, 0⟩| ≤
      C * ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1,
        |u ⟨x₁, y₁⟩ - u ⟨x₂, y₂⟩| := by
  sorry

end OMA.S_mo_241627
