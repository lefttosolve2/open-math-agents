import Mathlib

/-!
# Numerical-range containment for two-by-two cyclic shifts

Mao-Ting Chien, Steve Kirkland, Chi-Kwong Li, and Hiroshi Nakazato,
*Numerical ranges of cyclic shift matrices*, Theorem 4.1.
https://arxiv.org/abs/2304.06050

The numerical range of the matrix with off-diagonal entries `a, b` and
zero diagonal consists of the values of its quadratic form on complex unit
vectors. The definition uses the real and imaginary coordinates of that form.
For nonnegative weights, containment is equivalent to comparing both
semiaxes of the resulting elliptical disks.
-/

namespace OMA.S_arxiv_2304_06050

def numericalRange (a b : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ x y u v : ℝ, x^2 + y^2 + u^2 + v^2 = 1 ∧
    z = ((a+b) * (x*u + y*v), (a-b) * (x*v - y*u))}

theorem main : ∀ a₁ a₂ b₁ b₂ : ℝ,
    0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ b₁ → 0 ≤ b₂ →
    (numericalRange b₁ b₂ ⊆ numericalRange a₁ a₂ ↔
      |b₁ - b₂| ≤ |a₁ - a₂| ∧ b₁ + b₂ ≤ a₁ + a₂) := by
  sorry

end OMA.S_arxiv_2304_06050
