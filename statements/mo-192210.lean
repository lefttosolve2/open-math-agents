import Mathlib

/-!
# An obstruction to the proposed hypersingular operator formula

Source: https://mathoverflow.net/questions/192210 (math110)
Credit: @asternberg

Test the claimed universal identity on a unit circle, once with angle
πt and once with angle π(t−7/8). Evaluate at the same point at times
0 and 7/8. Parameterize the support by s in [1/4,1/2]. Its parameter
in the second chart is s−9/8, so the differences τ−t are s and s−2.
All points and tangent vectors agree, with the same positive speed π.

K is the common real geometric part of L, comprising all the Hankel terms.
The conclusion works for every such continuous term. We compare real
parts after multiplying by the common speed. The density is a polynomial
bump on this interval, extended by zero, of class C³. Nothing touches the
singular point or a chart seam. No finite-part convention is involved.
-/

namespace OMA.S_mo_192210

open Real
noncomputable section

def point (s : ℝ) := (cos (π*s), sin (π*s))
def tangent (s : ℝ) := (-π * sin (π*s), π * cos (π*s))

def bump (s : ℝ) := (s - 1/4)^4 * (1/2 - s)^4

def rhs (K : ℝ → ℝ) (a b d : ℝ) :=
  ∫ s in (1/4 : ℝ)..1/2,
    a * deriv bump s / (s-d) + (K s - b / (s-d)^2)*bump s

theorem main :
    (∀ s ∈ Set.Icc (1/4:ℝ) (1/2),
      s-9/8 ∈ Set.Ioo (-1:ℝ) 1 ∧
      point (s-9/8-7/8) = point s ∧ tangent (s-9/8-7/8) = tangent s) ∧
    ∀ K : ℝ → ℝ, ContinuousOn K (Set.Icc (1/4:ℝ) (1/2)) →
      (∀ a b : ℝ, rhs K a b 0 = rhs K a b 2 ↔ a=b) ∧
      ¬ ∃ value : ℝ, value = rhs K (1/(2*π)) (1/π) 0 ∧
        value = rhs K (1/(2*π)) (1/π) 2 := by
  sorry

end
end OMA.S_mo_192210
