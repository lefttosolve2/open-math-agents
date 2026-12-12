import Mathlib

/-!
# An algebraic log canonical elliptic cusp which is not ℚ-factorial
Source: https://mathoverflow.net/questions/395047 (Flyingpanda)
Credit: @asternberg

Blow up the nodal plane cubic X³+Y³=XYZ at ten smooth points with
parameters in pts under [t:t²:1+t³]. Contract its strict transform C.
For H a line pullback the square of C is −1. The gluing test for
(H+3C)|C is the endpoint equality of the product of the ten linear
factors cubed. For multiples of the first exceptional difference
the two endpoint ratios instead differ by powers of four. Thus the
latter divisor cannot become Cartier on the contraction.
-/
namespace OMA.S_mo_395047
def pts : List ℚ := [2,1/2,3,1/3,4,1/4,5,1/5,6,1/6]
def sectionAt (u v : ℚ) := (pts.map (fun a => u-a*v)).prod ^ 3
theorem main :
    (∀ u v : ℚ, (u*v^2)^3 + (u^2*v)^3 = (u*v^2)*(u^2*v)*(u^3+v^3)) ∧
    pts.Nodup ∧ pts.length = 10 ∧ 0 ∉ pts ∧
    (∀ a b : ℚ, a ≠ 0 → b ≠ 0 → a*b^2 = a^2*b → a=b) ∧
    sectionAt 0 1 = sectionAt 1 0 ∧ sectionAt 0 1 ≠ 0 ∧
    ((3:ℤ)^2-10 = -1 ∧ (10:ℤ)^2-10*3^2 = 10) ∧
    (∀ m : ℕ, 0 < m → ((-2:ℚ)^m / (-1/2:ℚ)^m) ≠ 1) ∧
    (∀ a : ℤ, a*(-1) = 0 → a=0) := by
  sorry
end OMA.S_mo_395047
