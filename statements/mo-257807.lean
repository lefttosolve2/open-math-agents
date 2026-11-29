import Mathlib

/-!
# A product construction can fail the triangle inequality
The question asks whether an arbitrary norm on ℝ² yields a norm after
applying it to the component norms. Take N(x,y)=|x-2y|+|y| and the two
component spaces ℝ with absolute value. N satisfies the norm axioms, but
the induced product function fails the triangle inequality at (2,1) and
(2,-1).

Source: https://mathoverflow.net/questions/257807
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_257807

def N (x y : ℝ) : ℝ := |x-2*y| + |y|

theorem main : (∀ x y, 0 ≤ N x y) ∧
    (∀ x y, N x y = 0 ↔ x = 0 ∧ y = 0) ∧
    (∀ r x y, N (r*x) (r*y) = |r| * N x y) ∧
    (∀ x y u v, N (x+u) (y+v) ≤ N x y + N u v) ∧
    N |(2:ℝ)+2| |(1:ℝ)+(-1)| > N |(2:ℝ)| |(1:ℝ)| + N |(2:ℝ)| |(-1:ℝ)| := by sorry

end OMA.S_mo_257807