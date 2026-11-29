import Mathlib

/-!
# A series for `1/π` with generalized central trinomial coefficients

Source: https://arxiv.org/abs/1911.05456
Credit: @jarrettbranch

Z.-W. Sun, *New series for powers of `π` and related congruences*. With the generalized central
trinomial coefficients `T_k(b, c)` (the coefficient of `x^k` in `(x^2 + bx + c)^k`): *For example,
we conjecture that `Σ_{k≥0} (39480k + 7321) T_k(14, 1) T_k(11, -11)^2 / (-29700)^k = 6795√5/π`.*

Conventions:
* `T k b c = Σ_{j ≤ k/2} C(k, 2j) C(2j, j) b^{k-2j} c^j`, the standard closed form of the
  coefficient of `x^k` in `(x^2 + bx + c)^k`, as an integer.
* The identity is stated with `HasSum` (the series converges geometrically). `main` states it.
-/

namespace OMA.S_arxiv_1911_05456

/-- The generalized central trinomial coefficient `T_k(b, c)`. -/
def T (k : ℕ) (b c : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (k / 2 + 1), (k.choose (2 * j) * (2 * j).choose j : ℕ) * b ^ (k - 2 * j) * c ^ j

/-- The conjectured identity of arXiv:1911.05456. -/
theorem main : HasSum (fun k : ℕ =>
      (39480 * (k : ℝ) + 7321) * (T k 14 1 : ℝ) * (T k 11 (-11) : ℝ) ^ 2 / (-29700 : ℝ) ^ k)
    (6795 * Real.sqrt 5 / Real.pi) := by
  sorry

end OMA.S_arxiv_1911_05456
