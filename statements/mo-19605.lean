import Mathlib

/-!
# Is it possible for the repeated doubling of a non torsion point of an elliptic curve stays bounded in the affine plane?

Source: https://mathoverflow.net/questions/19605
Credit: @nlhoahiep

Question, as the source states it: "Let $P=(x_1,y_1)$ be a non torsion point on an elliptic curve
$y^2=x^3+Ax+B$. Let $(x_n,y_n)=P^{2^n}. x_n,y_n$ are rationals with heights growing rapidly.
Can ${x_n} {y_n}$ stay bounded?" (Title: "Is it possible for the repeated doubling of a non
torsion point of an elliptic curve stays bounded in the affine plane?")

Conventions:
* The elliptic curve $y^2 = x^3 + A x + B$ over `ℚ` is encoded as the short Weierstrass curve
  `W : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩` satisfying `W.IsElliptic` (i.e., `IsUnit W.Δ`,
  equivalently `4 * A ^ 3 + 27 * B ^ 2 ≠ 0`). Because $x_n, y_n \in \mathbb{Q}$ for infinitely many
  distinct points $[2^n]P$, the coefficients $A, B$ are necessarily rational.
* Rational points and the group law are encoded by Mathlib's `AddCommGroup` structure on
  `W.toAffine.Point`, where `0` is the point at infinity and `.some x y h` is an affine point
  `(x, y) ∈ ℚ²`. Repeated doubling $P^{2^n}$ (written multiplicatively in the source) is
  `(2 ^ n : ℕ) • P`.
* "Non-torsion" is `¬ IsOfFinAddOrder P` (equivalently `∀ k : ℕ, 0 < k → k • P ≠ 0`), which in
  particular implies `P ≠ 0` and `(2 ^ n : ℕ) • P ≠ 0` for every `n : ℕ`.
* Indexing over `n : ℕ` (starting at `n = 0`, i.e., `P, 2P, 4P, ...`) is equivalent to starting at
  `n = 1`, since adding or dropping the single affine point `P` does not affect boundedness.
* Boundedness in the affine plane is stated as `∃ M : ℚ, ∀ n : ℕ, ... |x| ≤ M ∧ |y| ≤ M`, using
  the standard archimedean absolute value on `ℚ` (equivalent to boundedness in `ℝ²`, and on
  `y² = x³ + A x + B` also equivalent to boundedness of `x_n`, `y_n`, or `x_n * y_n` individually).

`main` states the positive answer (that such an elliptic curve and non-torsion rational point
exist).
-/

namespace OMA.S_mo_19605

theorem main :
    ∃ (A B : ℚ),
      let W : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩
      W.IsElliptic ∧
      ∃ (P : W.toAffine.Point), ¬ IsOfFinAddOrder P ∧
        ∃ M : ℚ, ∀ n : ℕ,
          ∃ (x y : ℚ) (h : W.toAffine.Nonsingular x y),
            (2 ^ n : ℕ) • P = .some x y h ∧ |x| ≤ M ∧ |y| ≤ M := by
  sorry

end OMA.S_mo_19605
