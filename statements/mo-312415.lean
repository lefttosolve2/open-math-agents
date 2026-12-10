import Mathlib

/-!
# Conjectural bound on gaps between values assumed by quadratic forms

Source: https://mathoverflow.net/questions/312415
Credit: @Rekkonnect

The source fixes a discriminant `D` and lets `S(D)` be the positive integers represented by
some binary quadratic form of discriminant `D` with integer coefficients.  It then asks for
evidence for the following analogue of Cramér's conjecture: there is a positive constant
`c_D`, depending on `D`, such that every interval `[X, X + c_D (log X)^2]` contains an element
of `S(D)`.

Two conventions are made explicit here.

* `D = 0` is excluded.  The source writes `D ≡ 0 or 1 (mod 4)`, but for `D = 0` the represented
  values are the squares (up to a constant), whose gaps grow like `2√X`, so a `(log X)^2`
  bound is false.  The cited gap paper also works with a fixed non-zero discriminant
  (`φ(|D|)` appears in its bound).
* The interval condition is stated for `X ≥ 2`.  Literally at `X = 1` the interval is the
  singleton `{1}`, and `1` need not lie in `S(D)`; the standard Cramér reading is for all
  sufficiently large `X`, and a larger constant absorbs any fixed finite initial segment.
  The source's final truncated phrase ("cover all primes") is read as the interval statement
  about `S(D)` that immediately precedes it.
-/

namespace OMA.S_mo_312415

/-- `D` is a non-zero discriminant: `D ≡ 0` or `1` modulo `4`. -/
def IsDiscriminant (D : ℤ) : Prop :=
  D ≠ 0 ∧ (D % 4 = 0 ∨ D % 4 = 1)

/-- A positive integer `n` lies in `S(D)`: it is represented by a binary quadratic form
`a x^2 + b x y + c y^2` with integer coefficients and discriminant `b^2 - 4 a c = D`. -/
def Represented (D n : ℤ) : Prop :=
  0 < n ∧ ∃ a b c x y : ℤ,
    b ^ 2 - 4 * a * c = D ∧ n = a * x ^ 2 + b * x * y + c * y ^ 2

/-- The source's Cramér-type conjecture for the values of binary quadratic forms: for every
non-zero discriminant `D` there is `c > 0` such that every interval
`[X, X + c (log X)^2]`, `X ≥ 2`, contains an element of `S(D)`. -/
theorem main :
    ∀ D : ℤ, IsDiscriminant D →
      ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 2 ≤ X →
        ∃ n : ℤ, Represented D n ∧ X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + c * (Real.log X) ^ 2 := by
  sorry

end OMA.S_mo_312415
