import Mathlib

/-!
# Two questions around the abc-conjecture

Source: https://mathoverflow.net/questions/351847
Credit: @lightsmite

The question (user6671, MathOverflow, 2020-02-03) defines, for natural numbers `a, b`,
`d(a, b) = 1 - 2 gcd(a, b) / (a + b)` and `d_ABC(a, b) = 1 - 2 gcd(a, b)³ / (a b (a + b))`, and
`D_ε(a, b) := 1 - 2 / (K_ε · rad(2 / (1 - d_ABC(a, b)))^(1 + ε))` with `K_ε = 1 / 2^ε`. It states:
"for example for `ε = 1/2` this version is wrong but my conjecture is that for `ε ≥ 1` this is
true", where "this" is the inequality `d(a, b) < D_ε(a, b)`. That conjecture is the statement below.
(The further questions in the post, on Euclidean embeddability of `D_ε` and positive definiteness of
a Gram matrix, are not formalized here.)

Formalization notes:
* `a, b` are positive natural numbers (`d_ABC` divides by `a b (a + b)`), and `a ≠ b`: for `a = b`
  both sides are `0` (`d(a, a) = D_ε(a, a) = 0`, as for any metric), so the strict inequality is
  meant for distinct points.
* `2 / (1 - d_ABC(a, b)) = a b (a + b) / gcd(a, b)³`, which is a natural number
  (`(a/g)(b/g)((a+b)/g)` with `g = gcd(a, b)`); `R a b` is its radical, computed with exact ℕ
  division and Mathlib's `UniqueFactorizationMonoid.radical` (product of the distinct primes).
* `ε` is real, `x ^ y` is `Real.rpow`.
* Checked numerically: the inequality holds for `ε = 1` and all `1 ≤ a < b < 300`; for `ε = 1/2`
  it fails at `(a, b) = (3, 125)` and `(6, 250)`, matching "for `ε = 1/2` this version is wrong".
-/

namespace OMA.S_mo_351847

/-- `d(a, b) = 1 - 2 gcd(a, b) / (a + b)`. -/
noncomputable def d (a b : ℕ) : ℝ := 1 - 2 * (Nat.gcd a b : ℝ) / ((a : ℝ) + b)

/-- `rad(2 / (1 - d_ABC(a, b))) = rad(a b (a + b) / gcd(a, b)³)`. -/
noncomputable def R (a b : ℕ) : ℕ :=
  UniqueFactorizationMonoid.radical (a * b * (a + b) / Nat.gcd a b ^ 3)

/-- `D_ε(a, b) = 1 - 2 / (K_ε · rad(2 / (1 - d_ABC(a, b)))^(1 + ε))` with `K_ε = 1 / 2^ε`. -/
noncomputable def D (ε : ℝ) (a b : ℕ) : ℝ :=
  1 - 2 / ((1 / (2 : ℝ) ^ ε) * (R a b : ℝ) ^ (1 + ε))

theorem main :
    ∀ ε : ℝ, 1 ≤ ε → ∀ a b : ℕ, 0 < a → 0 < b → a ≠ b → d a b < D ε a b := by
  sorry

end OMA.S_mo_351847
