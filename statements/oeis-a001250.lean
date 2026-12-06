import Mathlib

/-!
# A001250: Gladkovskii's continued fraction for alternating permutations

Source: https://oeis.org/A001250
Credit: @cordellxyz

`a(n)` is the number of alternating permutations of order `n`. The entry's formula section records
(Sergei N. Gladkovskii, Nov 19 2013):

  G.f.: conjecture: 2*T(0)/(1-x) -1, where T(k) = 1 - x^2*(k+1)*(k+2)/(x^2*(k+1)*(k+2) -
  2*(1-x*(k+1))*(1-x*(k+2))/Q(k+1) ); (continued fraction).

Formalization notes:
* `Q(k+1)` is not defined anywhere in the formula; it is read as `T(k+1)`, which makes `T` a
  continued fraction, as the formula says. With any other reading the formula has no meaning.
* The series `2*T(0)/(1-x) - 1` is `1 + 2x + 4x^2 + 10x^3 + 32x^4 + ...`, which is
  `Σ a(n+1) x^n`: the formula is off by one from the entry's current offset 0
  (`a = 1, 1, 2, 4, 10, 32, ...`). `main` states the shifted identity. Read with offset 0 the
  formula would claim `1 + 2x + ... = 1 + x + ...`, which is false at `x^1`, so the shift is the
  only reading under which the conjecture can hold.
* With `F k = T k / (1 - (k+1) x)` the recursion becomes the J-fraction tail equation
  `F k = 1 / (1 - (k+1) x - ((k+1)(k+2)/2) x^2 F (k+1))`, and `F 0 = Σ E(n+1) x^n` is Eq. (1.1) of
  Q. Q. Pan and J. Zeng, J. Combin. Theory Ser. A 181 (2021) 105445 (arXiv:1910.01747), so the
  conjecture is a consequence of a published identity.
* `a` is defined by the entry's formula `a(n) = 2 * A000111(n)` for `n ≥ 2`, `a(0) = a(1) = 1`,
  where the Euler zigzag numbers `A000111` satisfy `E(0) = E(1) = 1` and
  `2 E(n+1) = Σ_{k=0}^{n} C(n,k) E(k) E(n-k)` for `n ≥ 1` (André, 1879). Both are classical
  theorems, not conjectures.
* Power series are over `ℚ`, and `⁻¹` is Mathlib's power-series inverse. Every `T k` satisfying the
  recursion has constant coefficient `1` (the fraction is `O(x^2)`), and the inner denominator has
  constant coefficient `-2`, so every inverse taken is a genuine inverse.
* The infinite continued fraction is read as a family `T : ℕ → ℚ⟦X⟧` satisfying the recursion for
  every `k`. `main` says that such a family exists and that every one of them gives the claimed
  generating function (in fact there is exactly one, since `T k` modulo `x^(m+2)` is determined by
  `T (k+1)` modulo `x^m`).
-/

namespace OMA.S_oeis_a001250

open PowerSeries

/-- The Euler zigzag numbers `E(n)` (OEIS A000111): `E 0 = E 1 = 1` and
`2 E(n+1) = Σ_{k=0}^{n} C(n,k) E(k) E(n-k)` for `n ≥ 1`. -/
def zigzag : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (∑ k : Fin (n + 2), (n + 1).choose k * zigzag k * zigzag (n + 1 - k)) / 2
decreasing_by all_goals omega

/-- `a(n)`, the number of alternating permutations of order `n` (OEIS A001250). -/
def a (n : ℕ) : ℕ := if n ≤ 1 then 1 else 2 * zigzag n

/-- Gladkovskii's recursion, with `Q(k+1)` read as `T(k+1)`:
`T(k) = 1 - x^2 (k+1)(k+2) / (x^2 (k+1)(k+2) - 2 (1 - x (k+1)) (1 - x (k+2)) / T(k+1))`. -/
def IsGladkovskiiCF (T : ℕ → ℚ⟦X⟧) : Prop :=
  ∀ k : ℕ, T k = 1 - X ^ 2 * C ((k + 1) * (k + 2) : ℚ) *
    (X ^ 2 * C ((k + 1) * (k + 2) : ℚ) -
      2 * (1 - X * C (k + 1 : ℚ)) * (1 - X * C (k + 2 : ℚ)) * (T (k + 1))⁻¹)⁻¹

/-- Gladkovskii's conjecture: the continued fraction exists, and `2 T(0)/(1-x) - 1 = Σ a(n+1) x^n`. -/
theorem main :
    (∃ T : ℕ → ℚ⟦X⟧, IsGladkovskiiCF T) ∧
    ∀ T : ℕ → ℚ⟦X⟧, IsGladkovskiiCF T →
      2 * T 0 * (1 - X)⁻¹ - 1 = mk fun n => (a (n + 1) : ℚ) := by
  sorry

end OMA.S_oeis_a001250
