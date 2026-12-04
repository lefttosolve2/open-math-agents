import Mathlib

/-!
# Two questions around the $abc$-conjecture

Source: https://mathoverflow.net/questions/351847
Credit: @King-ty

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_351847

/-- The radical expression in the source's definition of `R`.
Natural division is used because the quotient by `gcd(a,b)^3` is exact. -/
noncomputable def R (a b : ℕ) : ℕ :=
  UniqueFactorizationMonoid.radical (a * b * (a + b) / (Nat.gcd a b) ^ 3)

/-- The matrix in the source's precise question 3. Indices `a,b : Fin n`
represent the positive integers `a+1,b+1` occurring in `1 ≤ a,b ≤ n`. -/
noncomputable def G (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b =>
    let r : ℝ := (R (a.val + 1) (b.val + 1) : ℝ)
    (-2 / r ^ 2) * (4 / r ^ 2 - 2)

/-- The source asks whether `G_n` is positive definite for every `n`. -/
theorem main : ∀ n : ℕ, (G n).PosDef := by
  sorry

end OMA.S_mo_351847

