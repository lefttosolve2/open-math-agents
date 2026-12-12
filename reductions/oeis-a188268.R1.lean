import OMAStatements.S_oeis_a188268

-- Reduction oeis-a188268.R1 of A188268 (the Lean target is Goldbach's conjecture).
-- Credit: @ToshikiShimizu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 は有限範囲 2 < n ≤ 10000 (各偶数 n に素数 p を与えれば計算で確認できる)、H2 は n > 10000 の未解決の残り。

namespace OMA.R_oeis_a188268_R1

/-- 有限範囲: `2 < n ≤ 10000` の偶数 n での主張。 -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 2 < n → n ≤ 10000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

/-- 残りの範囲: `n > 10000` の偶数 n での主張。 -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 10000 < n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188268.main := by
  intro h1 h2 n he hn
  by_cases h : n ≤ 10000
  · exact h1 n he hn h
  · exact h2 n he (by omega)

end OMA.R_oeis_a188268_R1
