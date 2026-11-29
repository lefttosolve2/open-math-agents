import OMAStatements.S_oeis_a073409
import Mathlib

/-! # Reduction oeis-a073409.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a073409_R1

open OMA.S_oeis_a073409

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 100 → (IsGreatest {r : ℕ | r.Prime ∧ r ≤ 2*n+1 ∧ ((r:ℤ)*(bernoulli (2*n)).num ≡ -((bernoulli (2*n)).den:ℤ) [ZMOD (r:ℤ)^2])} (a n))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 0 < n → (IsGreatest {r : ℕ | r.Prime ∧ r ≤ 2*n+1 ∧ ((r:ℤ)*(bernoulli (2*n)).num ≡ -((bernoulli (2*n)).den:ℤ) [ZMOD (r:ℤ)^2])} (a n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073409.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a073409_R1
