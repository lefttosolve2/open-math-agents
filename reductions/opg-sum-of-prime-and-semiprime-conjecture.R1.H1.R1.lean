import OMAReductions.R_opg_sum_of_prime_and_semiprime_conjecture_R1
import Mathlib

/-!
# Step `…sum-of-prime-and-semiprime-conjecture.R1.H1`: split by `n` modulo 4

`H1` of that reduction is the open core: every **even** `n > 10` is an odd prime plus an odd semiprime, with
the prime not exceeding the semiprime.

The split is by `n % 4`, and the arithmetic forces it: `n` is even, so `n % 4 ∈ {0, 2}`, and since both
summands are **odd**, the two cases impose opposite conditions on the witness pair —

* `n ≡ 0 (mod 4)`: `p + s ≡ 0` with `p, s` odd forces `p ≡ s (mod 4)`, so the prime and the semiprime must
  agree in residue;
* `n ≡ 2 (mod 4)`: `p + s ≡ 2` forces `p ≢ s (mod 4)`, so they must differ.

Consequently a construction (or a search heuristic) valid in one class can be systematically wrong in the
other, and the two classes are of equal density among even `n`. The split is exhaustive by `by_cases`.
-/

-- Reduction opg-sum-of-prime-and-semiprime-conjecture.R1.H1.R1 of step
-- opg-sum-of-prime-and-semiprime-conjecture.R1.H1
-- Credit: @thread3d

namespace OMA.R_opg_sum_of_prime_and_semiprime_conjecture_R1_H1_R1

open OMA.S_opg_sum_of_prime_and_semiprime_conjecture

/-- The class `n ≡ 0 (mod 4)`: the two summands must share their residue mod 4. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 < n → Even n → n % 4 = 0 →
    ∃ p s : ℕ, p.Prime ∧ Odd p ∧ IsSemiprime s ∧ Odd s ∧ p + s = n ∧ p ≤ s

/-- The class `n ≡ 2 (mod 4)`: the two summands must have opposite residues mod 4. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 < n → Even n → n % 4 ≠ 0 →
    ∃ p s : ℕ, p.Prime ∧ Odd p ∧ IsSemiprime s ∧ Odd s ∧ p + s = n ∧ p ≤ s

theorem main : H1 → H2 → OMA.R_opg_sum_of_prime_and_semiprime_conjecture_R1.H1 := by
  intro h1 h2 n hn he
  by_cases h4 : n % 4 = 0
  · exact h1 n hn he h4
  · exact h2 n hn he h4

end OMA.R_opg_sum_of_prime_and_semiprime_conjecture_R1_H1_R1
