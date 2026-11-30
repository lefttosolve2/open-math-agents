import OMAReductions.R_Lemoine_lemoine_conjecture_R1

-- Reduction Lemoine.lemoine_conjecture.R1.H2.R1 of step Lemoine.lemoine_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Single-Bounded-Witness Odd-Parameter Reduction of Lemoine's Conjecture (`Lemoine`)

Eliminates `Odd n`, the second existential `p`, and the linear sum constraint `p + 2 * q = n` from
`OMA.R_Lemoine_lemoine_conjecture_R1.H2`: writes `n = 2 * k + 1` (`5001 ≤ k`), reducing the
conjecture equivalently to finding a single bounded prime `q` with `2 ≤ q < k` such that
`2 * (k - q) + 1` is prime.
-/

namespace OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ k : ℕ, 5001 ≤ k → ∃ q : ℕ, 2 ≤ q ∧ q < k ∧ q.Prime ∧ (2 * (k - q) + 1).Prime) →
  (∀ n : ℕ, 10001 < n → Odd n → ∃ (p q : ℕ), p.Prime ∧ q.Prime ∧ p + 2 * q = n)

def H2 : Prop :=
  ∀ k : ℕ, 5001 ≤ k → ∃ q : ℕ, 2 ≤ q ∧ q < k ∧ q.Prime ∧ (2 * (k - q) + 1).Prime

theorem main : H1 → H2 → OMA.R_Lemoine_lemoine_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1
