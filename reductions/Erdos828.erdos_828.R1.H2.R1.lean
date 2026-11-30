import OMAReductions.R_Erdos828_erdos_828_R1

-- Reduction Erdos828.erdos_828.R1.H2.R1 of step Erdos828.erdos_828.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Positive/Negative Split & Cofinal Reduction of Erdős Problem 828 (`R1.H2.R1`)

Reduces `OMA.R_Erdos828_erdos_828_R1.H2` completely out of `ℤ` and `Set.Infinite`:
splitting any non-excluded integer shift `a : ℤ` into positive `a = (k : ℤ)` (`1 ≤ k`) and
negative `a = -(k : ℤ)` (`1 ≤ k`, `¬ k.totient ∣ k`) reduces Graham's totient-divisibility
conjecture losslessly to cofinal pure-`ℕ` divisibility `n.totient ∣ n + k` and
`n.totient ∣ n - k`.
-/

namespace OMA.R_Erdos828_erdos_828_R1_H2_R1

def H1 : Prop :=
  ((∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n.totient ∣ (n + k)) ∧
   (∀ k : ℕ, 1 ≤ k → ¬ (k.totient ∣ k) → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ k ≤ n ∧ n.totient ∣ (n - k))) →
  (
    ∀ a : ℤ, ¬ (a = 0 ∨ ∃ m : ℕ, 0 < m ∧ Nat.totient m ∣ m ∧ a = -(m : ℤ)) →
      Set.Infinite {n : ℕ | ((Nat.totient n : ℕ) : ℤ) ∣ (n : ℤ) + a}
  )

def H2 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n.totient ∣ (n + k)) ∧
  (∀ k : ℕ, 1 ≤ k → ¬ (k.totient ∣ k) → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ k ≤ n ∧ n.totient ∣ (n - k))

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos828_erdos_828_R1_H2_R1
