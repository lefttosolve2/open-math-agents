import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1
import Mathlib

/-! Split at n = 2, the least value above 1. -/

namespace OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 < n → Nat.totient n ∣ n - 1 → n = 2 → Prime n
def H2 : Prop := ∀ n : ℕ, 1 < n → Nat.totient n ∣ n - 1 → n ≠ 2 → Prime n
theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1.H1 := by
  intro h1 h2 n hn hd
  by_cases h : n = 2
  · exact h1 n hn hd h
  · exact h2 n hn hd h
end OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R1
