import OMAReductions.R_oeis_a005563_R1
import Mathlib

/-!
# oeis-a005563.R1.H1: Brocard's equation for k ≤ 7

For k ≤ 7, k! + 1 ≤ 5041, so n ≤ 5041; the kernel checks all pairs (k, n) with k < 8, n < 5042.
-/

namespace A005563F

def ok : Bool := (List.range 8).all fun k => (List.range 5042).all fun n =>
  n ^ 2 != k.factorial + 1 || (n == 5 && k == 4) || (n == 11 && k == 5) || (n == 71 && k == 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ok_true : ok = true := by decide +kernel

lemma tab (k : ℕ) (hk : k < 8) (n : ℕ) (hn : n < 5042) (h : n ^ 2 = k.factorial + 1) :
    n = 5 ∧ k = 4 ∨ n = 11 ∧ k = 5 ∨ n = 71 ∧ k = 7 := by
  have h1 := ok_true
  simp only [ok, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 k hk n hn with ((h2 | h2) | h2) | h2
  · exact absurd h h2
  · exact Or.inl h2
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h2)

end A005563F

theorem OMA.solution : OMA.R_oeis_a005563_R1.H1 := by
  intro n k hk h
  have hf : k.factorial ≤ Nat.factorial 7 := Nat.factorial_le hk
  have h7 : Nat.factorial 7 = 5040 := by decide
  have hn : n < 5042 := by
    by_contra hc
    push_neg at hc
    have : 5042 * 5042 ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hc hc
    omega
  exact A005563F.tab k (by omega) n hn h
