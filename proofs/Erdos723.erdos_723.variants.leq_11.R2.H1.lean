import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n h1 h2
  have h3 : 2 ≤ n := h1
  interval_cases n
  · left; exact Nat.prime_two.isPrimePow
  · left; exact Nat.prime_three.isPrimePow
  · left; exact ⟨2, 2, Nat.prime_two.prime, by norm_num, by norm_num⟩
  · left; exact Nat.prime_five.isPrimePow
  · right; left; rfl
  · left; exact Nat.prime_seven.isPrimePow
  · left; exact ⟨2, 3, Nat.prime_two.prime, by norm_num, by norm_num⟩
  · left; exact ⟨3, 2, Nat.prime_three.prime, by norm_num, by norm_num⟩
  · right; right; rfl
  · left; exact (by norm_num : Nat.Prime 11).isPrimePow
