import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H2_R3
import Mathlib

lemma oma_two_pow_odd_mod_three (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ^ (2 * (n + 1) + 1) = 2 ^ (2 * n + 1) * 4 := by ring
    rw [h]
    omega

lemma oma_three_dvd_one_add_pow (p k : ℕ) (h3 : p % 3 = 2) :
    3 ∣ 1 + p ^ (2 * k + 1) := by
  have a1 : p ^ (2 * k + 1) % 3 = 2 := by
    rw [Nat.pow_mod, h3, oma_two_pow_odd_mod_three]
  apply Nat.dvd_of_mod_eq_zero
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H2_R3.H2 := by
  intro P e
  have hne : ∀ x ∈ P, 1 + x ^ e x ≠ 0 := fun x _ => by omega
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p _
  split_ifs with h
  · obtain ⟨h3, k, hk⟩ := h
    apply Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega)
    rw [hk]
    exact oma_three_dvd_one_add_pow p k h3
  · exact Nat.zero_le _
