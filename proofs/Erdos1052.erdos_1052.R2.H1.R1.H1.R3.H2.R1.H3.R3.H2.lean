import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R3.H2 := by
  intro P e
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finset_sum_apply]
  have hone : ∀ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)),
      1 ≤ (1 + p ^ e p).factorization 3 := by
    intro p hp
    obtain ⟨-, h3, k, hk⟩ := Finset.mem_filter.1 hp
    have hd : 3 ∣ 1 + p ^ e p := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h3, hk, pow_succ, pow_mul]
      norm_num [Nat.mul_mod, Nat.pow_mod]
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity) hd
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        simpa using Finset.card_nsmul_le_sum _ _ 1 hone
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
