import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R2.H1.R3.H2

Credit: @DPS0340
-/

namespace Proof1052R2H2R3H2R2H2R2H1R3H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R3.H2 := by
  intro P e
  have hv : (∏ p ∈ P, (1 + p ^ e p)).factorization 3 = ∑ p ∈ P, (1 + p ^ e p).factorization 3 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  rw [hv]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨_, hp3, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hp
        rw [hk]
        have hsq : (p * p) % 3 = 1 := by rw [Nat.mul_mod, hp3]; try norm_num
        have hpow : p ^ (2 * k + 1) % 3 = 2 := by
          rw [pow_succ, pow_mul, pow_two, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp3]
          try norm_num
        exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp (by omega)
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end Proof1052R2H2R3H2R2H2R2H1R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R3.H2 :=
  Proof1052R2H2R3H2R2H2R2H1R3H2.h2
