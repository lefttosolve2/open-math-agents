import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R3
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H2.R3.H2`: each `p ∈ P` with `p % 3 = 2` and `Odd (e p)` contributes at least 1 to `v_3(∏ (1 + p ^ e p))`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R3.H2 := by
  intro P e
  have hne : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := fun _ _ => by positivity
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ _ ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨_, hp3, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hp
        have hsq : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp3]
        have hpow : p ^ e p % 3 = 2 := by
          rw [hk, pow_succ, Nat.mul_mod, pow_mul, Nat.pow_mod, hsq, one_pow, hp3]; decide
        have h3dvd : 3 ^ 1 ∣ 1 + p ^ e p := by omega
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mp h3dvd
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
