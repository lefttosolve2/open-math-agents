import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R3
-- Credit: @sjortiz
-- H2 := ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3
--
-- Proof. Each p in P with p = 2 mod 3 and e p odd gives 3 | 1 + p ^ e p, so 3 ^ (number of such p) divides the (nonzero) product.

theorem OMAaux.three_dvd_one_add_pow {p e : ℕ} (hp : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h : p ^ (2 * k + 1) % 3 = 2 := by
    rw [Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R3.H2 := by
  intro P e
  have hne : ∏ p ∈ P, (1 + p ^ e p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [← Nat.prime_three.pow_dvd_iff_le_factorization hne]
  calc 3 ^ (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∏ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 3 := by rw [Finset.prod_const]
    _ ∣ ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        exact OMAaux.three_dvd_one_add_pow (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
    _ ∣ ∏ p ∈ P, (1 + p ^ e p) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
