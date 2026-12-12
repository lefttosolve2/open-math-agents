import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R9.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R9.H1.R2.H2.R1
-- Credit: @gbkr

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1.H1 := by
  intro P D
  apply Set.Finite.subset (Set.finite_Iic ((∏ p ∈ P.filter Nat.Prime, p) ^ D))
  rintro b ⟨hb, hP, hD⟩
  have hQ : (∏ p ∈ P.filter Nat.Prime, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (Finset.mem_filter.mp hp).2.ne_zero)
  apply Nat.le_of_dvd (by positivity)
  rw [← Nat.factorization_le_iff_dvd hb.ne' (pow_ne_zero _ hQ), Nat.factorization_pow]
  intro p
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ b.primeFactors
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 : 1 ≤ (∏ p ∈ P.filter Nat.Prime, p).factorization p := by
      have : p ∣ ∏ p ∈ P.filter Nat.Prime, p :=
        Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_filter.mpr ⟨hP hp, hpp⟩)
      exact (hpp.dvd_iff_one_le_factorization hQ).mp this
    have h2 : b.factorization p + 1 ≤ D := by
      refine le_trans ?_ hD
      rw [Nat.card_divisors hb.ne']
      exact Finset.single_le_prod' (f := fun x => b.factorization x + 1) (fun i _ => by omega) hp
    calc b.factorization p ≤ D * 1 := by omega
      _ ≤ D * _ := Nat.mul_le_mul_left D h1
  · have : b.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
    omega
