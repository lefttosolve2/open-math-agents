import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2_H2_R1.H1 := by
  intro X m hX hm g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hX
  have hdvd : ∀ p ∈ m.primeFactors, g ∣ m.factorization p := fun p hp =>
    (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hp)
  have hm0 : m ≠ 0 := by omega
  have key : (∏ p ∈ m.primeFactors, p ^ (m.factorization p / g)) ^ g = m := by
    rw [← Finset.prod_pow]
    conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization]
    apply Finset.prod_congr rfl
    intro p hp
    rw [← pow_mul, Nat.div_mul_cancel (hdvd p hp)]
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / g), ?_, key.symm⟩
  by_contra h
  push Not at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ h) with h0 | h1
  · rw [h0, zero_pow hg.ne'] at key
    omega
  · rw [h1, one_pow] at key
    omega
