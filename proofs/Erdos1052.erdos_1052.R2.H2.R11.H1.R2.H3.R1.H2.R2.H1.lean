import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R11.H1.R2.H3.R1.H2.R2.H1: c is coprime to 2 and 3, so it divides the product over T; the primes of T dividing c multiply to a divisor of c that c divides in turn
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R2.H1 := by
  intro c a T hc hT hdvd
  classical
  have hno : ∀ r : ℕ, r.Prime → r ≤ 3 → ¬ r ∣ c := by
    intro r hr hr3 hrc
    have h := Nat.minFac_le_of_dvd hr.two_le hrc
    omega
  have hcop2 : Nat.Coprime c 2 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (hno 2 Nat.prime_two (by norm_num)))
  have hcop3 : Nat.Coprime c 3 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (hno 3 Nat.prime_three (by norm_num)))
  have hcop : Nat.Coprime c (2 ^ a * 19683) := by
    have e : (19683 : ℕ) = 3 ^ 9 := by norm_num
    rw [e]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right a hcop2) (Nat.Coprime.pow_right 9 hcop3)
  have hd1 : c ∣ ∏ q ∈ T, q := hcop.dvd_of_dvd_mul_left hdvd
  refine ⟨T.filter (fun q => q ∣ c), Finset.filter_subset _ _, ?_⟩
  have hsplit := Finset.prod_filter_mul_prod_filter_not T (fun q => q ∣ c) (fun q => q)
  have hcop' : Nat.Coprime c (∏ q ∈ T.filter (fun q => ¬ q ∣ c), q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (hT q hq'.1)).mpr hq'.2)
  have hd2 : c ∣ ∏ q ∈ T.filter (fun q => q ∣ c), q := by
    rw [← hsplit] at hd1
    exact hcop'.dvd_of_dvd_mul_right hd1
  have hd3 : (∏ q ∈ T.filter (fun q => q ∣ c), q) ∣ c := by
    refine Finset.prod_primes_dvd c ?_ ?_
    · intro q hq
      exact (hT q (Finset.mem_filter.mp hq).1).prime
    · intro q hq
      exact (Finset.mem_filter.mp hq).2
  exact Nat.dvd_antisymm hd3 hd2
