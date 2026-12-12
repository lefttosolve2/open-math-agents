import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.H1.R1.H1.R1.H2.R1.H3: each prime q with 3 dividing q+1 gives a factor 3 on the left, and the right side has only 3^e
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro a e u S hS h
  have h1 : 3 ^ (S.filter (fun q => 3 ∣ q + 1)).card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_const]
    refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ ?_) (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ S))
    intro q hq
    have h0 : 3 ∣ q + 1 := (Finset.mem_filter.1 hq).2
    show 3 ∣ 1 + q
    omega
  have h2 : 3 ^ (S.filter (fun q => 3 ∣ q + 1)).card ∣ 3 ^ e * (2 * 2 ^ a * ∏ p ∈ S, p) := by
    have h3 : 3 ^ e * (2 * 2 ^ a * ∏ p ∈ S, p) = u * ∏ p ∈ S, (1 + p) := by rw [h]; ring
    rw [h3]
    exact Dvd.dvd.mul_left h1 u
  have hcop : Nat.Coprime (3 ^ (S.filter (fun q => 3 ∣ q + 1)).card) (2 * 2 ^ a * ∏ p ∈ S, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.mul_right
      · norm_num
      · exact Nat.Coprime.pow_right a (by norm_num)
    · apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes Nat.prime_three (hS p hp).1).2 (Ne.symm (hS p hp).2)
  have h4 := hcop.dvd_of_dvd_mul_right h2
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h4
