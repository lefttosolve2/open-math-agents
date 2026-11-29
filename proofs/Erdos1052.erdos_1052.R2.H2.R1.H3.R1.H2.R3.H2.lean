import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R3.H2
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3.H2 := by
  intro D k a T hOdd ha hT hEq p hp r hr h3 hrp
  obtain ⟨_, _⟩ := hOdd
  by_contra hbad
  push_neg at hbad
  obtain ⟨hnD, hnT⟩ := hbad
  have hleft : r ∣ (2 ^ a + 1) * ∏ q ∈ T, (1 + q) := by
    exact dvd_mul_of_dvd_right (dvd_trans hrp (Finset.dvd_prod_of_mem (fun q => 1 + q) hp)) _
  have hright : r ∣ 2 ^ (a + 1 - k) * D * ∏ q ∈ T, q := by
    rwa [hEq] at hleft
  have hne2 : r ≠ 2 := by omega
  have hnot2 : ¬ r ∣ 2 := by
    intro hd
    exact hne2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two r hd).resolve_left (Nat.Prime.ne_one hr))
  have hnotpow : ¬ r ∣ 2 ^ (a + 1 - k) := fun hd =>
    hnot2 (Nat.Prime.dvd_of_dvd_pow hr hd)
  rcases (Nat.Prime.dvd_mul hr).mp hright with hpowD | hprod
  · rcases (Nat.Prime.dvd_mul hr).mp hpowD with hpow | hD
    · exact hnotpow hpow
    · exact hnD hD
  · have hpos : ∀ q ∈ T, q ≠ 0 := fun q hq => Nat.Prime.ne_zero (hT q hq).1
    have hzero : (∏ q ∈ T, q).factorization r = 0 := by
      rw [Nat.factorization_prod hpos, Finset.sum_apply']
      apply Finset.sum_eq_zero
      intro q hq
      have hqP : q.Prime := (hT q hq).1
      have hqr : q ≠ r := by
        intro hqr
        apply hnT
        simpa [hqr] using hq
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hqr ((Nat.Prime.eq_one_or_self_of_dvd hqP r hd).resolve_left (Nat.Prime.ne_one hr)).symm
    have hprod0 : (∏ q ∈ T, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr hpos
    rw [Nat.factorization_def _ hr, padicValNat.eq_zero_iff] at hzero
    rcases hzero with h | h | h
    · exact Nat.Prime.ne_one hr h
    · exact hprod0 h
    · exact h hprod
