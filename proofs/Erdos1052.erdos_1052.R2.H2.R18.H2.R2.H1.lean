import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R18.H2.R2.H1 of Erdos Problem 1052.
-- Proof: 7 does not divide C, so 7 exactly divides b to the third power and
-- 1 + 7 ^ 3 = 344 = 8 * 43 is a factor of u. Hence 43 divides the right side
-- (2 * b) * prod S. As 43 is coprime to 2 * b, it divides some prime p in S, so p = 43.

namespace OMA.Erdos1052StepR18H2R2H1

theorem solution_aux : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2.H1 := by
  intro C a S oddC cop
  intro b u hS bal
  have hC0 : C ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero oddC
  have p7 : Nat.Prime 7 := by norm_num
  have p43 : Nat.Prime 43 := by norm_num
  have c7 : Nat.Coprime 7 C := Nat.Coprime.coprime_mul_right cop
  have c43 : Nat.Coprime 43 C := Nat.Coprime.coprime_mul_left cop
  have n7 : ¬ 7 ∣ C := (Nat.Prime.coprime_iff_not_dvd p7).mp c7
  have n43 : ¬ 43 ∣ C := (Nat.Prime.coprime_iff_not_dvd p43).mp c43
  have hb0 : b ≠ 0 := by
    show 2 ^ a * (7 ^ 3 * C) ≠ 0
    positivity
  have hf : b.factorization 7 = 3 := by
    show (2 ^ a * (7 ^ 3 * C)).factorization 7 = 3
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hC0]
    simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [Nat.factorization_eq_zero_of_not_dvd n7, p7.factorization_self,
      (Nat.prime_two).factorization, Finsupp.single_apply]
    simp
  have hmem : 7 ∈ b.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨p7, ?_, hb0⟩
    show 7 ∣ 2 ^ a * (7 ^ 3 * C)
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self 7 (by norm_num)) C) _
  have hu : 43 ∣ u := by
    have h1 : (1 + 7 ^ b.factorization 7) ∣ u :=
      Finset.dvd_prod_of_mem (fun q => 1 + q ^ b.factorization q) hmem
    rw [hf] at h1
    exact dvd_trans (by norm_num) h1
  have hR : 43 ∣ (2 * b) * ∏ p ∈ S, p := by
    rw [← bal]
    exact Dvd.dvd.mul_right hu _
  rcases (Nat.Prime.dvd_mul p43).mp hR with h | h
  · exfalso
    have h' : 43 ∣ 2 * (2 ^ a * (7 ^ 3 * C)) := h
    rcases (Nat.Prime.dvd_mul p43).mp h' with h2 | h2
    · norm_num at h2
    rcases (Nat.Prime.dvd_mul p43).mp h2 with h3 | h3
    · have := Nat.Prime.dvd_of_dvd_pow p43 h3
      norm_num at this
    rcases (Nat.Prime.dvd_mul p43).mp h3 with h4 | h4
    · norm_num at h4
    · exact n43 h4
  · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finset_prod_iff (Nat.Prime.prime p43) _).mp h
    rw [(Nat.prime_dvd_prime_iff_eq p43 (hS p hp)).mp hd]
    exact hp

end OMA.Erdos1052StepR18H2R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2.H1 :=
  OMA.Erdos1052StepR18H2R2H1.solution_aux
