import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R1

namespace StepJAM1052

lemma seed_dvd_u (c a : ℕ) (hc : Odd c) (ha : 1 ≤ a) :
    (2^a+1) ∣ ∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p) := by
  have hc0 : c ≠ 0 := by rintro rfl; exact absurd hc (by decide)
  have hb0 : 2^a*c ≠ 0 := mul_ne_zero (by positivity) hc0
  have h2c : ¬ 2 ∣ c := by
    intro h; exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h)
  have hmem : 2 ∈ (2^a*c).primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hb0⟩
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  have hfac : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, add_zero]
  have := Finset.dvd_prod_of_mem (fun p => 1+p^(2^a*c).factorization p) hmem
  simp only [hfac] at this
  rwa [add_comm] at this

lemma not_sq_dvd_rhs (b : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ¬p ∣ b)
    (s : ℕ) (hs : s ∈ S) (hs2 : s ≠ 2) : ¬ s^2 ∣ (2*b)*(∏ p ∈ S, p) := by
  have hsp : s.Prime := (hS s hs).1
  intro h
  rw [← Finset.mul_prod_erase S (fun p => p) hs, pow_two] at h
  have h' : s ∣ (2*b) * ∏ p ∈ S.erase s, p := by
    have : s * s ∣ s * ((2*b) * ∏ p ∈ S.erase s, p) := by
      calc s * s ∣ (2*b) * (s * ∏ p ∈ S.erase s, p) := h
        _ = s * ((2*b) * ∏ p ∈ S.erase s, p) := by ring
    exact (Nat.mul_dvd_mul_iff_left hsp.pos).mp this
  rcases (Nat.Prime.dvd_mul hsp).mp h' with h2 | hX
  · rcases (Nat.Prime.dvd_mul hsp).mp h2 with h22 | hb
    · exact hs2 ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_two).mp h22)
    · exact (hS s hs).2 hb
  · obtain ⟨q, hq, hsq⟩ := (Prime.dvd_finsetProd_iff hsp.prime _).mp hX
    have hqS : q ∈ S := Finset.mem_of_mem_erase hq
    have hqs : q ≠ s := Finset.ne_of_mem_erase hq
    exact hqs ((Nat.prime_dvd_prime_iff_eq hsp (hS q hqS).1).mp hsq).symm

end StepJAM1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R1.H1 := by
  intro c hc a S b u ha hS heq s hs hsd
  have hs2 : s ≠ 2 := by
    rintro rfl
    have : (2:ℕ) ∣ 1 := by
      have h2a : (2:ℕ) ∣ 2^a := dvd_pow_self 2 (by omega)
      exact (Nat.dvd_add_right h2a).mp hsd
    omega
  have hno := StepJAM1052.not_sq_dvd_rhs b S hS s hs hs2
  have hu : (2^a+1) ∣ u := StepJAM1052.seed_dvd_u c a hc ha
  refine ⟨fun h => hno ?_, fun q hq h => hno ?_⟩
  · rw [← heq]; exact Dvd.dvd.mul_right h _
  · rw [← heq, pow_two]
    exact Nat.mul_dvd_mul (dvd_trans hsd hu)
      (dvd_trans h (Finset.dvd_prod_of_mem (fun p => 1+p) hq))
