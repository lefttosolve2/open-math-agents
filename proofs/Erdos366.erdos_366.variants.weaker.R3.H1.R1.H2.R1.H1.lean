import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R1

namespace A7E366C

theorem core (a₁ a₂ u : ℕ) (h1 : 0 < a₁) (h2 : 0 < a₂) (s1 : Squarefree a₁) (s2 : Squarefree a₂)
    (hc : Nat.Coprime a₁ a₂) :
    ∀ p ∈ (a₁ * a₂ ^ 2).primeFactors, p ∣ a₁ * a₂ * u ∧ ¬ p ^ 3 ∣ a₁ * a₂ ^ 2 := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  constructor
  · rcases (Nat.Prime.dvd_mul hpp).1 hpd with h | h
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hpp.dvd_of_dvd_pow h) _) _
  · intro h3
    have hne : a₁ * a₂ ^ 2 ≠ 0 := by positivity
    rw [hpp.pow_dvd_iff_le_factorization hne, Nat.factorization_mul (by omega) (by positivity),
      Nat.factorization_pow] at h3
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h3
    have f1 := Squarefree.natFactorization_le_one p s1
    have f2 := Squarefree.natFactorization_le_one p s2
    have : a₁.factorization p = 0 ∨ a₂.factorization p = 0 := by
      by_contra hcon
      push_neg at hcon
      have d1 : p ∣ a₁ := Nat.dvd_of_factorization_pos hcon.1
      have d2 : p ∣ a₂ := Nat.dvd_of_factorization_pos hcon.2
      exact (Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hpp, d1, d2⟩) hc
    omega

end A7E366C

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R1.H1 := by
  intro a₁ a₂ b₁ b₂ u v ha1 ha2 hb1 hb2 hu hv s1 s2 s3 s4 hab ha hb
  refine ⟨?_, A7E366C.core a₁ a₂ u ha1 ha2 s1 s2 ha, A7E366C.core b₁ b₂ v hb1 hb2 s3 s4 hb⟩
  have hp := Nat.Coprime.pow 2 2 hab
  exact Nat.Coprime.coprime_dvd_right ⟨b₁, by ring⟩ (Nat.Coprime.coprime_dvd_left ⟨a₁, by ring⟩ hp)
