import OMAReductions.R_Erdos365_erdos_365_parts_ii_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R2_H2_R1.H1 := by
  intro n hn h₁ h₂
  obtain ⟨d, y, he, hd⟩ := Nat.sq_mul_squarefree (n * (n + 1))
  rw [mul_comm] at he
  refine ⟨d, y, hd, ?_, he.symm⟩
  have hy : y ≠ 0 := by
    intro h
    simp [h, hn.ne'] at he
  rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_dvd_iff hy]
  intro p hmem
  obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hmem
  have hpn := hpd.trans (dvd_mul_right d (y ^ 2))
  rw [he] at hpn
  have hs : p ^ 2 ∣ n * (n + 1) := by
    rcases hp.dvd_mul.mp hpn with h | h
    · exact dvd_mul_of_dvd_left (h₁ p (Nat.mem_primeFactors.mpr ⟨hp, h, hn.ne'⟩)) _
    · exact dvd_mul_of_dvd_right (h₂ p (Nat.mem_primeFactors.mpr ⟨hp, h, Nat.succ_ne_zero n⟩)) _
  obtain ⟨a, rfl⟩ := hpd
  rw [← he, pow_two p, mul_assoc] at hs
  have ha : ¬ p ∣ a := fun h =>
    Nat.squarefree_iff_prime_squarefree.mp hd p hp (mul_dvd_mul_left p h)
  have hpy := (hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hs)).resolve_left ha
  exact Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_of_dvd_pow hpy, hy⟩
