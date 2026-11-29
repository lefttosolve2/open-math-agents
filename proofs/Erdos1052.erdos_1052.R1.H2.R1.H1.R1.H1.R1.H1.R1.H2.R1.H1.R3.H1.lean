import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3

/-!
`1 + 3^7 = 4 * 547`, and `3 ∣ 2^m + 1` for odd `m`. Writing `2^m + 1 = 3u` and pulling `547` out of the
product of the primes, the balance equation becomes `u * 4 * ∏ (p+1) = 2^(m+1) * 3^6 * ∏_{p ≠ 547} p`
after cancelling `3 * 547`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H1 := by
  intro P m hm h547 heq
  obtain ⟨u, hu⟩ : 3 ∣ 2 ^ m + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow 2 1 hm
    simpa using this
  have hE : ∏ p ∈ P, p = 547 * ∏ p ∈ P.erase 547, p :=
    (Finset.mul_prod_erase P (fun p => p) h547).symm
  rw [hu, hE] at heq
  refine ⟨4 * u, ?_⟩
  have h3 : (3 * 547) * (2 ^ (m + 1) * 3 ^ 6 * ∏ p ∈ P.erase 547, p)
      = (3 * 547) * ((∏ p ∈ P, (p + 1)) * (4 * u)) := by
    have e1 : (1 + 3 ^ 7 : ℕ) = 4 * 547 := by norm_num
    rw [e1] at heq
    ring_nf
    ring_nf at heq
    linarith
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h3
