import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H1.R1.H1.R1
-- Credit: @brunopjacob

/-! The prime `t` divides `1 + p`, one factor of the product of the `1 + s`, hence the left side,
hence `(2 * b) * ∏ s`. A prime dividing a product divides a factor: either `2 * b`, or one of
the primes `s ∈ S`, and then it is equal to it. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro u b S p t hS heq hp ht htp
  have h1 : t ∣ ∏ s ∈ S, (1 + s) := htp.trans (Finset.dvd_prod_of_mem (fun s => 1 + s) hp)
  have h2 : t ∣ (2 * b) * ∏ s ∈ S, s := by
    rw [← heq]
    exact Dvd.dvd.mul_left h1 u
  rcases (Nat.Prime.dvd_mul ht).mp h2 with h | h
  · exact Or.inl h
  · right
    obtain ⟨s, hs, hts⟩ := (Prime.dvd_finset_prod_iff ht.prime _).mp h
    rw [(Nat.prime_dvd_prime_iff_eq ht (hS s hs)).mp hts]
    exact hs
