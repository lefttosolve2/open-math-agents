import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H2.R1
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro b u S _hb0 hS hbal r hrS hr2
  have hrp : r.Prime := (hS r hrS).1
  have hrnb : ¬ r ∣ b := (hS r hrS).2
  by_contra hgt
  have h1lt : 1 < (S.filter (fun p => r ∣ 1 + p)).card := by omega
  obtain ⟨p1, hp1, p2, hp2, hne⟩ := Finset.one_lt_card.mp h1lt
  obtain ⟨hp1S, hr1⟩ := Finset.mem_filter.mp hp1
  obtain ⟨hp2S, hr2d⟩ := Finset.mem_filter.mp hp2
  have hsub : ({p1, p2} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hp1S
    · exact Finset.mem_singleton.mp hx2 ▸ hp2S
  have hprod_dvd : (1 + p1) * (1 + p2) ∣ ∏ p ∈ S, (1 + p) := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p) hsub
    rwa [Finset.prod_pair hne] at h
  have hrr : r * r ∣ (2 * b) * ∏ p ∈ S, p := by
    rw [← hbal]
    exact (mul_dvd_mul hr1 hr2d).trans (hprod_dvd.trans (dvd_mul_left _ u))
  rw [← Finset.mul_prod_erase S (fun p => p) hrS] at hrr
  have hrr' : r * r ∣ r * ((2 * b) * ∏ p ∈ S.erase r, p) := by
    simpa only [mul_left_comm, mul_assoc] using hrr
  have hrdvd : r ∣ (2 * b) * ∏ p ∈ S.erase r, p :=
    (mul_dvd_mul_iff_left hrp.ne_zero).mp hrr'
  rcases hrp.dvd_mul.mp hrdvd with h2b | hprod
  · rcases hrp.dvd_mul.mp h2b with h2 | hb
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h2)
    · exact hrnb hb
  · obtain ⟨q, hq, hrq⟩ := (hrp.prime.dvd_finsetProd_iff _).mp hprod
    obtain ⟨hqr, hqS⟩ := Finset.mem_erase.mp hq
    exact hqr ((Nat.prime_dvd_prime_iff_eq hrp (hS q hqS).1).mp hrq).symm
