import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H2.R1.H1
-- Credit: @dogaozden
-- If an odd prime r of S divided 1+p and 1+q for two distinct p, q in S, then r*r would divide
-- the right side 2*b*prod S, where r occurs exactly once (r does not divide 2, b or the other primes).

theorem ocC1052_h1 : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro b u S hb hS hprod r hr hr2
  rw [Finset.card_le_one]
  intro p hp q hq
  by_contra hpq
  simp only [Finset.mem_filter] at hp hq
  have hrp : r.Prime := (hS r hr).1
  have hrb : ¬ r ∣ b := (hS r hr).2
  have h1 : (1 + p) * (1 + q) ∣ ∏ x ∈ S, (1 + x) := by
    have hq' : q ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq, hq.1⟩
    rw [← Finset.mul_prod_erase S (fun x => 1 + x) hp.1,
      ← Finset.mul_prod_erase (S.erase p) (fun x => 1 + x) hq']
    exact mul_dvd_mul_left _ (dvd_mul_right _ _)
  have h2 : r * r ∣ 2 * b * ∏ x ∈ S, x := by
    rw [← hprod]
    exact Dvd.dvd.mul_left (dvd_trans (mul_dvd_mul hp.2 hq.2) h1) u
  rw [← Finset.mul_prod_erase S (fun x => x) hr] at h2
  have h3 : r ∣ 2 * b * ∏ x ∈ S.erase r, x := by
    have e : 2 * b * (r * ∏ x ∈ S.erase r, x) = r * (2 * b * ∏ x ∈ S.erase r, x) := by ring
    rw [e] at h2
    exact (mul_dvd_mul_iff_left hrp.ne_zero).mp h2
  rcases (Nat.Prime.dvd_mul hrp).mp h3 with h4 | h4
  · rcases (Nat.Prime.dvd_mul hrp).mp h4 with h5 | h5
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h5)
    · exact hrb h5
  · obtain ⟨x, hx, hrx⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).mp h4
    have hxS := Finset.mem_erase.mp hx
    exact hxS.1 ((Nat.prime_dvd_prime_iff_eq hrp (hS x hxS.2).1).mp hrx).symm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1.H1 := ocC1052_h1
