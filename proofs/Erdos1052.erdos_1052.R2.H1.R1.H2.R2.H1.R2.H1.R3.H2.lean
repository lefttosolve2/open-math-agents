import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H1_R3

namespace OMA.S1052bulk

theorem three_dvd (p e : ℕ) (h3 : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  have h1 : p + 1 ∣ p ^ e + 1 ^ e := Odd.nat_add_dvd_pow_add_pow p 1 he
  have : (3 : ℕ) ∣ p + 1 := by omega
  have h2 := this.trans h1
  rw [one_pow, add_comm] at h2
  exact h2

end OMA.S1052bulk

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H1_R3.H2 := by
  intro P e
  have hne : ∏ p ∈ P, (1 + p ^ e p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => by positivity
  have h1 : 3 ^ (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ∣
      ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    exact OMA.S1052bulk.three_dvd p (e p) (Finset.mem_filter.1 hp).2.1 (Finset.mem_filter.1 hp).2.2
  have h2 := h1.trans
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ e p) (Finset.filter_subset _ P))
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne).1 h2
