import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2_H1_R1

-- Credit: @NathanNT
open Finset OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2_H1_R1.H1 := by
  intro n p hn hp hp8
  let S := n.primeFactors.filter fun q => n.factorization q % 2 = 1 ∧ p ∣ q + 1
  have hc : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)).symm
  have term (q : ℕ) (hq : q ∈ S) : 2 * p ∣ 1 + q ^ n.factorization q := by
    obtain ⟨hm, he, hd⟩ := mem_filter.mp hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      have := Nat.le_of_dvd (by decide : 0 < 2 + 1) hd
      omega
    have oddq := (Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hq2
    have htwo : 2 ∣ q + 1 := by
      obtain ⟨a, ha⟩ := oddq
      exact ⟨a + 1, by omega⟩
    have ho := Nat.odd_iff.mpr he
    apply (hc.mul_dvd_of_dvd_of_dvd htwo hd).trans
    rw [add_comm 1]
    simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow q 1
  obtain ⟨pos, balance⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod pos.ne'] at balance
  calc
    _ = ∏ _q ∈ S, (2 * p) := by rw [prod_const]
    _ ∣ ∏ q ∈ S, (1 + q ^ n.factorization q) := prod_dvd_prod_of_dvd _ _ term
    _ ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
      prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
    _ = 2 * n := balance
