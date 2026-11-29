import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R2

/-- Bound the Fermat indices for square divisors supplied by a single component. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n p j : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    p.Prime → p ^ 2 ∣ 2 ^ (2 ^ j) + 1 →
    (∃ q ∈ n.primeFactors, p ^ 2 ∣ 1 + q ^ n.factorization q) → j ≤ A

/-- Bound the Fermat indices for common divisors of two distinct shifted components. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n p j : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    p.Prime → p ^ 2 ∣ 2 ^ (2 ^ j) + 1 →
    (∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, q ≠ r ∧
      p ∣ 1 + q ^ n.factorization q ∧ p ∣ 1 + r ^ n.factorization r) → j ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨Finset.Iic (2 ^ (2 ^ max A B) + 1), ?_⟩
  rintro n p hn hc hp hd _ ⟨j, hj⟩
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  have hdn : p ^ 2 ∣ n := hd.trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd)
  have hs : p ^ 2 ∣ ∏ q ∈ n.primeFactors, f q := by
    rw [show (∏ q ∈ n.primeFactors, f q) = 2 * n from hprod]
    exact dvd_mul_of_dvd_right hdn 2
  have hpp : p ∣ p ^ 2 := by simp [pow_two]
  obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp (hpp.trans hs)
  let R := ∏ r ∈ n.primeFactors.erase q, f r
  have heq : f q * R = ∏ r ∈ n.primeFactors, f r := Finset.mul_prod_erase _ _ hq
  have hbound : j ≤ max A B := by
    by_cases hr : p ∣ R
    · obtain ⟨r, hrem, hdr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hr
      obtain ⟨hne, hrn⟩ := Finset.mem_erase.mp hrem
      exact (hB n p j hn hc hp hj ⟨q, hq, r, hrn, hne.symm, hdq, hdr⟩).trans (le_max_right _ _)
    · have hcop := (hp.coprime_iff_not_dvd.mpr hr).pow_left 2
      exact (hA n p j hn hc hp hj ⟨q, hq, hcop.dvd_of_dvd_mul_right (heq ▸ hs)⟩).trans
        (le_max_left _ _)
  exact Finset.mem_Iic.mpr ((Nat.le_of_dvd (by positivity) (hpp.trans hj)).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) hbound)) 1))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H3_R1
