import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2_H2_R1

-- Bound the number of prime powers supplying any one odd prime.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    K < n.factorization 2 → ∀ p : ℕ, p.Prime → p ≠ 2 →
      (n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)).card ≤ K

-- Bound the multiplicity supplied by a single prime power.
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    L < n.factorization 2 → ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      (1 + q ^ n.factorization q).factorization p ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2.H2 := by
  classical
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  refine ⟨max (max K L + 2) (K * L), ?_⟩
  intro n hn hfour p hp hodd
  by_cases hsmall : n.factorization 2 ≤ max K L
  · exact (min_le_right _ _).trans ((Nat.add_le_add_right hsmall 2).trans (le_max_left _ _))
  have hc := hK n hn hfour (by omega) p hp hodd
  have hm := hL n hn hfour (by omega) p hp hodd
  obtain ⟨hnpos, hprod⟩ := R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hprod
  have hsum := congrArg (fun m : ℕ => m.factorization p) hprod
  change (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization p = (2 * n).factorization p at hsum
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hnpos.ne', Finsupp.add_apply] at hsum
  let S := n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)
  have hfilter : (∑ q ∈ S, (1 + q ^ n.factorization q).factorization p) =
      ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hmiss
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hd => hmiss (Finset.mem_filter.mpr ⟨hq, hd⟩)
  have htotal : (∑ q ∈ S, (1 + q ^ n.factorization q).factorization p) ≤ S.card * L := by
    calc
      _ ≤ ∑ _q ∈ S, L := Finset.sum_le_sum fun q hq => hm q (Finset.mem_filter.mp hq).1
      _ = _ := by simp
  have hbound := htotal.trans (Nat.mul_le_mul_right L hc)
  rw [hfilter, hsum] at hbound
  exact (min_le_left _ _).trans ((by omega : n.factorization p ≤ K * L).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2_H2_R1
