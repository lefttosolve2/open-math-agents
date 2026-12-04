import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Lifting the exponent after extracting its full q-part.
def H1 : Prop :=
  ∀ r e q : ℕ, 0 < e → q.Prime → q ≠ 2 → q ∣ r ^ e + 1 →
    (r ^ e + 1).factorization q =
      (r ^ (e / q ^ e.factorization q) + 1).factorization q + e.factorization q

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    (n.primeFactors.filter (fun q => q ≠ p ∧ q ≠ 2 ∧
      ∃ r ∈ n.primeFactors, q ∣ r ^ n.factorization r + 1 ∧
        B < (n.factorization r).factorization q)).card ≤ B

def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    (n.primeFactors.filter (fun q => q ≠ p ∧ q ≠ 2 ∧
      ∃ r ∈ n.primeFactors, B < (r ^ (n.factorization r / q ^ (n.factorization r).factorization q) + 1).factorization q)).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro lift
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A + B, ?_⟩
  intro n hn hc p hp ho hm he
  specialize ha n hn hc p hp ho hm (by omega)
  specialize hb n hn hc p hp ho hm (by omega)
  apply le_trans _ (Nat.add_le_add ha hb)
  apply le_trans _ (Finset.card_union_le ..)
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq, hqp, htwo, hpeak⟩ := Finset.mem_filter.mp hq
  obtain ⟨r, hr, hlarge⟩ := Finset.lt_sup_iff.mp hpeak
  have hdiv : q ∣ r ^ n.factorization r + 1 := by
    by_contra h
    simp [Nat.factorization_eq_zero_of_not_dvd h] at hlarge
  have hid := lift r (n.factorization r) q (Nat.pos_of_ne_zero (by
    exact Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hr))) (Nat.prime_of_mem_primeFactors hq) htwo hdiv
  by_cases h : A < (n.factorization r).factorization q
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hqp, htwo, r, hr, hdiv, h⟩)
  · apply Finset.mem_union_right _
    exact Finset.mem_filter.mpr ⟨hq, hqp, htwo, r, hr, by omega⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
