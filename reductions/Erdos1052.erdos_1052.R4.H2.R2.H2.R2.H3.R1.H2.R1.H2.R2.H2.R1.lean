import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H2_R2

/-! Group prime squares by the exponent at which they first divide a term. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H2_R2_H2_R1

/-- Count the distinct first exponents represented at a single admissible exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    ∀ d ∈ (n.factorization q).divisors, Odd (n.factorization q / d) →
      ((Finset.range (d + 1)).filter (fun t => ∃ p ∈ n.primeFactors,
        p ≠ 2 ∧ 2 * d ∣ p - 1 ∧ p ^ 2 ∣ q ^ d + 1 ∧
        p ^ 2 ∣ q ^ t + 1 ∧ ∀ s < t, ¬ p ^ 2 ∣ q ^ s + 1)).card ≤ A

/-- Bound the odd prime squares first appearing in the sequence at exponent t. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    ∀ t ≤ n.factorization q,
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ q ^ t + 1 ∧
        ∀ s < t, ¬ p ^ 2 ∣ q ^ s + 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H2_R2.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨C, hC⟩
  refine ⟨A * C, fun n hn q hq d hd ho => ?_⟩
  let D := (Finset.range (d + 1)).filter (fun t => ∃ p ∈ n.primeFactors,
    p ≠ 2 ∧ 2 * d ∣ p - 1 ∧ p ^ 2 ∣ q ^ d + 1 ∧
    p ^ 2 ∣ q ^ t + 1 ∧ ∀ s < t, ¬ p ^ 2 ∣ q ^ s + 1)
  let F := fun t : ℕ => n.primeFactors.filter (fun p => p ≠ 2 ∧
    p ^ 2 ∣ q ^ t + 1 ∧ ∀ s < t, ¬ p ^ 2 ∣ q ^ s + 1)
  apply le_trans (Finset.card_le_card (t := D.biUnion F) ?_)
  · apply (Finset.card_biUnion_le_card_mul D F C ?_).trans
    · exact Nat.mul_le_mul_right C (hA n hn q hq d hd ho)
    · intro t ht
      have htd := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      exact hC n hn q hq t ((Nat.le_of_lt_succ htd).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1))
  · intro p hp
    obtain ⟨hpn, hp2, hcong, hsq⟩ := Finset.mem_filter.mp hp
    have hex : ∃ t : ℕ, p ^ 2 ∣ q ^ t + 1 := ⟨d, hsq⟩
    have hmin := Nat.find_spec hex
    have hfirst := fun s (hs : s < Nat.find hex) => Nat.find_min hex hs
    exact Finset.mem_biUnion.mpr ⟨Nat.find hex, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' hex hsq)),
        p, hpn, hp2, hcong, hsq, hmin, hfirst⟩,
      Finset.mem_filter.mpr ⟨hpn, hp2, hmin, hfirst⟩⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H2_R2_H2_R1
