import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1

/-! Group exceptional square divisors by the least exponent witnessing their occurrence. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1

/-- Bound the number of divisors attained as the first qualifying exponent of a prime. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    let e := n.factorization q
    let W := fun p d : ℕ => d ∈ e.divisors ∧ Odd (e / d) ∧
      2 * d ∣ p - 1 ∧ p ^ 2 ∣ q ^ d + 1
    (e.divisors.filter (fun d => ∃ p ∈ n.primeFactors, p ≠ 2 ∧ W p d ∧
      ∀ t < d, ¬ W p t)).card ≤ A

/-- Bound the number of exceptional square factors at one admissible exponent. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    ∀ d ∈ (n.factorization q).divisors, Odd (n.factorization q / d) →
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 * d ∣ p - 1 ∧
        p ^ 2 ∣ q ^ d + 1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n hn q hq => ?_⟩
  let e := n.factorization q
  let W := fun p d : ℕ => d ∈ e.divisors ∧ Odd (e / d) ∧
    2 * d ∣ p - 1 ∧ p ^ 2 ∣ q ^ d + 1
  let D := e.divisors.filter (fun d => ∃ p ∈ n.primeFactors, p ≠ 2 ∧ W p d ∧
    ∀ t < d, ¬ W p t)
  let F := fun d : ℕ => n.primeFactors.filter (fun p => p ≠ 2 ∧
    2 * d ∣ p - 1 ∧ p ^ 2 ∣ q ^ d + 1)
  apply le_trans (Finset.card_le_card (t := D.biUnion F) ?_)
  · exact (Finset.card_biUnion_le_card_mul D F B (by
      intro d hd
      obtain ⟨hd', p, _, _, hw, _⟩ := Finset.mem_filter.mp hd
      exact hB n hn q hq d hd' hw.2.1)).trans
        (Nat.mul_le_mul_right B (hA n hn q hq))
  · intro p hp
    obtain ⟨hpn, hp2, hex⟩ := Finset.mem_filter.mp hp
    have h : ∃ d, W p d := hex
    have hw := Nat.find_spec h
    exact Finset.mem_biUnion.mpr ⟨Nat.find h,
      Finset.mem_filter.mpr ⟨hw.1, p, hpn, hp2, hw, fun _ ht => Nat.find_min h ht⟩,
      Finset.mem_filter.mpr ⟨hpn, hp2, hw.2.2⟩⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1
