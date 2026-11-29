import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1

/-! Exceptional edges in chains of simple odd prime factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H2_R1

/-- Count vertices congruent to three modulo four along an admissible prime chain. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ l : List ℕ, (∀ p ∈ l, p ∈ S) →
      l.IsChain (fun p q => q < p ∧ q ∣ p + 1) → (∀ p ∈ l, p % 3 ≠ 2) →
      (l.filter (fun p => p % 4 = 3)).length ≤ D

/-- Count vertices whose half-successor is odd and composite along an admissible prime chain. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ l : List ℕ, (∀ p ∈ l, p ∈ S) →
      l.IsChain (fun p q => q < p ∧ q ∣ p + 1) → (∀ p ∈ l, p % 3 ≠ 2) →
      (l.filter (fun p => p % 4 = 1 ∧ ¬ Nat.Prime ((p + 1) / 2))).length ≤ D

/-- Charge each exceptional edge to its source, using primality of both endpoints. -/
def H3 : Prop :=
  ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p ∧ p ≠ 2) →
    l.IsChain (fun p q => q ∣ p + 1) →
    ((l.zip l.tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length ≤
      (l.filter (fun p => p % 4 = 3)).length +
        (l.filter (fun p => p % 4 = 1 ∧ ¬ Nat.Prime ((p + 1) / 2))).length

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩ charge
  refine ⟨A + B, ?_⟩
  intro n S hn hp hsum hm l hs hc hres
  apply le_trans (charge l ?_ (hc.imp (by intros a b h; exact h.2)))
  · exact Nat.add_le_add (ha n hn hp hsum hm l hs hc hres) (hb n hn hp hsum hm l hs hc hres)
  · intro p hpl
    have h := Finset.mem_filter.mp (hs p hpl)
    exact ⟨Nat.prime_of_mem_primeFactors h.1, h.2.1⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H2_R1
