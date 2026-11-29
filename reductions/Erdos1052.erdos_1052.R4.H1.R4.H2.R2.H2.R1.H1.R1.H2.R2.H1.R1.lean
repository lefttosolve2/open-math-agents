import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H2_R2_H1_R1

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
      ((l.zip l.tail).filter (fun e : ℕ × ℕ => 8 * e.2 ∣ e.1 + 1)).length ≤ D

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
      ((l.zip l.tail).filter (fun e : ℕ × ℕ => ∃ r ∈ ((e.1 + 1) / (4 * e.2)).primeFactors, r % 6 = 5 ∧ 4 * e.2 ∣ e.1 + 1)).length ≤ D

/-- Away from the last vertex, a marked source has multiplier divisible by four.
After division by four its residue modulo three is two, so it is even or has
a prime factor congruent to five modulo six. -/
def H3 : Prop :=
  ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p ∧ p ≠ 2 ∧ p % 3 ≠ 2) →
    l.IsChain (fun p q => q < p ∧ q ∣ p + 1) →
    (l.filter (fun p => p % 4 = 3)).length ≤
      ((l.zip l.tail).filter (fun e : ℕ × ℕ => 8 * e.2 ∣ e.1 + 1)).length +
      ((l.zip l.tail).filter (fun e : ℕ × ℕ => ∃ r ∈ ((e.1 + 1) / (4 * e.2)).primeFactors, r % 6 = 5 ∧ 4 * e.2 ∣ e.1 + 1)).length + 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩ charge
  refine ⟨A + B + 1, ?_⟩
  intro n S hn hp hsum hm l hs hc hres
  apply le_trans (charge l ?_ hc)
  · exact Nat.add_le_add_right (Nat.add_le_add (ha n hn hp hsum hm l hs hc hres)
      (hb n hn hp hsum hm l hs hc hres)) 1
  · intro p hpl
    have h := Finset.mem_filter.mp (hs p hpl)
    exact ⟨Nat.prime_of_mem_primeFactors h.1, h.2.1, hres p hpl⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H2_R2_H1_R1
