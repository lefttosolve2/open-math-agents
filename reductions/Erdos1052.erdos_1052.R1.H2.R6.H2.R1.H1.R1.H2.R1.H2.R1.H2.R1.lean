import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r q p : ℕ, r.Prime → r ≠ 2 → q.Prime → q ≠ 2 → p.Prime →
    2 * q ∣ p - 1 → r ^ q ∣ n → q ^ 2 * p ∣ n →
    ∃ S : Finset ℕ, S ⊆ n.primeFactors ∧ S.card ≤ K ∧
      ∀ t ∈ n.primeFactors, ∀ x ∈ n.primeFactors, ∀ y ∈ n.primeFactors,
        x ≠ y → t ∣ Nat.gcd (1 + x ^ n.factorization x) (1 + y ^ n.factorization y) →
        ∃ z ∈ S, t ∣ 1 + z ^ n.factorization z

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r q p : ℕ, r.Prime → r ≠ 2 → q.Prime → q ≠ 2 → p.Prime →
    2 * q ∣ p - 1 → r ^ q ∣ n → q ^ 2 * p ∣ n →
    ∀ z ∈ n.primeFactors,
      (n.primeFactors.filter (fun t => t ∣ 1 + z ^ n.factorization z ∧
        ∃ y ∈ n.primeFactors, y ≠ z ∧ t ∣ 1 + y ^ n.factorization y)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n hn hc r q p hr hr2 hq hq2 hp hm hd he
  obtain ⟨S, hS, hcard, hcover⟩ := hA n hn hc r q p hr hr2 hq hq2 hp hm hd he
  specialize hB n hn hc r q p hr hr2 hq hq2 hp hm hd he
  let F := fun z : ℕ => n.primeFactors.filter (fun t => t ∣ 1 + z ^ n.factorization z ∧
    ∃ y ∈ n.primeFactors, y ≠ z ∧ t ∣ 1 + y ^ n.factorization y)
  apply le_trans _ (Nat.mul_le_mul_right B hcard)
  apply le_trans _ (Finset.card_biUnion_le_card_mul S F B (fun z hz => hB z (hS hz)))
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ht, x, hx, y, hy, hxy, hdvd⟩ := Finset.mem_filter.mp ht
  obtain ⟨z, hz, htz⟩ := hcover t ht x hx y hy hxy hdvd
  refine Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨ht, htz, ?_⟩⟩
  by_cases h : x = z
  · exact ⟨y, hy, h ▸ Ne.symm hxy, hdvd.trans (Nat.gcd_dvd_right _ _)⟩
  · exact ⟨x, hx, h, hdvd.trans (Nat.gcd_dvd_left _ _)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
