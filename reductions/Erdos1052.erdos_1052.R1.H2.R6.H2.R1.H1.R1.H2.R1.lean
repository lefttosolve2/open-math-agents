import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r q p : ℕ, r.Prime → r ≠ 2 → q.Prime → q ≠ 2 → p.Prime →
    2 * q ∣ p - 1 → r ^ q ∣ n → q ^ 2 * p ∣ n →
    (n.primeFactors.filter (fun t => n.factorization t = 1)).card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r q p : ℕ, r.Prime → r ≠ 2 → q.Prime → q ≠ 2 → p.Prime →
    2 * q ∣ p - 1 → r ^ q ∣ n → q ^ 2 * p ∣ n →
    (n.primeFactors.filter (fun t => n.factorization t ≠ 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1.H2 := by
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  let S := ⋃ k ∈ Set.Iic (K + L), {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have hS : S.Finite := (Set.finite_Iic _).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hS.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hc r q p hr hr2 hq hq2 hp hm hd he
  have h₁ := hK n hn hc r q p hr hr2 hq hq2 hp hm hd he
  have h₂ := hL n hn hc r q p hr hr2 hq hq2 hp hm hd he
  have hcard := Finset.card_filter_add_card_filter_not
    (s := n.primeFactors) (fun t => n.factorization t = 1)
  apply hA
  exact ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr (hcard ▸ Nat.add_le_add h₁ h₂)) ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1
