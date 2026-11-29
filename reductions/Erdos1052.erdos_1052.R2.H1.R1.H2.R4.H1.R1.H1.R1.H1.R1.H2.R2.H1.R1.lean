import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    let B := S.filter (fun p => ¬ p ∣ 1 + q ^ k ∧ q ∣ p + 1)
    ∃ T ⊆ B, T.card ≤ C ∧ ∀ p ∈ B, ∃ t ∈ T, p + 1 ∣ t + 1

def H2 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    let B := S.filter (fun p => ¬ p ∣ 1 + q ^ k ∧ q ∣ p + 1)
    ∀ t ∈ B, (B.filter (fun p => p + 1 ∣ t + 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨D, hD⟩ ⟨E, hE⟩
  refine ⟨D * E, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hx hy hv
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let B := S.filter (fun p => ¬ p ∣ 1 + q ^ n.factorization q ∧ q ∣ p + 1)
  let F := fun t : ℕ => B.filter (fun p => p + 1 ∣ t + 1)
  obtain ⟨T, hTB, hcard, hcover⟩ := hD n q hn hs hr ha hq ho hk hx hy hv
  have hsub : B ⊆ T.biUnion F := by
    intro p hp
    obtain ⟨t, ht, hd⟩ := hcover p hp
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hp, hd⟩⟩
  calc
    B.card ≤ (T.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ T, (F t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, E := Finset.sum_le_sum fun t ht =>
      hE n q hn hs hr ha hq ho hk hx hy hv t (hTB ht)
    _ = T.card * E := by simp
    _ ≤ D * E := Nat.mul_le_mul_right E hcard

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1
