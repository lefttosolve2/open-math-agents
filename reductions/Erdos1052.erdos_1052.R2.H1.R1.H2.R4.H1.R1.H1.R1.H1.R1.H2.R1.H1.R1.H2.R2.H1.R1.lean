import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1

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
    ∀ t ∈ B,
      let F := B.filter (fun p => p + 1 ∣ t + 1)
      let V := F.image (fun p => (p + 1).factorization q)
      (V.image Nat.log2).card ≤ C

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
    ∀ t ∈ B,
      let F := B.filter (fun p => p + 1 ∣ t + 1)
      let V := F.image (fun p => (p + 1).factorization q)
      ∀ j : ℕ, (V.filter (fun e => e.log2 = j)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨D, hD⟩ ⟨E, hE⟩
  refine ⟨D * E, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hx hy hv t ht
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let B := S.filter (fun p => ¬ p ∣ 1 + q ^ n.factorization q ∧ q ∣ p + 1)
  let F := B.filter (fun p => p + 1 ∣ t + 1)
  let V := F.image (fun p => (p + 1).factorization q)
  let J := V.image Nat.log2
  let fiber := fun j : ℕ => V.filter (fun e => e.log2 = j)
  have hj : J.card ≤ D := hD n q hn hs hr ha hq ho hk hx hy hv t ht
  have hf : ∀ j, (fiber j).card ≤ E := hE n q hn hs hr ha hq ho hk hx hy hv t ht
  have cover : V ⊆ J.biUnion fiber := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨e.log2, Finset.mem_image_of_mem _ he,
      Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  calc
    V.card ≤ _ := Finset.card_le_card cover
    _ ≤ ∑ j ∈ J, (fiber j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ J, E := Finset.sum_le_sum fun j _ => hf j
    _ = J.card * E := by simp
    _ ≤ D * E := Nat.mul_le_mul_right E hj

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1
