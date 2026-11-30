import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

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
    let F := (1 + q ^ k).primeFactors.filter (fun p => q ∣ p + 1)
    (F.image (fun p => orderOf (q : ZMod p))).card ≤ C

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
    let F := (1 + q ^ k).primeFactors.filter (fun p => q ∣ p + 1)
    ∀ d ∈ F.image (fun p => orderOf (q : ZMod p)),
      ((F.filter (fun p => orderOf (q : ZMod p) = d)).image
        (fun p => (p + 1).factorization q)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hsq hf hv
  have h := hA n q hn hs hr ha hq ho hk hsq hf hv
  have t := hB n q hn hs hr ha hq ho hk hsq hf hv
  let F := (1 + q ^ n.factorization q).primeFactors.filter (fun p => q ∣ p + 1)
  let g := fun p : ℕ => orderOf (q : ZMod p)
  let v := fun p : ℕ => (p + 1).factorization q
  let J := F.image g
  let L := fun j => (F.filter (fun p => g p = j)).image v
  have sub : F.image v ⊆ J.biUnion L := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨g p, Finset.mem_image_of_mem g hp,
      Finset.mem_image_of_mem v (Finset.mem_filter.mpr ⟨hp, rfl⟩)⟩
  calc
    _ ≤ (J.biUnion L).card := Finset.card_le_card sub
    _ ≤ ∑ j ∈ J, (L j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ J, B := Finset.sum_le_sum t
    _ = J.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B h

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
