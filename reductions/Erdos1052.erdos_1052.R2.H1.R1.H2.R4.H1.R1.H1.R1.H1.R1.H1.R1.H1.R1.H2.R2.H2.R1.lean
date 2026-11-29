import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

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
    ∀ d ∈ F.image (fun p => orderOf (q : ZMod p)), ∀ T : Finset ℕ,
      T ⊆ F.filter (fun p => orderOf (q : ZMod p) = d) →
      AntitoneOn (fun p : ℕ => (p + 1).factorization q) (T : Set ℕ) →
      (T.image (fun p => Nat.log2 ((p + 1).factorization q))).card ≤ C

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
    ∀ d ∈ F.image (fun p => orderOf (q : ZMod p)), ∀ T : Finset ℕ,
      T ⊆ F.filter (fun p => orderOf (q : ZMod p) = d) →
      AntitoneOn (fun p : ℕ => (p + 1).factorization q) (T : Set ℕ) →
      ∀ j : ℕ, (∀ p ∈ T, Nat.log2 ((p + 1).factorization q) = j) →
      (T.image (fun p : ℕ => (p + 1).factorization q)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hsq hf hv d hd T hT hm
  let v := fun p : ℕ => (p + 1).factorization q
  let J := T.image (fun p => Nat.log2 (v p))
  let U := fun j => T.filter (fun p => Nat.log2 (v p) = j)
  have hJ : J.card ≤ A := hA n q hn hs hr ha hq ho hk hsq hf hv d hd T hT hm
  have bound (j : ℕ) : ((U j).image v).card ≤ B := by
    have sub : U j ⊆ T := Finset.filter_subset _ _
    apply hB n q hn hs hr ha hq ho hk hsq hf hv d hd (U j) (fun p hp => hT (sub hp))
    · intro x hx y hy hxy
      exact hm (sub hx) (sub hy) hxy
    · exact fun p hp => (Finset.mem_filter.mp hp).2
  have cover : T.image v ⊆ J.biUnion (fun j => (U j).image v) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨Nat.log2 (v p), Finset.mem_image_of_mem _ hp,
      Finset.mem_image_of_mem v (Finset.mem_filter.mpr ⟨hp, rfl⟩)⟩
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ J, B := Finset.sum_le_sum (fun j _ => bound j)
    _ = J.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B hJ

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1
