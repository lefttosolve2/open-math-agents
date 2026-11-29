import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2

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
      (F.image (fun p => (p + 1).factorization q)).card ≤ C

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
      (F.image (fun p => ordCompl[q] (p + 1))).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨D, hD⟩ ⟨E, hE⟩
  refine ⟨D * E, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hx hy hv t ht
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let B := S.filter (fun p => ¬ p ∣ 1 + q ^ n.factorization q ∧ q ∣ p + 1)
  let F := B.filter (fun p => p + 1 ∣ t + 1)
  let v := fun p : ℕ => (p + 1).factorization q
  let u := fun p : ℕ => ordCompl[q] (p + 1)
  have hd : (F.image v).card ≤ D := hD n q hn hs hr ha hq ho hk hx hy hv t ht
  have he : (F.image u).card ≤ E := hE n q hn hs hr ha hq ho hk hx hy hv t ht
  have cover : F ⊆ ((F.image v) ×ˢ (F.image u)).image
      (fun z => q ^ z.1 * z.2 - 1) := by
    intro p hp
    refine Finset.mem_image.mpr ⟨(v p, u p), Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem v hp, Finset.mem_image_of_mem u hp⟩, ?_⟩
    simpa [v, u] using congrArg (fun x : ℕ => x - 1)
      (Nat.ordProj_mul_ordCompl_eq_self (p + 1) q)
  calc
    F.card ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_image_le
    _ = _ := Finset.card_product _ _
    _ ≤ D * E := Nat.mul_le_mul hd he

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2
