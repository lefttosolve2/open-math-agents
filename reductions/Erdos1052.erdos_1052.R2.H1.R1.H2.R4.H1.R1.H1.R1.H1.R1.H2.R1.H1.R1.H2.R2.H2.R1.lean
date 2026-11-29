import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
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
      ∀ p ∈ F, p ≠ t → ordCompl[q] (p + 1) = 2 ^ (p + 1).factorization 2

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
      ((F.erase t).image (fun p => (p + 1).factorization 2)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2.H2 := by
  rintro h ⟨C, hC⟩
  refine ⟨C + 1, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hx hy hv t ht
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let B := S.filter (fun p => ¬ p ∣ 1 + q ^ n.factorization q ∧ q ∣ p + 1)
  let F := B.filter (fun p => p + 1 ∣ t + 1)
  let u := fun p : ℕ => ordCompl[q] (p + 1)
  let v := fun p : ℕ => (p + 1).factorization 2
  let A := (F.erase t).image v
  have bound : A.card ≤ C := hC n q hn hs hr ha hq ho hk hx hy hv t ht
  have cover : F.image u ⊆ insert (u t) (A.image (fun e => 2 ^ e)) := by
    intro x hx'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx'
    by_cases he : p = t
    · simp [he]
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨v p, Finset.mem_image_of_mem v (Finset.mem_erase.mpr ⟨he, hp⟩), ?_⟩
    exact (h n q hn hs hr ha hq ho hk hx hy hv t ht p hp he).symm
  exact (Finset.card_le_card cover).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans bound) 1))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H2_R1
