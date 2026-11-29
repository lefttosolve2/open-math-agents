import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R2_H1_R1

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
    (F.image (fun p => (p + 1).factorization 2)).card ≤ C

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
    k ≤ (2 ^ a + 1).factorization q +
      (∑ p ∈ S.filter (fun p => p ∣ 1 + q ^ k), (p + 1).factorization q) + C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R2.H1 := by
  rintro ⟨D, hD⟩ ⟨C, hC⟩
  refine ⟨D + C, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq hodd hk hsq hf hv
  have hlevels := hD n q hn hs hr ha hq hodd hk hsq hf hv
  have hbudget := hC n q hn hs hr ha hq hodd hk hsq hf hv
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let m := 1 + q ^ n.factorization q
  let U := S.filter (fun p => ¬ p ∣ m)
  let B := U.filter (fun p => q ∣ p + 1)
  let F := m.primeFactors.filter (fun p => q ∣ p + 1)
  let v := fun p : ℕ => (p + 1).factorization 2
  let w := fun p : ℕ => (p + 1).factorization q
  have hsplit := S.sum_filter_add_sum_filter_not (fun p => p ∣ m) w
  change (2 ^ n.factorization 2 + 1).factorization q + ∑ p ∈ S, w p = _ at hv
  change _ ≤ (2 ^ n.factorization 2 + 1).factorization q +
    (∑ p ∈ S.filter (fun p => p ∣ m), w p) + C at hbudget
  have hu : ∑ p ∈ U, w p ≤ C := by
    dsimp only [U]
    omega
  have hb : B.card ≤ C := calc
    B.card = ∑ _p ∈ B, 1 := by simp
    _ ≤ ∑ p ∈ B, w p := Finset.sum_le_sum fun p hp =>
      hq.factorization_pos_of_dvd (Nat.succ_ne_zero p) (Finset.mem_filter.mp hp).2
    _ ≤ ∑ p ∈ U, w p := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (by intros; exact Nat.zero_le _)
    _ ≤ C := hu
  have hsub : (S.filter (fun p => q ∣ p + 1)).image v ⊆ F.image v ∪ B.image v := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hpS, hqp⟩ := Finset.mem_filter.mp hp
    by_cases hd : p ∣ m
    · have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
      have hm : m ≠ 0 := by dsimp [m]; omega
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem v
        (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hd, hm⟩, hqp⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem v
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpS, hd⟩, hqp⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hlevels (Finset.card_image_le.trans hb)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R2_H1_R1
