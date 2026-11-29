import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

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
    let J := F.image (fun p => orderOf (q : ZMod p))
    (J.filter (fun d => ∀ e ∈ J, d ∣ e → e ≤ d)).card ≤ C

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
    let J := F.image (fun p => orderOf (q : ZMod p))
    ∀ e ∈ J, (J.filter (fun d => d ∣ e)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hsq hf hv
  let F := (1 + q ^ n.factorization q).primeFactors.filter (fun p => q ∣ p + 1)
  let J := F.image (fun p => orderOf (q : ZMod p))
  let M := J.filter (fun d => ∀ e ∈ J, d ∣ e → e ≤ d)
  let D := fun e : ℕ => J.filter (fun d => d ∣ e)
  have hM : M.card ≤ A := hA n q hn hs hr ha hq ho hk hsq hf hv
  have hD : ∀ e ∈ J, (D e).card ≤ B := hB n q hn hs hr ha hq ho hk hsq hf hv
  have cover : J ⊆ M.biUnion D := by
    intro d hd
    let T := J.filter (fun e => d ∣ e)
    have hdT : d ∈ T := Finset.mem_filter.mpr ⟨hd, dvd_refl d⟩
    obtain ⟨e, he, hmax⟩ := Finset.exists_max_image T id ⟨d, hdT⟩
    obtain ⟨heJ, hde⟩ := Finset.mem_filter.mp he
    have heM : e ∈ M := by
      apply Finset.mem_filter.mpr
      refine ⟨heJ, ?_⟩
      intro x hx hex
      exact hmax x (Finset.mem_filter.mpr ⟨hx, dvd_trans hde hex⟩)
    exact Finset.mem_biUnion.mpr ⟨e, heM, Finset.mem_filter.mpr ⟨hd, hde⟩⟩
  calc
    J.card ≤ (M.biUnion D).card := Finset.card_le_card cover
    _ ≤ ∑ e ∈ M, (D e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ M, B := Finset.sum_le_sum fun e he => hD e (Finset.mem_filter.mp he).1
    _ = M.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B hM

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
