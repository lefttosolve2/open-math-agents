import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1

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
    B.card ≤ C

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
    ∀ p ∈ B, (p + 1).factorization q ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨D, hd⟩ ⟨E, he⟩
  refine ⟨D * E, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hx hy hv
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let m := 1 + q ^ n.factorization q
  let U := S.filter (fun p => ¬ p ∣ m)
  let B := S.filter (fun p => ¬ p ∣ m ∧ q ∣ p + 1)
  let w := fun p : ℕ => (p + 1).factorization q
  have hc : B.card ≤ D := hd n q hn hs hr ha hq ho hk hx hy hv
  have hw : ∀ p ∈ B, w p ≤ E := he n q hn hs hr ha hq ho hk hx hy hv
  have sub : B ⊆ U := fun p hp => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  have eqs : ∑ p ∈ B, w p = ∑ p ∈ U, w p := by
    apply Finset.sum_subset sub
    intro p hp hpb
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact hpb (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2, h⟩)
  have bound : ∑ p ∈ U, w p ≤ D * E := calc
    _ = ∑ p ∈ B, w p := eqs.symm
    _ ≤ ∑ _p ∈ B, E := Finset.sum_le_sum hw
    _ = B.card * E := by simp
    _ ≤ _ := Nat.mul_le_mul_right E hc
  have split := S.sum_filter_add_sum_filter_not (fun p => p ∣ m) w
  change _ + ∑ p ∈ S, w p = _ at hv
  change _ ≤ (2 ^ n.factorization 2 + 1).factorization q +
    (∑ p ∈ S.filter (fun p => p ∣ m), w p) + D * E
  dsimp only [U] at bound
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1
