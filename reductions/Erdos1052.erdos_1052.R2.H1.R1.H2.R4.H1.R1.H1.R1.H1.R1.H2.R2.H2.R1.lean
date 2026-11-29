import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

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
    ∀ p ∈ S, ¬ p ∣ 1 + q ^ k →
      p ∣ 2 ^ a + 1 ∨ ∃ t ∈ S, p ∣ t + 1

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
    ∀ p ∈ S, ¬ p ∣ 1 + q ^ k → q ∣ p + 1 →
      ∀ u : ℕ, 2 ^ a + 1 = u * p →
      (2 ^ a + 1 + u).factorization q ≤ u.factorization q + C

def H3 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    ∀ t ∈ S, ∀ p ∈ S, ¬ p ∣ 1 + q ^ k → q ∣ p + 1 →
      ∀ u : ℕ, t + 1 = u * p →
      (t + 1 + u).factorization q ≤ u.factorization q + C

lemma cancelWeight {m u p q C : ℕ} (hm : 0 < m) (he : m = u * p)
    (hb : (m + u).factorization q ≤ u.factorization q + C) :
    (p + 1).factorization q ≤ C := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp_all
  rw [he, ← Nat.mul_succ, Nat.factorization_mul hu (Nat.succ_ne_zero p),
    Finsupp.add_apply] at hb
  exact Nat.le_of_add_le_add_left hb

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R2.H2 := by
  rintro src ⟨A, root⟩ ⟨D, edge⟩
  refine ⟨max A D, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hx hy hv p hp
  obtain ⟨hpS, hm, hd⟩ := Finset.mem_filter.mp hp
  rcases src n q hn hs hr ha hq ho hk hx hy hv p hpS hm with h | ⟨t, ht, h⟩
  · obtain ⟨u, hu⟩ := h
    rw [Nat.mul_comm] at hu
    exact (cancelWeight (Nat.succ_pos _) hu
      (root n q hn hs hr ha hq ho hk hx hy hv p hpS hm hd u hu)).trans (le_max_left _ _)
  · obtain ⟨u, hu⟩ := h
    rw [Nat.mul_comm] at hu
    exact (cancelWeight (Nat.succ_pos _) hu
      (edge n q hn hs hr ha hq ho hk hx hy hv t ht p hpS hm hd u hu)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1
