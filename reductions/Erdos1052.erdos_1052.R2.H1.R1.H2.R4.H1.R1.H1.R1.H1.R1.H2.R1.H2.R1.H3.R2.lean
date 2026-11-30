import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2

-- The prime and its multiplicity cannot grow arbitrarily large together.
def H1 : Prop :=
  ∃ D : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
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
      min q ((p + 1).factorization q) ≤ D

-- At a fixed prime the multiplicities on the eligible edges are bounded.
def H2 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
      (p + 1).factorization q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  classical
  rintro ⟨D, hD⟩ hlocal
  choose B hB using hlocal
  let Q := Finset.range (D + 1)
  refine ⟨max D (Q.sup B), ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hx hy hv t ht p hp hm hd u hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hb : (p + 1).factorization q ≤ max D (Q.sup B) := by
    have hmin := hD n q hn hs hr ha hq ho hk hx hy hv t ht p hp hm hd u hu
    rcases min_le_iff.mp hmin with h | h
    · have hmem : q ∈ Q := Finset.mem_range.mpr (Nat.lt_succ_of_le h)
      exact (hB q n hn hs hr ha hq ho hk hx hy hv t ht p hp hm hd u hu).trans
        ((Finset.le_sup hmem).trans (le_max_right _ _))
    · exact h.trans (le_max_left _ _)
  rw [hu, ← Nat.mul_succ, Nat.factorization_mul hu0 (Nat.succ_ne_zero p),
    Finsupp.add_apply]
  exact Nat.add_le_add_left hb _

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2
