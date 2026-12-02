import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ D : ℕ, ∃ T : Finset ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    ∀ p ∈ S, ¬ p ∣ 1 + q ^ k → q ∣ p + 1 → p ∣ 2 ^ a + 1 →
      D < (p + 1).factorization q → q ∈ T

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
    ∀ p ∈ S, ¬ p ∣ 1 + q ^ k → q ∣ p + 1 → p ∣ 2 ^ a + 1 →
      ¬ q ^ (B + 1) ∣ p + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨D, T, support⟩ localBound
  classical
  choose B bound using localBound
  refine ⟨max D (T.sup B), ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hx hy hv p hp hm hd u he
  have hdiv : p ∣ 2 ^ n.factorization 2 + 1 := ⟨u, he.trans (Nat.mul_comm u p)⟩
  have hu : u ≠ 0 := by
    rintro rfl
    simp at he
  have weight : (p + 1).factorization q ≤ max D (T.sup B) := by
    by_cases small : (p + 1).factorization q ≤ D
    · exact small.trans (le_max_left _ _)
    have member := support n q hn hs hr ha hq ho hk hx hy hv p hp hm hd hdiv (lt_of_not_ge small)
    have cap := bound q n hn hs hr ha hq ho hk hx hy hv p hp hm hd hdiv
    have localLe : (p + 1).factorization q ≤ B q := by
      by_contra! h
      exact cap (dvd_trans (pow_dvd_pow q h) (Nat.ordProj_dvd _ _))
    exact localLe.trans ((Finset.le_sup member).trans (le_max_right _ _))
  rw [he, ← Nat.mul_succ, Nat.factorization_mul hu (Nat.succ_ne_zero p), Finsupp.add_apply]
  exact Nat.add_le_add_left weight _

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
