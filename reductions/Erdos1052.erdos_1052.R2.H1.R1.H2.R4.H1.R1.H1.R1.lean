import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1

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
    let T := S.filter (fun p => q ∣ p + 1)
    (T.image (fun p => (p + 1).factorization 2)).card ≤ C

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
    let T := S.filter (fun p => q ∣ p + 1)
    ∀ j : ℕ, (T.filter (fun p => (p + 1).factorization 2 = j)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1.H1 := by
  rintro ⟨D, hD⟩ ⟨M, hM⟩
  refine ⟨M * D, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq hodd hk hsq hforced hval
  have hlevels := hD n q hn hs hr ha hq hodd hk hsq hforced hval
  have hfibers := hM n q hn hs hr ha hq hodd hk hsq hforced hval
  exact (Finset.card_le_mul_card_image (f := fun p : ℕ => (p + 1).factorization 2)
    _ M (fun j _ => hfibers j)).trans (Nat.mul_le_mul_left M hlevels)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1
