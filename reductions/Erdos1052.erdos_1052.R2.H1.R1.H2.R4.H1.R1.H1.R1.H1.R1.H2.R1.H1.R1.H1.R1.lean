import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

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
    (B.image (fun p => (p + 1) / q ^ (p + 1).factorization q)).card ≤ C

def H2 : Prop :=
  ∀ (B : Finset ℕ) (q : ℕ), q.Prime →
    ∃ T ⊆ B,
      T.card ≤ (B.image (fun p => (p + 1) / q ^ (p + 1).factorization q)).card ∧
      ∀ p ∈ B, ∃ t ∈ T, p + 1 ∣ t + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨C, hC⟩ hChains
  refine ⟨C, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hx hy hv
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let B := S.filter (fun p => ¬ p ∣ 1 + q ^ n.factorization q ∧ q ∣ p + 1)
  obtain ⟨T, hTB, hcard, hcover⟩ := hChains B q hq
  exact ⟨T, hTB, hcard.trans (hC n q hn hs hr ha hq ho hk hx hy hv), hcover⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
