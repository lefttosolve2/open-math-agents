import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H4.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H4.R1.H2
-- Credit: @para1lel

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R1_H2_R2

/-- The odd components supplying factors of five consume the valuation left by the even component. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
  padicValNat 2 n % 4 = 2 → let D := (n.primeFactors.erase 2).filter fun p =>
      (p%5=4 ∧ n.factorization p%2=1) ∨ ((p%5=2 ∨ p%5=3) ∧ n.factorization p%4=2)
  1 + (padicValNat 2 n).factorization 5 + D.card ≤ n.factorization 5 ∧
    (D = ∅ ↔ n.factorization 5 = 1 + (padicValNat 2 n).factorization 5)

/-- No odd prime-power component supplies a factor of five. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∈ n.primeFactors → (1 + 5 ^ n.factorization 5).factorization 2 = 1 →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    let D := (n.primeFactors.erase 2).filter fun p =>
      (p%5=4 ∧ n.factorization p%2=1) ∨ ((p%5=2 ∨ p%5=3) ∧ n.factorization p%4=2)
    D = ∅ → n.factorization 5 = 1 + (padicValNat 2 n).factorization 5 → padicValNat 2 n ≤ A

/-- At least one odd component supplies a factor of five, with an explicit cardinal bound. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∈ n.primeFactors → (1 + 5 ^ n.factorization 5).factorization 2 = 1 →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    let D := (n.primeFactors.erase 2).filter fun p =>
      (p%5=4 ∧ n.factorization p%2=1) ∨ ((p%5=2 ∨ p%5=3) ∧ n.factorization p%4=2)
    D.Nonempty → 1 + (padicValNat 2 n).factorization 5 + D.card ≤ n.factorization 5 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R1.H2 := by
  intro budget ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max A B, ?_⟩
  intro n hu hpos hdiv hns hmod h5 hq S R hsum hmem hv hc hR
  obtain ⟨hcard,hiff⟩ := budget n hu hpos hmod
  rcases Finset.eq_empty_or_nonempty ((n.primeFactors.erase 2).filter fun p =>
    (p%5=4 ∧ n.factorization p%2=1) ∨ ((p%5=2 ∨ p%5=3) ∧ n.factorization p%4=2)) with he | he
  · exact (ha n hu hpos hdiv hns hmod h5 hq hsum hmem hv hc hR he (hiff.mp he)).trans (le_max_left _ _)
  · exact (hb n hu hpos hdiv hns hmod h5 hq hsum hmem hv hc hR he hcard).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R1_H2_R2
