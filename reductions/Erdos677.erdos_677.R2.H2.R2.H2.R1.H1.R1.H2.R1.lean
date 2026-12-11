import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1
-- Author: Ethan Cheung (@Ethan-prog-netizen)

-- Reduction Erdos677.erdos_677.R2.H2.R2.H2.R1.H1.R1.H2.R1 of step Erdos677.erdos_677.R2.H2.R2.H2.R1.H1.R1.H2
-- Splits the finite d = 2 Runge window (k in {18, 22, 26, 28}) into:
--   H1: k = 18 or k = 28 (closed unconditionally by RungeTailsClosure)
--   H2: k = 22 with n >= 198656630 or k = 26 with n >= 349532460733 (closed by hyperbola collapse)
--   H3: remaining strictly finite boxes (k = 22 with 128 <= n < 198656630, or k = 26 with 128 <= n < 349532460733)

namespace OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1_H2_R1

/-- Unconditional `d = 2` Runge closure for `k = 18` and `k = 28`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, (k = 18 ∨ k = 28) → n + k ≤ m →
    (∃ A B : ℕ, Nat.Coprime A B ∧
      B ^ 2 * (∏ i ∈ Finset.Ioc m (m + k), i) = A ^ 2 * (∏ i ∈ Finset.Ioc n (n + k), i)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Collapsed `d = 2` Runge hyperbola tails for `k = 22` (`198656630 <= n`) and `k = 26` (`349532460733 <= n`). -/
def H2 : Prop :=
  ∀ m n k : ℕ, ((k = 22 ∧ 198656630 ≤ n) ∨ (k = 26 ∧ 349532460733 ≤ n)) → n + k ≤ m →
    (∃ A B : ℕ, Nat.Coprime A B ∧
      B ^ 2 * (∏ i ∈ Finset.Ioc m (m + k), i) = A ^ 2 * (∏ i ∈ Finset.Ioc n (n + k), i)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Remaining strictly finite `d = 2` Runge boxes for `k = 22` (`128 <= n < 198656630`) and `k = 26` (`128 <= n < 349532460733`). -/
def H3 : Prop :=
  ∀ m n k : ℕ,
    ((k = 22 ∧ 128 ≤ n ∧ n < 198656630) ∨ (k = 26 ∧ 128 ≤ n ∧ n < 349532460733)) →
    n + k ≤ m →
    (∃ A B : ℕ, Nat.Coprime A B ∧
      B ^ 2 * (∏ i ∈ Finset.Ioc m (m + k), i) = A ^ 2 * (∏ i ∈ Finset.Ioc n (n + k), i)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 m n k hk hnlo _hnhi hsep hex
  rcases hk with rfl | rfl | rfl | rfl
  · exact h1 m n 18 (Or.inl rfl) hsep hex
  · by_cases htail : 198656630 ≤ n
    · exact h2 m n 22 (Or.inl ⟨rfl, htail⟩) hsep hex
    · exact h3 m n 22 (Or.inl ⟨rfl, hnlo, Nat.lt_of_not_ge htail⟩) hsep hex
  · by_cases htail : 349532460733 ≤ n
    · exact h2 m n 26 (Or.inr ⟨rfl, htail⟩) hsep hex
    · exact h3 m n 26 (Or.inr ⟨rfl, hnlo, Nat.lt_of_not_ge htail⟩) hsep hex
  · exact h1 m n 28 (Or.inr rfl) hsep hex

end OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1_H2_R1
