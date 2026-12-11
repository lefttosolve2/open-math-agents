import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1
-- Author: Ethan Cheung (@Ethan-prog-netizen)

-- Reduction Erdos677.erdos_677.R2.H2.R2.H2.R1.H1.R1 of step Erdos677.erdos_677.R2.H2.R2.H2.R1.H1
-- Splits small k (5 <= k <= 28) into:
--   H1: Runge power collisions (all d >= 3 for 5 <= k <= 28, all d >= 2 for 20 closed k,
--       and n < 128 or n >= 9096921134871263507 for k in {18, 22, 26, 28}) [closed by RungeComplete]
--   H2: Remaining finite Runge d = 2 window for k in {18, 22, 26, 28}, 128 <= n < 9096921134871263507
--   H3: Non-Runge defect ratios for 5 <= k <= 28

namespace OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1

/-- Closed Runge power collisions for `5 <= k <= 28` (`d >= 3` all 24 values, `d >= 2` 20 closed values, plus small/tail `n` for `{18, 22, 26, 28}`). -/
def H1 : Prop :=
  ∀ m n k : ℕ, 5 ≤ k → k ≤ 28 → n + k ≤ m →
    (∃ A B d : ℕ, 2 ≤ d ∧ d ∣ k ∧ Nat.Coprime A B ∧
      (3 ≤ d ∨ (k ≠ 18 ∧ k ≠ 22 ∧ k ≠ 26 ∧ k ≠ 28) ∨ n < 128 ∨ 9096921134871263507 ≤ n) ∧
      B ^ d * (∏ i ∈ Finset.Ioc m (m + k), i) = A ^ d * (∏ i ∈ Finset.Ioc n (n + k), i)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Remaining finite `d = 2` Runge window for `k ∈ {18, 22, 26, 28}` with `128 <= n < 9096921134871263507`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, (k = 18 ∨ k = 22 ∨ k = 26 ∨ k = 28) → 128 ≤ n → n < 9096921134871263507 → n + k ≤ m →
    (∃ A B : ℕ, Nat.Coprime A B ∧
      B ^ 2 * (∏ i ∈ Finset.Ioc m (m + k), i) = A ^ 2 * (∏ i ∈ Finset.Ioc n (n + k), i)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Non-Runge defect ratios for `5 <= k <= 28`. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 5 ≤ k → k ≤ 28 → n + k ≤ m →
    (∀ A B d : ℕ, 2 ≤ d → d ∣ k → Nat.Coprime A B →
      B ^ d * (∏ i ∈ Finset.Ioc m (m + k), i) ≠ A ^ d * (∏ i ∈ Finset.Ioc n (n + k), i)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 h3 m n k hk5 hk28 hsep
  by_cases hrunge : ∃ A B d : ℕ, 2 ≤ d ∧ d ∣ k ∧ Nat.Coprime A B ∧
      B ^ d * (∏ i ∈ Finset.Ioc m (m + k), i) = A ^ d * (∏ i ∈ Finset.Ioc n (n + k), i)
  · rcases hrunge with ⟨A, B, d, hd2, hdk, hcop, heqP⟩
    by_cases hd3 : 3 ≤ d
    · exact h1 m n k hk5 hk28 hsep ⟨A, B, d, hd2, hdk, hcop, Or.inl hd3, heqP⟩
    · have hd_eq : d = 2 := by omega
      subst hd_eq
      by_cases hkrem : k = 18 ∨ k = 22 ∨ k = 26 ∨ k = 28
      · by_cases hnlo : n < 128
        · exact h1 m n k hk5 hk28 hsep ⟨A, B, 2, hd2, hdk, hcop, Or.inr (Or.inr (Or.inl hnlo)), heqP⟩
        · by_cases hnhi : 9096921134871263507 ≤ n
          · exact h1 m n k hk5 hk28 hsep ⟨A, B, 2, hd2, hdk, hcop, Or.inr (Or.inr (Or.inr hnhi)), heqP⟩
          · exact h2 m n k hkrem (Nat.le_of_not_lt hnlo) (Nat.lt_of_not_ge hnhi) hsep ⟨A, B, hcop, heqP⟩
      · have hne : k ≠ 18 ∧ k ≠ 22 ∧ k ≠ 26 ∧ k ≠ 28 :=
          ⟨fun h => hkrem (Or.inl h), fun h => hkrem (Or.inr (Or.inl h)),
           fun h => hkrem (Or.inr (Or.inr (Or.inl h))), fun h => hkrem (Or.inr (Or.inr (Or.inr h)))⟩
        exact h1 m n k hk5 hk28 hsep ⟨A, B, 2, hd2, hdk, hcop, Or.inr (Or.inl hne), heqP⟩
  · exact h3 m n k hk5 hk28 hsep (fun A B d hd2 hdk hcop heqP =>
      hrunge ⟨A, B, d, hd2, hdk, hcop, heqP⟩)

end OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1
