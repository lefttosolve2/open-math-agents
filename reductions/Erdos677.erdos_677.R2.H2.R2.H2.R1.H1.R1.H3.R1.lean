import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1
-- Author: Ethan Cheung (@Ethan-prog-netizen)

-- Reduction Erdos677.erdos_677.R2.H2.R2.H2.R1.H1.R1.H3.R1 of step Erdos677.erdos_677.R2.H2.R2.H2.R1.H1.R1.H3
-- Splits non-Runge small k (5 <= k <= 28) into:
--   H1: sharp ratio ceilings 85*(n+k) <= 36*(m+k) or (k in {5,6,7,8,9,10,12,15,16} and 2*n <= m) [closed by Wall1BSharpCeilings]
--   H2: k = 5 sharp ceiling 51*(n+5) <= 31*(m+5) and defect-ratio / small-n exclusion [closed by Wall1BRoughSplit]
--   H3: remaining bounded-ratio non-Runge cases for 5 <= k <= 28

namespace OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1_H3_R1

/-- Uniform sharp ratio ceiling `85 * (n + k) <= 36 * (m + k)` and strict `2 * n <= m` exclusion on `{5,6,7,8,9,10,12,15,16}`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 5 ≤ k → k ≤ 28 → n + k ≤ m →
    (85 * (n + k) ≤ 36 * (m + k) ∨
      (k ∈ ({5, 6, 7, 8, 9, 10, 12, 15, 16} : Finset ℕ) ∧ 2 * n ≤ m)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Unconditional `k = 5` sharp ceiling `51 * (n + 5) <= 31 * (m + 5)` and small-`n` / defect-ratio exclusion. -/
def H2 : Prop :=
  ∀ m n : ℕ, n + 5 ≤ m →
    (51 * (n + 5) ≤ 31 * (m + 5) ∨
      ∀ a b : ℕ,
        ((a = 2 ∧ b = 1 ∧ 765 ≤ n) ∨ (a = 3 ∧ b = 1 ∧ 1167 ≤ n) ∨
          (a = 3 ∧ b = 2 ∧ 395 ≤ n) ∨ (a = 4 ∧ b = 1 ∧ 2785 ≤ n) ∨
          (a = 4 ∧ b = 3 ∧ 2949 ≤ n) ∨ (a = 6 ∧ b = 1 ∧ 461 ≤ n) ∨
          (a = 12 ∧ b = 1 ∧ 607 ≤ n)) →
        b * (∏ i ∈ Finset.Ioc m (m + 5), i) ≠ a * (∏ i ∈ Finset.Ioc n (n + 5), i)) →
    Finset.lcmInterval m 5 ≠ Finset.lcmInterval n 5

/-- Remaining bounded-ratio non-Runge cases for `5 <= k <= 28`. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 5 ≤ k → k ≤ 28 → n + k ≤ m →
    36 * (m + k) < 85 * (n + k) →
    (k ∈ ({5, 6, 7, 8, 9, 10, 12, 15, 16} : Finset ℕ) → m < 2 * n) →
    (k = 5 → 31 * (m + 5) < 51 * (n + 5) ∧
      ∃ a b : ℕ,
        ((a = 2 ∧ b = 1 ∧ 765 ≤ n) ∨ (a = 3 ∧ b = 1 ∧ 1167 ≤ n) ∨
          (a = 3 ∧ b = 2 ∧ 395 ≤ n) ∨ (a = 4 ∧ b = 1 ∧ 2785 ≤ n) ∨
          (a = 4 ∧ b = 3 ∧ 2949 ≤ n) ∨ (a = 6 ∧ b = 1 ∧ 461 ≤ n) ∨
          (a = 12 ∧ b = 1 ∧ 607 ≤ n)) ∧
        b * (∏ i ∈ Finset.Ioc m (m + 5), i) = a * (∏ i ∈ Finset.Ioc n (n + 5), i)) →
    (∀ A B d : ℕ, 2 ≤ d → d ∣ k → Nat.Coprime A B →
      B ^ d * (∏ i ∈ Finset.Ioc m (m + k), i) ≠ A ^ d * (∏ i ∈ Finset.Ioc n (n + k), i)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 m n k hk5 hk28 hsep hnonrunge
  by_cases h85 : 85 * (n + k) ≤ 36 * (m + k)
  · exact h1 m n k hk5 hk28 hsep (Or.inl h85)
  · by_cases hlt2 : k ∈ ({5, 6, 7, 8, 9, 10, 12, 15, 16} : Finset ℕ) ∧ 2 * n ≤ m
    · exact h1 m n k hk5 hk28 hsep (Or.inr hlt2)
    · have hlt2_imp : k ∈ ({5, 6, 7, 8, 9, 10, 12, 15, 16} : Finset ℕ) → m < 2 * n :=
        fun hk9 => Nat.lt_of_not_ge (fun hge => hlt2 ⟨hk9, hge⟩)
      by_cases hkeq5 : k = 5
      · subst hkeq5
        by_cases h51 : 51 * (n + 5) ≤ 31 * (m + 5)
        · exact h2 m n hsep (Or.inl h51)
        · by_cases hex5 : ∃ a b : ℕ,
              ((a = 2 ∧ b = 1 ∧ 765 ≤ n) ∨ (a = 3 ∧ b = 1 ∧ 1167 ≤ n) ∨
                (a = 3 ∧ b = 2 ∧ 395 ≤ n) ∨ (a = 4 ∧ b = 1 ∧ 2785 ≤ n) ∨
                (a = 4 ∧ b = 3 ∧ 2949 ≤ n) ∨ (a = 6 ∧ b = 1 ∧ 461 ≤ n) ∨
                (a = 12 ∧ b = 1 ∧ 607 ≤ n)) ∧
              b * (∏ i ∈ Finset.Ioc m (m + 5), i) = a * (∏ i ∈ Finset.Ioc n (n + 5), i)
          · exact h3 m n 5 hk5 hk28 hsep (Nat.lt_of_not_ge h85) hlt2_imp
              (fun _ => ⟨Nat.lt_of_not_ge h51, hex5⟩) hnonrunge
          · exact h2 m n hsep (Or.inr (fun a b hab heqP => hex5 ⟨a, b, hab, heqP⟩))
      · exact h3 m n k hk5 hk28 hsep (Nat.lt_of_not_ge h85) hlt2_imp
          (fun hk5' => False.elim (hkeq5 hk5')) hnonrunge

end OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1_H3_R1
