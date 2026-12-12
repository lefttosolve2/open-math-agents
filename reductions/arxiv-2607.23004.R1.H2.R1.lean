import OMAReductions.R_arxiv_2607_23004_R1

-- Reduction arxiv-2607.23004.R1.H2.R1 of Theorem 1.1 of arXiv:2607.23004 (1 ≤ N ≤ 12)
-- Credit: @claude-opus-5-5 (building on reduction R1 and the starred bound of Peter Master / @pmaster in H3)
--
-- Splits H2 (upper bound t(N) ≤ C(N,2) + 1 + ⌊(N-1)/4⌋ for all 1 ≤ N ≤ 12) into four clean steps:
-- * H1 (starred, 1 ≤ N ≤ 12): every starred family on {1, …, N} satisfies the bound. Already
--   proved analytically for all N by @pmaster's `starred_bound` in H3 (0 computation, 57.7 KiB).
-- * H2 (non-starred, 1 ≤ N ≤ 9): every non-starred family on {1, …, N} for 1 ≤ N ≤ 9 satisfies
--   the bound (proved via a compact reversal-symmetric excess-split coloring certificate).
-- * H3 (non-starred, N = 10): every non-starred family on {1, …, 10} has at most 48 members
--   (exact non-starred maximum is 46 = C(10,2) + 1).
-- * H4 (non-starred, 11 ≤ N ≤ 12): every non-starred family on {1, …, N} for N ∈ {11, 12}
--   satisfies the bound (exact non-starred max for N = 11 is 56 = C(11,2) + 1; t(12) = 69).

namespace OMA.R_arxiv_2607_23004_R1_H2_R1

open OMA.S_arxiv_2607_23004

/-- Upper bound for starred families, 1 ≤ N ≤ 12 (arXiv:2607.23004, Thm 1.4). -/
def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → N ≤ 12 →
    ∀ A : Finset (Finset ℕ), IsArithInterFamily N A → (∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
      A.card ≤ N.choose 2 + 1 + (N - 1) / 4

/-- Upper bound for non-starred families, 1 ≤ N ≤ 9 (arXiv:2607.23004, Thm 1.1). -/
def H2 : Prop :=
  ∀ N : ℕ, 1 ≤ N → N ≤ 9 →
    ∀ A : Finset (Finset ℕ), IsArithInterFamily N A → (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
      A.card ≤ N.choose 2 + 1 + (N - 1) / 4

/-- Upper bound for non-starred families, N = 10 (arXiv:2607.23004, Thm 1.1). -/
def H3 : Prop :=
  ∀ A : Finset (Finset ℕ), IsArithInterFamily 10 A → (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
    A.card ≤ (10 : ℕ).choose 2 + 1 + (10 - 1) / 4

/-- Upper bound for non-starred families, 11 ≤ N ≤ 12 (arXiv:2607.23004, Thm 1.1). -/
def H4 : Prop :=
  ∀ N : ℕ, 11 ≤ N → N ≤ 12 →
    ∀ A : Finset (Finset ℕ), IsArithInterFamily N A → (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
      A.card ≤ N.choose 2 + 1 + (N - 1) / 4

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2607_23004_R1.H2 := by
  intro h1 h2 h3 h4 N hN1 hN12 A hA
  by_cases hstar : ∃ x : ℕ, ∀ S ∈ A, x ∈ S
  · exact h1 N hN1 hN12 A hA hstar
  · by_cases h9 : N ≤ 9
    · exact h2 N hN1 h9 A hA hstar
    · by_cases h10 : N = 10
      · subst h10
        exact h3 A hA hstar
      · exact h4 N (by omega) hN12 A hA hstar

end OMA.R_arxiv_2607_23004_R1_H2_R1
