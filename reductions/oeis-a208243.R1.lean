import OMAStatements.S_oeis_a208243

-- Reduction oeis-a208243.R1 of A208243: for n ≥ 3, 2n - 1 = p + q with p prime and q, q + 2 practical
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The cases `3 ≤ n ≤ 397` are settled here. Practicality of the 16 numbers used is checked by
explicit subset sums of divisors, and each `n` gets an explicit pair `(p, q)` with
`q ∈ {2, 4, 6, 16, 18, 28, 30, 40, 64, 78}` (found by a computer search). What remains is split by
the parity of `n`.
-/

namespace OMA.R_oeis_a208243_R1

open OMA.S_oeis_a208243

/-- Even `n > 397`. -/
def H1 : Prop :=
  ∀ n : ℕ, 397 < n → Even n →
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q

/-- Odd `n > 397`. -/
def H2 : Prop :=
  ∀ n : ℕ, 397 < n → Odd n →
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q

theorem practical_2 : IsPractical 2 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 2 = 3 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{2, 1}, by decide, by decide⟩

theorem practical_4 : IsPractical 4 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 4 = 7 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{2, 1}, by decide, by decide⟩
  · exact ⟨{4}, by decide, by decide⟩
  · exact ⟨{4, 1}, by decide, by decide⟩
  · exact ⟨{4, 2}, by decide, by decide⟩
  · exact ⟨{4, 2, 1}, by decide, by decide⟩

theorem practical_6 : IsPractical 6 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 6 = 12 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{3, 1}, by decide, by decide⟩
  · exact ⟨{3, 2}, by decide, by decide⟩
  · exact ⟨{6}, by decide, by decide⟩
  · exact ⟨{6, 1}, by decide, by decide⟩
  · exact ⟨{6, 2}, by decide, by decide⟩
  · exact ⟨{6, 3}, by decide, by decide⟩
  · exact ⟨{6, 3, 1}, by decide, by decide⟩
  · exact ⟨{6, 3, 2}, by decide, by decide⟩
  · exact ⟨{6, 3, 2, 1}, by decide, by decide⟩

theorem practical_8 : IsPractical 8 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 8 = 15 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{2, 1}, by decide, by decide⟩
  · exact ⟨{4}, by decide, by decide⟩
  · exact ⟨{4, 1}, by decide, by decide⟩
  · exact ⟨{4, 2}, by decide, by decide⟩
  · exact ⟨{4, 2, 1}, by decide, by decide⟩
  · exact ⟨{8}, by decide, by decide⟩
  · exact ⟨{8, 1}, by decide, by decide⟩
  · exact ⟨{8, 2}, by decide, by decide⟩
  · exact ⟨{8, 2, 1}, by decide, by decide⟩
  · exact ⟨{8, 4}, by decide, by decide⟩
  · exact ⟨{8, 4, 1}, by decide, by decide⟩
  · exact ⟨{8, 4, 2}, by decide, by decide⟩
  · exact ⟨{8, 4, 2, 1}, by decide, by decide⟩

theorem practical_16 : IsPractical 16 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 16 = 31 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{2, 1}, by decide, by decide⟩
  · exact ⟨{4}, by decide, by decide⟩
  · exact ⟨{4, 1}, by decide, by decide⟩
  · exact ⟨{4, 2}, by decide, by decide⟩
  · exact ⟨{4, 2, 1}, by decide, by decide⟩
  · exact ⟨{8}, by decide, by decide⟩
  · exact ⟨{8, 1}, by decide, by decide⟩
  · exact ⟨{8, 2}, by decide, by decide⟩
  · exact ⟨{8, 2, 1}, by decide, by decide⟩
  · exact ⟨{8, 4}, by decide, by decide⟩
  · exact ⟨{8, 4, 1}, by decide, by decide⟩
  · exact ⟨{8, 4, 2}, by decide, by decide⟩
  · exact ⟨{8, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{16}, by decide, by decide⟩
  · exact ⟨{16, 1}, by decide, by decide⟩
  · exact ⟨{16, 2}, by decide, by decide⟩
  · exact ⟨{16, 2, 1}, by decide, by decide⟩
  · exact ⟨{16, 4}, by decide, by decide⟩
  · exact ⟨{16, 4, 1}, by decide, by decide⟩
  · exact ⟨{16, 4, 2}, by decide, by decide⟩
  · exact ⟨{16, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{16, 8}, by decide, by decide⟩
  · exact ⟨{16, 8, 1}, by decide, by decide⟩
  · exact ⟨{16, 8, 2}, by decide, by decide⟩
  · exact ⟨{16, 8, 2, 1}, by decide, by decide⟩
  · exact ⟨{16, 8, 4}, by decide, by decide⟩
  · exact ⟨{16, 8, 4, 1}, by decide, by decide⟩
  · exact ⟨{16, 8, 4, 2}, by decide, by decide⟩
  · exact ⟨{16, 8, 4, 2, 1}, by decide, by decide⟩

theorem practical_18 : IsPractical 18 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 18 = 39 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{3, 1}, by decide, by decide⟩
  · exact ⟨{3, 2}, by decide, by decide⟩
  · exact ⟨{6}, by decide, by decide⟩
  · exact ⟨{6, 1}, by decide, by decide⟩
  · exact ⟨{6, 2}, by decide, by decide⟩
  · exact ⟨{9}, by decide, by decide⟩
  · exact ⟨{9, 1}, by decide, by decide⟩
  · exact ⟨{9, 2}, by decide, by decide⟩
  · exact ⟨{9, 3}, by decide, by decide⟩
  · exact ⟨{9, 3, 1}, by decide, by decide⟩
  · exact ⟨{9, 3, 2}, by decide, by decide⟩
  · exact ⟨{9, 6}, by decide, by decide⟩
  · exact ⟨{9, 6, 1}, by decide, by decide⟩
  · exact ⟨{9, 6, 2}, by decide, by decide⟩
  · exact ⟨{18}, by decide, by decide⟩
  · exact ⟨{18, 1}, by decide, by decide⟩
  · exact ⟨{18, 2}, by decide, by decide⟩
  · exact ⟨{18, 3}, by decide, by decide⟩
  · exact ⟨{18, 3, 1}, by decide, by decide⟩
  · exact ⟨{18, 3, 2}, by decide, by decide⟩
  · exact ⟨{18, 6}, by decide, by decide⟩
  · exact ⟨{18, 6, 1}, by decide, by decide⟩
  · exact ⟨{18, 6, 2}, by decide, by decide⟩
  · exact ⟨{18, 9}, by decide, by decide⟩
  · exact ⟨{18, 9, 1}, by decide, by decide⟩
  · exact ⟨{18, 9, 2}, by decide, by decide⟩
  · exact ⟨{18, 9, 3}, by decide, by decide⟩
  · exact ⟨{18, 9, 3, 1}, by decide, by decide⟩
  · exact ⟨{18, 9, 3, 2}, by decide, by decide⟩
  · exact ⟨{18, 9, 6}, by decide, by decide⟩
  · exact ⟨{18, 9, 6, 1}, by decide, by decide⟩
  · exact ⟨{18, 9, 6, 2}, by decide, by decide⟩
  · exact ⟨{18, 9, 6, 3}, by decide, by decide⟩
  · exact ⟨{18, 9, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{18, 9, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{18, 9, 6, 3, 2, 1}, by decide, by decide⟩

theorem practical_20 : IsPractical 20 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 20 = 42 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{2, 1}, by decide, by decide⟩
  · exact ⟨{4}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{5, 1}, by decide, by decide⟩
  · exact ⟨{5, 2}, by decide, by decide⟩
  · exact ⟨{5, 2, 1}, by decide, by decide⟩
  · exact ⟨{5, 4}, by decide, by decide⟩
  · exact ⟨{10}, by decide, by decide⟩
  · exact ⟨{10, 1}, by decide, by decide⟩
  · exact ⟨{10, 2}, by decide, by decide⟩
  · exact ⟨{10, 2, 1}, by decide, by decide⟩
  · exact ⟨{10, 4}, by decide, by decide⟩
  · exact ⟨{10, 5}, by decide, by decide⟩
  · exact ⟨{10, 5, 1}, by decide, by decide⟩
  · exact ⟨{10, 5, 2}, by decide, by decide⟩
  · exact ⟨{10, 5, 2, 1}, by decide, by decide⟩
  · exact ⟨{10, 5, 4}, by decide, by decide⟩
  · exact ⟨{20}, by decide, by decide⟩
  · exact ⟨{20, 1}, by decide, by decide⟩
  · exact ⟨{20, 2}, by decide, by decide⟩
  · exact ⟨{20, 2, 1}, by decide, by decide⟩
  · exact ⟨{20, 4}, by decide, by decide⟩
  · exact ⟨{20, 5}, by decide, by decide⟩
  · exact ⟨{20, 5, 1}, by decide, by decide⟩
  · exact ⟨{20, 5, 2}, by decide, by decide⟩
  · exact ⟨{20, 5, 2, 1}, by decide, by decide⟩
  · exact ⟨{20, 5, 4}, by decide, by decide⟩
  · exact ⟨{20, 10}, by decide, by decide⟩
  · exact ⟨{20, 10, 1}, by decide, by decide⟩
  · exact ⟨{20, 10, 2}, by decide, by decide⟩
  · exact ⟨{20, 10, 2, 1}, by decide, by decide⟩
  · exact ⟨{20, 10, 4}, by decide, by decide⟩
  · exact ⟨{20, 10, 5}, by decide, by decide⟩
  · exact ⟨{20, 10, 5, 1}, by decide, by decide⟩
  · exact ⟨{20, 10, 5, 2}, by decide, by decide⟩
  · exact ⟨{20, 10, 5, 2, 1}, by decide, by decide⟩
  · exact ⟨{20, 10, 5, 4}, by decide, by decide⟩
  · exact ⟨{20, 10, 5, 4, 1}, by decide, by decide⟩
  · exact ⟨{20, 10, 5, 4, 2}, by decide, by decide⟩
  · exact ⟨{20, 10, 5, 4, 2, 1}, by decide, by decide⟩

theorem practical_28 : IsPractical 28 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 28 = 56 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{2, 1}, by decide, by decide⟩
  · exact ⟨{4}, by decide, by decide⟩
  · exact ⟨{4, 1}, by decide, by decide⟩
  · exact ⟨{4, 2}, by decide, by decide⟩
  · exact ⟨{7}, by decide, by decide⟩
  · exact ⟨{7, 1}, by decide, by decide⟩
  · exact ⟨{7, 2}, by decide, by decide⟩
  · exact ⟨{7, 2, 1}, by decide, by decide⟩
  · exact ⟨{7, 4}, by decide, by decide⟩
  · exact ⟨{7, 4, 1}, by decide, by decide⟩
  · exact ⟨{7, 4, 2}, by decide, by decide⟩
  · exact ⟨{14}, by decide, by decide⟩
  · exact ⟨{14, 1}, by decide, by decide⟩
  · exact ⟨{14, 2}, by decide, by decide⟩
  · exact ⟨{14, 2, 1}, by decide, by decide⟩
  · exact ⟨{14, 4}, by decide, by decide⟩
  · exact ⟨{14, 4, 1}, by decide, by decide⟩
  · exact ⟨{14, 4, 2}, by decide, by decide⟩
  · exact ⟨{14, 7}, by decide, by decide⟩
  · exact ⟨{14, 7, 1}, by decide, by decide⟩
  · exact ⟨{14, 7, 2}, by decide, by decide⟩
  · exact ⟨{14, 7, 2, 1}, by decide, by decide⟩
  · exact ⟨{14, 7, 4}, by decide, by decide⟩
  · exact ⟨{14, 7, 4, 1}, by decide, by decide⟩
  · exact ⟨{14, 7, 4, 2}, by decide, by decide⟩
  · exact ⟨{28}, by decide, by decide⟩
  · exact ⟨{28, 1}, by decide, by decide⟩
  · exact ⟨{28, 2}, by decide, by decide⟩
  · exact ⟨{28, 2, 1}, by decide, by decide⟩
  · exact ⟨{28, 4}, by decide, by decide⟩
  · exact ⟨{28, 4, 1}, by decide, by decide⟩
  · exact ⟨{28, 4, 2}, by decide, by decide⟩
  · exact ⟨{28, 7}, by decide, by decide⟩
  · exact ⟨{28, 7, 1}, by decide, by decide⟩
  · exact ⟨{28, 7, 2}, by decide, by decide⟩
  · exact ⟨{28, 7, 2, 1}, by decide, by decide⟩
  · exact ⟨{28, 7, 4}, by decide, by decide⟩
  · exact ⟨{28, 7, 4, 1}, by decide, by decide⟩
  · exact ⟨{28, 7, 4, 2}, by decide, by decide⟩
  · exact ⟨{28, 14}, by decide, by decide⟩
  · exact ⟨{28, 14, 1}, by decide, by decide⟩
  · exact ⟨{28, 14, 2}, by decide, by decide⟩
  · exact ⟨{28, 14, 2, 1}, by decide, by decide⟩
  · exact ⟨{28, 14, 4}, by decide, by decide⟩
  · exact ⟨{28, 14, 4, 1}, by decide, by decide⟩
  · exact ⟨{28, 14, 4, 2}, by decide, by decide⟩
  · exact ⟨{28, 14, 7}, by decide, by decide⟩
  · exact ⟨{28, 14, 7, 1}, by decide, by decide⟩
  · exact ⟨{28, 14, 7, 2}, by decide, by decide⟩
  · exact ⟨{28, 14, 7, 2, 1}, by decide, by decide⟩
  · exact ⟨{28, 14, 7, 4}, by decide, by decide⟩
  · exact ⟨{28, 14, 7, 4, 1}, by decide, by decide⟩
  · exact ⟨{28, 14, 7, 4, 2}, by decide, by decide⟩
  · exact ⟨{28, 14, 7, 4, 2, 1}, by decide, by decide⟩

theorem practical_30 : IsPractical 30 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 30 = 72 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{3, 1}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{6}, by decide, by decide⟩
  · exact ⟨{6, 1}, by decide, by decide⟩
  · exact ⟨{6, 2}, by decide, by decide⟩
  · exact ⟨{6, 3}, by decide, by decide⟩
  · exact ⟨{10}, by decide, by decide⟩
  · exact ⟨{10, 1}, by decide, by decide⟩
  · exact ⟨{10, 2}, by decide, by decide⟩
  · exact ⟨{10, 3}, by decide, by decide⟩
  · exact ⟨{10, 3, 1}, by decide, by decide⟩
  · exact ⟨{15}, by decide, by decide⟩
  · exact ⟨{15, 1}, by decide, by decide⟩
  · exact ⟨{15, 2}, by decide, by decide⟩
  · exact ⟨{15, 3}, by decide, by decide⟩
  · exact ⟨{15, 3, 1}, by decide, by decide⟩
  · exact ⟨{15, 5}, by decide, by decide⟩
  · exact ⟨{15, 6}, by decide, by decide⟩
  · exact ⟨{15, 6, 1}, by decide, by decide⟩
  · exact ⟨{15, 6, 2}, by decide, by decide⟩
  · exact ⟨{15, 6, 3}, by decide, by decide⟩
  · exact ⟨{15, 10}, by decide, by decide⟩
  · exact ⟨{15, 10, 1}, by decide, by decide⟩
  · exact ⟨{15, 10, 2}, by decide, by decide⟩
  · exact ⟨{15, 10, 3}, by decide, by decide⟩
  · exact ⟨{15, 10, 3, 1}, by decide, by decide⟩
  · exact ⟨{30}, by decide, by decide⟩
  · exact ⟨{30, 1}, by decide, by decide⟩
  · exact ⟨{30, 2}, by decide, by decide⟩
  · exact ⟨{30, 3}, by decide, by decide⟩
  · exact ⟨{30, 3, 1}, by decide, by decide⟩
  · exact ⟨{30, 5}, by decide, by decide⟩
  · exact ⟨{30, 6}, by decide, by decide⟩
  · exact ⟨{30, 6, 1}, by decide, by decide⟩
  · exact ⟨{30, 6, 2}, by decide, by decide⟩
  · exact ⟨{30, 6, 3}, by decide, by decide⟩
  · exact ⟨{30, 10}, by decide, by decide⟩
  · exact ⟨{30, 10, 1}, by decide, by decide⟩
  · exact ⟨{30, 10, 2}, by decide, by decide⟩
  · exact ⟨{30, 10, 3}, by decide, by decide⟩
  · exact ⟨{30, 10, 3, 1}, by decide, by decide⟩
  · exact ⟨{30, 15}, by decide, by decide⟩
  · exact ⟨{30, 15, 1}, by decide, by decide⟩
  · exact ⟨{30, 15, 2}, by decide, by decide⟩
  · exact ⟨{30, 15, 3}, by decide, by decide⟩
  · exact ⟨{30, 15, 3, 1}, by decide, by decide⟩
  · exact ⟨{30, 15, 5}, by decide, by decide⟩
  · exact ⟨{30, 15, 6}, by decide, by decide⟩
  · exact ⟨{30, 15, 6, 1}, by decide, by decide⟩
  · exact ⟨{30, 15, 6, 2}, by decide, by decide⟩
  · exact ⟨{30, 15, 6, 3}, by decide, by decide⟩
  · exact ⟨{30, 15, 10}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 1}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 2}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 3}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 3, 1}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 5}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 6}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 6, 1}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 6, 2}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 6, 3}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 6, 5}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 6, 5, 1}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 6, 5, 2}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 6, 5, 3}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 6, 5, 3, 1}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 6, 5, 3, 2}, by decide, by decide⟩
  · exact ⟨{30, 15, 10, 6, 5, 3, 2, 1}, by decide, by decide⟩

theorem practical_32 : IsPractical 32 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 32 = 63 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{2, 1}, by decide, by decide⟩
  · exact ⟨{4}, by decide, by decide⟩
  · exact ⟨{4, 1}, by decide, by decide⟩
  · exact ⟨{4, 2}, by decide, by decide⟩
  · exact ⟨{4, 2, 1}, by decide, by decide⟩
  · exact ⟨{8}, by decide, by decide⟩
  · exact ⟨{8, 1}, by decide, by decide⟩
  · exact ⟨{8, 2}, by decide, by decide⟩
  · exact ⟨{8, 2, 1}, by decide, by decide⟩
  · exact ⟨{8, 4}, by decide, by decide⟩
  · exact ⟨{8, 4, 1}, by decide, by decide⟩
  · exact ⟨{8, 4, 2}, by decide, by decide⟩
  · exact ⟨{8, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{16}, by decide, by decide⟩
  · exact ⟨{16, 1}, by decide, by decide⟩
  · exact ⟨{16, 2}, by decide, by decide⟩
  · exact ⟨{16, 2, 1}, by decide, by decide⟩
  · exact ⟨{16, 4}, by decide, by decide⟩
  · exact ⟨{16, 4, 1}, by decide, by decide⟩
  · exact ⟨{16, 4, 2}, by decide, by decide⟩
  · exact ⟨{16, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{16, 8}, by decide, by decide⟩
  · exact ⟨{16, 8, 1}, by decide, by decide⟩
  · exact ⟨{16, 8, 2}, by decide, by decide⟩
  · exact ⟨{16, 8, 2, 1}, by decide, by decide⟩
  · exact ⟨{16, 8, 4}, by decide, by decide⟩
  · exact ⟨{16, 8, 4, 1}, by decide, by decide⟩
  · exact ⟨{16, 8, 4, 2}, by decide, by decide⟩
  · exact ⟨{16, 8, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{32}, by decide, by decide⟩
  · exact ⟨{32, 1}, by decide, by decide⟩
  · exact ⟨{32, 2}, by decide, by decide⟩
  · exact ⟨{32, 2, 1}, by decide, by decide⟩
  · exact ⟨{32, 4}, by decide, by decide⟩
  · exact ⟨{32, 4, 1}, by decide, by decide⟩
  · exact ⟨{32, 4, 2}, by decide, by decide⟩
  · exact ⟨{32, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{32, 8}, by decide, by decide⟩
  · exact ⟨{32, 8, 1}, by decide, by decide⟩
  · exact ⟨{32, 8, 2}, by decide, by decide⟩
  · exact ⟨{32, 8, 2, 1}, by decide, by decide⟩
  · exact ⟨{32, 8, 4}, by decide, by decide⟩
  · exact ⟨{32, 8, 4, 1}, by decide, by decide⟩
  · exact ⟨{32, 8, 4, 2}, by decide, by decide⟩
  · exact ⟨{32, 8, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{32, 16}, by decide, by decide⟩
  · exact ⟨{32, 16, 1}, by decide, by decide⟩
  · exact ⟨{32, 16, 2}, by decide, by decide⟩
  · exact ⟨{32, 16, 2, 1}, by decide, by decide⟩
  · exact ⟨{32, 16, 4}, by decide, by decide⟩
  · exact ⟨{32, 16, 4, 1}, by decide, by decide⟩
  · exact ⟨{32, 16, 4, 2}, by decide, by decide⟩
  · exact ⟨{32, 16, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{32, 16, 8}, by decide, by decide⟩
  · exact ⟨{32, 16, 8, 1}, by decide, by decide⟩
  · exact ⟨{32, 16, 8, 2}, by decide, by decide⟩
  · exact ⟨{32, 16, 8, 2, 1}, by decide, by decide⟩
  · exact ⟨{32, 16, 8, 4}, by decide, by decide⟩
  · exact ⟨{32, 16, 8, 4, 1}, by decide, by decide⟩
  · exact ⟨{32, 16, 8, 4, 2}, by decide, by decide⟩
  · exact ⟨{32, 16, 8, 4, 2, 1}, by decide, by decide⟩

theorem practical_40 : IsPractical 40 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 40 = 90 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{2, 1}, by decide, by decide⟩
  · exact ⟨{4}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{5, 1}, by decide, by decide⟩
  · exact ⟨{5, 2}, by decide, by decide⟩
  · exact ⟨{8}, by decide, by decide⟩
  · exact ⟨{8, 1}, by decide, by decide⟩
  · exact ⟨{10}, by decide, by decide⟩
  · exact ⟨{10, 1}, by decide, by decide⟩
  · exact ⟨{10, 2}, by decide, by decide⟩
  · exact ⟨{10, 2, 1}, by decide, by decide⟩
  · exact ⟨{10, 4}, by decide, by decide⟩
  · exact ⟨{10, 5}, by decide, by decide⟩
  · exact ⟨{10, 5, 1}, by decide, by decide⟩
  · exact ⟨{10, 5, 2}, by decide, by decide⟩
  · exact ⟨{10, 8}, by decide, by decide⟩
  · exact ⟨{10, 8, 1}, by decide, by decide⟩
  · exact ⟨{20}, by decide, by decide⟩
  · exact ⟨{20, 1}, by decide, by decide⟩
  · exact ⟨{20, 2}, by decide, by decide⟩
  · exact ⟨{20, 2, 1}, by decide, by decide⟩
  · exact ⟨{20, 4}, by decide, by decide⟩
  · exact ⟨{20, 5}, by decide, by decide⟩
  · exact ⟨{20, 5, 1}, by decide, by decide⟩
  · exact ⟨{20, 5, 2}, by decide, by decide⟩
  · exact ⟨{20, 8}, by decide, by decide⟩
  · exact ⟨{20, 8, 1}, by decide, by decide⟩
  · exact ⟨{20, 10}, by decide, by decide⟩
  · exact ⟨{20, 10, 1}, by decide, by decide⟩
  · exact ⟨{20, 10, 2}, by decide, by decide⟩
  · exact ⟨{20, 10, 2, 1}, by decide, by decide⟩
  · exact ⟨{20, 10, 4}, by decide, by decide⟩
  · exact ⟨{20, 10, 5}, by decide, by decide⟩
  · exact ⟨{20, 10, 5, 1}, by decide, by decide⟩
  · exact ⟨{20, 10, 5, 2}, by decide, by decide⟩
  · exact ⟨{20, 10, 8}, by decide, by decide⟩
  · exact ⟨{20, 10, 8, 1}, by decide, by decide⟩
  · exact ⟨{40}, by decide, by decide⟩
  · exact ⟨{40, 1}, by decide, by decide⟩
  · exact ⟨{40, 2}, by decide, by decide⟩
  · exact ⟨{40, 2, 1}, by decide, by decide⟩
  · exact ⟨{40, 4}, by decide, by decide⟩
  · exact ⟨{40, 5}, by decide, by decide⟩
  · exact ⟨{40, 5, 1}, by decide, by decide⟩
  · exact ⟨{40, 5, 2}, by decide, by decide⟩
  · exact ⟨{40, 8}, by decide, by decide⟩
  · exact ⟨{40, 8, 1}, by decide, by decide⟩
  · exact ⟨{40, 10}, by decide, by decide⟩
  · exact ⟨{40, 10, 1}, by decide, by decide⟩
  · exact ⟨{40, 10, 2}, by decide, by decide⟩
  · exact ⟨{40, 10, 2, 1}, by decide, by decide⟩
  · exact ⟨{40, 10, 4}, by decide, by decide⟩
  · exact ⟨{40, 10, 5}, by decide, by decide⟩
  · exact ⟨{40, 10, 5, 1}, by decide, by decide⟩
  · exact ⟨{40, 10, 5, 2}, by decide, by decide⟩
  · exact ⟨{40, 10, 8}, by decide, by decide⟩
  · exact ⟨{40, 10, 8, 1}, by decide, by decide⟩
  · exact ⟨{40, 20}, by decide, by decide⟩
  · exact ⟨{40, 20, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 2}, by decide, by decide⟩
  · exact ⟨{40, 20, 2, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 4}, by decide, by decide⟩
  · exact ⟨{40, 20, 5}, by decide, by decide⟩
  · exact ⟨{40, 20, 5, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 5, 2}, by decide, by decide⟩
  · exact ⟨{40, 20, 8}, by decide, by decide⟩
  · exact ⟨{40, 20, 8, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 10}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 2}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 2, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 4}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 5}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 5, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 5, 2}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 8}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 8, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 8, 2}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 8, 2, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 8, 4}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 8, 5}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 8, 5, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 8, 5, 2}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 8, 5, 2, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 8, 5, 4}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 8, 5, 4, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 8, 5, 4, 2}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 8, 5, 4, 2, 1}, by decide, by decide⟩

theorem practical_42 : IsPractical 42 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 42 = 96 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{3, 1}, by decide, by decide⟩
  · exact ⟨{3, 2}, by decide, by decide⟩
  · exact ⟨{6}, by decide, by decide⟩
  · exact ⟨{7}, by decide, by decide⟩
  · exact ⟨{7, 1}, by decide, by decide⟩
  · exact ⟨{7, 2}, by decide, by decide⟩
  · exact ⟨{7, 3}, by decide, by decide⟩
  · exact ⟨{7, 3, 1}, by decide, by decide⟩
  · exact ⟨{7, 3, 2}, by decide, by decide⟩
  · exact ⟨{7, 6}, by decide, by decide⟩
  · exact ⟨{14}, by decide, by decide⟩
  · exact ⟨{14, 1}, by decide, by decide⟩
  · exact ⟨{14, 2}, by decide, by decide⟩
  · exact ⟨{14, 3}, by decide, by decide⟩
  · exact ⟨{14, 3, 1}, by decide, by decide⟩
  · exact ⟨{14, 3, 2}, by decide, by decide⟩
  · exact ⟨{14, 6}, by decide, by decide⟩
  · exact ⟨{21}, by decide, by decide⟩
  · exact ⟨{21, 1}, by decide, by decide⟩
  · exact ⟨{21, 2}, by decide, by decide⟩
  · exact ⟨{21, 3}, by decide, by decide⟩
  · exact ⟨{21, 3, 1}, by decide, by decide⟩
  · exact ⟨{21, 3, 2}, by decide, by decide⟩
  · exact ⟨{21, 6}, by decide, by decide⟩
  · exact ⟨{21, 7}, by decide, by decide⟩
  · exact ⟨{21, 7, 1}, by decide, by decide⟩
  · exact ⟨{21, 7, 2}, by decide, by decide⟩
  · exact ⟨{21, 7, 3}, by decide, by decide⟩
  · exact ⟨{21, 7, 3, 1}, by decide, by decide⟩
  · exact ⟨{21, 7, 3, 2}, by decide, by decide⟩
  · exact ⟨{21, 7, 6}, by decide, by decide⟩
  · exact ⟨{21, 14}, by decide, by decide⟩
  · exact ⟨{21, 14, 1}, by decide, by decide⟩
  · exact ⟨{21, 14, 2}, by decide, by decide⟩
  · exact ⟨{21, 14, 3}, by decide, by decide⟩
  · exact ⟨{21, 14, 3, 1}, by decide, by decide⟩
  · exact ⟨{21, 14, 3, 2}, by decide, by decide⟩
  · exact ⟨{21, 14, 6}, by decide, by decide⟩
  · exact ⟨{42}, by decide, by decide⟩
  · exact ⟨{42, 1}, by decide, by decide⟩
  · exact ⟨{42, 2}, by decide, by decide⟩
  · exact ⟨{42, 3}, by decide, by decide⟩
  · exact ⟨{42, 3, 1}, by decide, by decide⟩
  · exact ⟨{42, 3, 2}, by decide, by decide⟩
  · exact ⟨{42, 6}, by decide, by decide⟩
  · exact ⟨{42, 7}, by decide, by decide⟩
  · exact ⟨{42, 7, 1}, by decide, by decide⟩
  · exact ⟨{42, 7, 2}, by decide, by decide⟩
  · exact ⟨{42, 7, 3}, by decide, by decide⟩
  · exact ⟨{42, 7, 3, 1}, by decide, by decide⟩
  · exact ⟨{42, 7, 3, 2}, by decide, by decide⟩
  · exact ⟨{42, 7, 6}, by decide, by decide⟩
  · exact ⟨{42, 14}, by decide, by decide⟩
  · exact ⟨{42, 14, 1}, by decide, by decide⟩
  · exact ⟨{42, 14, 2}, by decide, by decide⟩
  · exact ⟨{42, 14, 3}, by decide, by decide⟩
  · exact ⟨{42, 14, 3, 1}, by decide, by decide⟩
  · exact ⟨{42, 14, 3, 2}, by decide, by decide⟩
  · exact ⟨{42, 14, 6}, by decide, by decide⟩
  · exact ⟨{42, 21}, by decide, by decide⟩
  · exact ⟨{42, 21, 1}, by decide, by decide⟩
  · exact ⟨{42, 21, 2}, by decide, by decide⟩
  · exact ⟨{42, 21, 3}, by decide, by decide⟩
  · exact ⟨{42, 21, 3, 1}, by decide, by decide⟩
  · exact ⟨{42, 21, 3, 2}, by decide, by decide⟩
  · exact ⟨{42, 21, 6}, by decide, by decide⟩
  · exact ⟨{42, 21, 7}, by decide, by decide⟩
  · exact ⟨{42, 21, 7, 1}, by decide, by decide⟩
  · exact ⟨{42, 21, 7, 2}, by decide, by decide⟩
  · exact ⟨{42, 21, 7, 3}, by decide, by decide⟩
  · exact ⟨{42, 21, 7, 3, 1}, by decide, by decide⟩
  · exact ⟨{42, 21, 7, 3, 2}, by decide, by decide⟩
  · exact ⟨{42, 21, 7, 6}, by decide, by decide⟩
  · exact ⟨{42, 21, 14}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 1}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 2}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 3}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 3, 1}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 3, 2}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 6}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 7}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 7, 1}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 7, 2}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 7, 3}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 7, 3, 1}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 7, 3, 2}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 7, 6}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 7, 6, 1}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 7, 6, 2}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 7, 6, 3}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 7, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 7, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{42, 21, 14, 7, 6, 3, 2, 1}, by decide, by decide⟩

theorem practical_64 : IsPractical 64 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 64 = 127 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{2, 1}, by decide, by decide⟩
  · exact ⟨{4}, by decide, by decide⟩
  · exact ⟨{4, 1}, by decide, by decide⟩
  · exact ⟨{4, 2}, by decide, by decide⟩
  · exact ⟨{4, 2, 1}, by decide, by decide⟩
  · exact ⟨{8}, by decide, by decide⟩
  · exact ⟨{8, 1}, by decide, by decide⟩
  · exact ⟨{8, 2}, by decide, by decide⟩
  · exact ⟨{8, 2, 1}, by decide, by decide⟩
  · exact ⟨{8, 4}, by decide, by decide⟩
  · exact ⟨{8, 4, 1}, by decide, by decide⟩
  · exact ⟨{8, 4, 2}, by decide, by decide⟩
  · exact ⟨{8, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{16}, by decide, by decide⟩
  · exact ⟨{16, 1}, by decide, by decide⟩
  · exact ⟨{16, 2}, by decide, by decide⟩
  · exact ⟨{16, 2, 1}, by decide, by decide⟩
  · exact ⟨{16, 4}, by decide, by decide⟩
  · exact ⟨{16, 4, 1}, by decide, by decide⟩
  · exact ⟨{16, 4, 2}, by decide, by decide⟩
  · exact ⟨{16, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{16, 8}, by decide, by decide⟩
  · exact ⟨{16, 8, 1}, by decide, by decide⟩
  · exact ⟨{16, 8, 2}, by decide, by decide⟩
  · exact ⟨{16, 8, 2, 1}, by decide, by decide⟩
  · exact ⟨{16, 8, 4}, by decide, by decide⟩
  · exact ⟨{16, 8, 4, 1}, by decide, by decide⟩
  · exact ⟨{16, 8, 4, 2}, by decide, by decide⟩
  · exact ⟨{16, 8, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{32}, by decide, by decide⟩
  · exact ⟨{32, 1}, by decide, by decide⟩
  · exact ⟨{32, 2}, by decide, by decide⟩
  · exact ⟨{32, 2, 1}, by decide, by decide⟩
  · exact ⟨{32, 4}, by decide, by decide⟩
  · exact ⟨{32, 4, 1}, by decide, by decide⟩
  · exact ⟨{32, 4, 2}, by decide, by decide⟩
  · exact ⟨{32, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{32, 8}, by decide, by decide⟩
  · exact ⟨{32, 8, 1}, by decide, by decide⟩
  · exact ⟨{32, 8, 2}, by decide, by decide⟩
  · exact ⟨{32, 8, 2, 1}, by decide, by decide⟩
  · exact ⟨{32, 8, 4}, by decide, by decide⟩
  · exact ⟨{32, 8, 4, 1}, by decide, by decide⟩
  · exact ⟨{32, 8, 4, 2}, by decide, by decide⟩
  · exact ⟨{32, 8, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{32, 16}, by decide, by decide⟩
  · exact ⟨{32, 16, 1}, by decide, by decide⟩
  · exact ⟨{32, 16, 2}, by decide, by decide⟩
  · exact ⟨{32, 16, 2, 1}, by decide, by decide⟩
  · exact ⟨{32, 16, 4}, by decide, by decide⟩
  · exact ⟨{32, 16, 4, 1}, by decide, by decide⟩
  · exact ⟨{32, 16, 4, 2}, by decide, by decide⟩
  · exact ⟨{32, 16, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{32, 16, 8}, by decide, by decide⟩
  · exact ⟨{32, 16, 8, 1}, by decide, by decide⟩
  · exact ⟨{32, 16, 8, 2}, by decide, by decide⟩
  · exact ⟨{32, 16, 8, 2, 1}, by decide, by decide⟩
  · exact ⟨{32, 16, 8, 4}, by decide, by decide⟩
  · exact ⟨{32, 16, 8, 4, 1}, by decide, by decide⟩
  · exact ⟨{32, 16, 8, 4, 2}, by decide, by decide⟩
  · exact ⟨{32, 16, 8, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{64}, by decide, by decide⟩
  · exact ⟨{64, 1}, by decide, by decide⟩
  · exact ⟨{64, 2}, by decide, by decide⟩
  · exact ⟨{64, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 4}, by decide, by decide⟩
  · exact ⟨{64, 4, 1}, by decide, by decide⟩
  · exact ⟨{64, 4, 2}, by decide, by decide⟩
  · exact ⟨{64, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 8}, by decide, by decide⟩
  · exact ⟨{64, 8, 1}, by decide, by decide⟩
  · exact ⟨{64, 8, 2}, by decide, by decide⟩
  · exact ⟨{64, 8, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 8, 4}, by decide, by decide⟩
  · exact ⟨{64, 8, 4, 1}, by decide, by decide⟩
  · exact ⟨{64, 8, 4, 2}, by decide, by decide⟩
  · exact ⟨{64, 8, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 16}, by decide, by decide⟩
  · exact ⟨{64, 16, 1}, by decide, by decide⟩
  · exact ⟨{64, 16, 2}, by decide, by decide⟩
  · exact ⟨{64, 16, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 16, 4}, by decide, by decide⟩
  · exact ⟨{64, 16, 4, 1}, by decide, by decide⟩
  · exact ⟨{64, 16, 4, 2}, by decide, by decide⟩
  · exact ⟨{64, 16, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 16, 8}, by decide, by decide⟩
  · exact ⟨{64, 16, 8, 1}, by decide, by decide⟩
  · exact ⟨{64, 16, 8, 2}, by decide, by decide⟩
  · exact ⟨{64, 16, 8, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 16, 8, 4}, by decide, by decide⟩
  · exact ⟨{64, 16, 8, 4, 1}, by decide, by decide⟩
  · exact ⟨{64, 16, 8, 4, 2}, by decide, by decide⟩
  · exact ⟨{64, 16, 8, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 32}, by decide, by decide⟩
  · exact ⟨{64, 32, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 2}, by decide, by decide⟩
  · exact ⟨{64, 32, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 4}, by decide, by decide⟩
  · exact ⟨{64, 32, 4, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 4, 2}, by decide, by decide⟩
  · exact ⟨{64, 32, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 8}, by decide, by decide⟩
  · exact ⟨{64, 32, 8, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 8, 2}, by decide, by decide⟩
  · exact ⟨{64, 32, 8, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 8, 4}, by decide, by decide⟩
  · exact ⟨{64, 32, 8, 4, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 8, 4, 2}, by decide, by decide⟩
  · exact ⟨{64, 32, 8, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 16}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 2}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 4}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 4, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 4, 2}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 4, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 8}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 8, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 8, 2}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 8, 2, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 8, 4}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 8, 4, 1}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 8, 4, 2}, by decide, by decide⟩
  · exact ⟨{64, 32, 16, 8, 4, 2, 1}, by decide, by decide⟩

theorem practical_66 : IsPractical 66 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 66 = 144 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{3, 1}, by decide, by decide⟩
  · exact ⟨{3, 2}, by decide, by decide⟩
  · exact ⟨{6}, by decide, by decide⟩
  · exact ⟨{6, 1}, by decide, by decide⟩
  · exact ⟨{6, 2}, by decide, by decide⟩
  · exact ⟨{6, 3}, by decide, by decide⟩
  · exact ⟨{6, 3, 1}, by decide, by decide⟩
  · exact ⟨{11}, by decide, by decide⟩
  · exact ⟨{11, 1}, by decide, by decide⟩
  · exact ⟨{11, 2}, by decide, by decide⟩
  · exact ⟨{11, 3}, by decide, by decide⟩
  · exact ⟨{11, 3, 1}, by decide, by decide⟩
  · exact ⟨{11, 3, 2}, by decide, by decide⟩
  · exact ⟨{11, 6}, by decide, by decide⟩
  · exact ⟨{11, 6, 1}, by decide, by decide⟩
  · exact ⟨{11, 6, 2}, by decide, by decide⟩
  · exact ⟨{11, 6, 3}, by decide, by decide⟩
  · exact ⟨{11, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{22}, by decide, by decide⟩
  · exact ⟨{22, 1}, by decide, by decide⟩
  · exact ⟨{22, 2}, by decide, by decide⟩
  · exact ⟨{22, 3}, by decide, by decide⟩
  · exact ⟨{22, 3, 1}, by decide, by decide⟩
  · exact ⟨{22, 3, 2}, by decide, by decide⟩
  · exact ⟨{22, 6}, by decide, by decide⟩
  · exact ⟨{22, 6, 1}, by decide, by decide⟩
  · exact ⟨{22, 6, 2}, by decide, by decide⟩
  · exact ⟨{22, 6, 3}, by decide, by decide⟩
  · exact ⟨{22, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{33}, by decide, by decide⟩
  · exact ⟨{33, 1}, by decide, by decide⟩
  · exact ⟨{33, 2}, by decide, by decide⟩
  · exact ⟨{33, 3}, by decide, by decide⟩
  · exact ⟨{33, 3, 1}, by decide, by decide⟩
  · exact ⟨{33, 3, 2}, by decide, by decide⟩
  · exact ⟨{33, 6}, by decide, by decide⟩
  · exact ⟨{33, 6, 1}, by decide, by decide⟩
  · exact ⟨{33, 6, 2}, by decide, by decide⟩
  · exact ⟨{33, 6, 3}, by decide, by decide⟩
  · exact ⟨{33, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{33, 11}, by decide, by decide⟩
  · exact ⟨{33, 11, 1}, by decide, by decide⟩
  · exact ⟨{33, 11, 2}, by decide, by decide⟩
  · exact ⟨{33, 11, 3}, by decide, by decide⟩
  · exact ⟨{33, 11, 3, 1}, by decide, by decide⟩
  · exact ⟨{33, 11, 3, 2}, by decide, by decide⟩
  · exact ⟨{33, 11, 6}, by decide, by decide⟩
  · exact ⟨{33, 11, 6, 1}, by decide, by decide⟩
  · exact ⟨{33, 11, 6, 2}, by decide, by decide⟩
  · exact ⟨{33, 11, 6, 3}, by decide, by decide⟩
  · exact ⟨{33, 11, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{33, 22}, by decide, by decide⟩
  · exact ⟨{33, 22, 1}, by decide, by decide⟩
  · exact ⟨{33, 22, 2}, by decide, by decide⟩
  · exact ⟨{33, 22, 3}, by decide, by decide⟩
  · exact ⟨{33, 22, 3, 1}, by decide, by decide⟩
  · exact ⟨{33, 22, 3, 2}, by decide, by decide⟩
  · exact ⟨{33, 22, 6}, by decide, by decide⟩
  · exact ⟨{33, 22, 6, 1}, by decide, by decide⟩
  · exact ⟨{33, 22, 6, 2}, by decide, by decide⟩
  · exact ⟨{33, 22, 6, 3}, by decide, by decide⟩
  · exact ⟨{33, 22, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{66}, by decide, by decide⟩
  · exact ⟨{66, 1}, by decide, by decide⟩
  · exact ⟨{66, 2}, by decide, by decide⟩
  · exact ⟨{66, 3}, by decide, by decide⟩
  · exact ⟨{66, 3, 1}, by decide, by decide⟩
  · exact ⟨{66, 3, 2}, by decide, by decide⟩
  · exact ⟨{66, 6}, by decide, by decide⟩
  · exact ⟨{66, 6, 1}, by decide, by decide⟩
  · exact ⟨{66, 6, 2}, by decide, by decide⟩
  · exact ⟨{66, 6, 3}, by decide, by decide⟩
  · exact ⟨{66, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{66, 11}, by decide, by decide⟩
  · exact ⟨{66, 11, 1}, by decide, by decide⟩
  · exact ⟨{66, 11, 2}, by decide, by decide⟩
  · exact ⟨{66, 11, 3}, by decide, by decide⟩
  · exact ⟨{66, 11, 3, 1}, by decide, by decide⟩
  · exact ⟨{66, 11, 3, 2}, by decide, by decide⟩
  · exact ⟨{66, 11, 6}, by decide, by decide⟩
  · exact ⟨{66, 11, 6, 1}, by decide, by decide⟩
  · exact ⟨{66, 11, 6, 2}, by decide, by decide⟩
  · exact ⟨{66, 11, 6, 3}, by decide, by decide⟩
  · exact ⟨{66, 11, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{66, 22}, by decide, by decide⟩
  · exact ⟨{66, 22, 1}, by decide, by decide⟩
  · exact ⟨{66, 22, 2}, by decide, by decide⟩
  · exact ⟨{66, 22, 3}, by decide, by decide⟩
  · exact ⟨{66, 22, 3, 1}, by decide, by decide⟩
  · exact ⟨{66, 22, 3, 2}, by decide, by decide⟩
  · exact ⟨{66, 22, 6}, by decide, by decide⟩
  · exact ⟨{66, 22, 6, 1}, by decide, by decide⟩
  · exact ⟨{66, 22, 6, 2}, by decide, by decide⟩
  · exact ⟨{66, 22, 6, 3}, by decide, by decide⟩
  · exact ⟨{66, 22, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{66, 33}, by decide, by decide⟩
  · exact ⟨{66, 33, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 2}, by decide, by decide⟩
  · exact ⟨{66, 33, 3}, by decide, by decide⟩
  · exact ⟨{66, 33, 3, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 3, 2}, by decide, by decide⟩
  · exact ⟨{66, 33, 6}, by decide, by decide⟩
  · exact ⟨{66, 33, 6, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 6, 2}, by decide, by decide⟩
  · exact ⟨{66, 33, 6, 3}, by decide, by decide⟩
  · exact ⟨{66, 33, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 11}, by decide, by decide⟩
  · exact ⟨{66, 33, 11, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 11, 2}, by decide, by decide⟩
  · exact ⟨{66, 33, 11, 3}, by decide, by decide⟩
  · exact ⟨{66, 33, 11, 3, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 11, 3, 2}, by decide, by decide⟩
  · exact ⟨{66, 33, 11, 6}, by decide, by decide⟩
  · exact ⟨{66, 33, 11, 6, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 11, 6, 2}, by decide, by decide⟩
  · exact ⟨{66, 33, 11, 6, 3}, by decide, by decide⟩
  · exact ⟨{66, 33, 11, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 22}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 2}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 3}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 3, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 3, 2}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 6}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 6, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 6, 2}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 6, 3}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 11}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 11, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 11, 2}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 11, 3}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 11, 3, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 11, 3, 2}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 11, 6}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 11, 6, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 11, 6, 2}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 11, 6, 3}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 11, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 11, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{66, 33, 22, 11, 6, 3, 2, 1}, by decide, by decide⟩

theorem practical_78 : IsPractical 78 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 78 = 168 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{3, 1}, by decide, by decide⟩
  · exact ⟨{3, 2}, by decide, by decide⟩
  · exact ⟨{6}, by decide, by decide⟩
  · exact ⟨{6, 1}, by decide, by decide⟩
  · exact ⟨{6, 2}, by decide, by decide⟩
  · exact ⟨{6, 3}, by decide, by decide⟩
  · exact ⟨{6, 3, 1}, by decide, by decide⟩
  · exact ⟨{6, 3, 2}, by decide, by decide⟩
  · exact ⟨{6, 3, 2, 1}, by decide, by decide⟩
  · exact ⟨{13}, by decide, by decide⟩
  · exact ⟨{13, 1}, by decide, by decide⟩
  · exact ⟨{13, 2}, by decide, by decide⟩
  · exact ⟨{13, 3}, by decide, by decide⟩
  · exact ⟨{13, 3, 1}, by decide, by decide⟩
  · exact ⟨{13, 3, 2}, by decide, by decide⟩
  · exact ⟨{13, 6}, by decide, by decide⟩
  · exact ⟨{13, 6, 1}, by decide, by decide⟩
  · exact ⟨{13, 6, 2}, by decide, by decide⟩
  · exact ⟨{13, 6, 3}, by decide, by decide⟩
  · exact ⟨{13, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{13, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{13, 6, 3, 2, 1}, by decide, by decide⟩
  · exact ⟨{26}, by decide, by decide⟩
  · exact ⟨{26, 1}, by decide, by decide⟩
  · exact ⟨{26, 2}, by decide, by decide⟩
  · exact ⟨{26, 3}, by decide, by decide⟩
  · exact ⟨{26, 3, 1}, by decide, by decide⟩
  · exact ⟨{26, 3, 2}, by decide, by decide⟩
  · exact ⟨{26, 6}, by decide, by decide⟩
  · exact ⟨{26, 6, 1}, by decide, by decide⟩
  · exact ⟨{26, 6, 2}, by decide, by decide⟩
  · exact ⟨{26, 6, 3}, by decide, by decide⟩
  · exact ⟨{26, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{26, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{26, 6, 3, 2, 1}, by decide, by decide⟩
  · exact ⟨{39}, by decide, by decide⟩
  · exact ⟨{39, 1}, by decide, by decide⟩
  · exact ⟨{39, 2}, by decide, by decide⟩
  · exact ⟨{39, 3}, by decide, by decide⟩
  · exact ⟨{39, 3, 1}, by decide, by decide⟩
  · exact ⟨{39, 3, 2}, by decide, by decide⟩
  · exact ⟨{39, 6}, by decide, by decide⟩
  · exact ⟨{39, 6, 1}, by decide, by decide⟩
  · exact ⟨{39, 6, 2}, by decide, by decide⟩
  · exact ⟨{39, 6, 3}, by decide, by decide⟩
  · exact ⟨{39, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{39, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{39, 6, 3, 2, 1}, by decide, by decide⟩
  · exact ⟨{39, 13}, by decide, by decide⟩
  · exact ⟨{39, 13, 1}, by decide, by decide⟩
  · exact ⟨{39, 13, 2}, by decide, by decide⟩
  · exact ⟨{39, 13, 3}, by decide, by decide⟩
  · exact ⟨{39, 13, 3, 1}, by decide, by decide⟩
  · exact ⟨{39, 13, 3, 2}, by decide, by decide⟩
  · exact ⟨{39, 13, 6}, by decide, by decide⟩
  · exact ⟨{39, 13, 6, 1}, by decide, by decide⟩
  · exact ⟨{39, 13, 6, 2}, by decide, by decide⟩
  · exact ⟨{39, 13, 6, 3}, by decide, by decide⟩
  · exact ⟨{39, 13, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{39, 13, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{39, 13, 6, 3, 2, 1}, by decide, by decide⟩
  · exact ⟨{39, 26}, by decide, by decide⟩
  · exact ⟨{39, 26, 1}, by decide, by decide⟩
  · exact ⟨{39, 26, 2}, by decide, by decide⟩
  · exact ⟨{39, 26, 3}, by decide, by decide⟩
  · exact ⟨{39, 26, 3, 1}, by decide, by decide⟩
  · exact ⟨{39, 26, 3, 2}, by decide, by decide⟩
  · exact ⟨{39, 26, 6}, by decide, by decide⟩
  · exact ⟨{39, 26, 6, 1}, by decide, by decide⟩
  · exact ⟨{39, 26, 6, 2}, by decide, by decide⟩
  · exact ⟨{39, 26, 6, 3}, by decide, by decide⟩
  · exact ⟨{39, 26, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{39, 26, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{39, 26, 6, 3, 2, 1}, by decide, by decide⟩
  · exact ⟨{78}, by decide, by decide⟩
  · exact ⟨{78, 1}, by decide, by decide⟩
  · exact ⟨{78, 2}, by decide, by decide⟩
  · exact ⟨{78, 3}, by decide, by decide⟩
  · exact ⟨{78, 3, 1}, by decide, by decide⟩
  · exact ⟨{78, 3, 2}, by decide, by decide⟩
  · exact ⟨{78, 6}, by decide, by decide⟩
  · exact ⟨{78, 6, 1}, by decide, by decide⟩
  · exact ⟨{78, 6, 2}, by decide, by decide⟩
  · exact ⟨{78, 6, 3}, by decide, by decide⟩
  · exact ⟨{78, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{78, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{78, 6, 3, 2, 1}, by decide, by decide⟩
  · exact ⟨{78, 13}, by decide, by decide⟩
  · exact ⟨{78, 13, 1}, by decide, by decide⟩
  · exact ⟨{78, 13, 2}, by decide, by decide⟩
  · exact ⟨{78, 13, 3}, by decide, by decide⟩
  · exact ⟨{78, 13, 3, 1}, by decide, by decide⟩
  · exact ⟨{78, 13, 3, 2}, by decide, by decide⟩
  · exact ⟨{78, 13, 6}, by decide, by decide⟩
  · exact ⟨{78, 13, 6, 1}, by decide, by decide⟩
  · exact ⟨{78, 13, 6, 2}, by decide, by decide⟩
  · exact ⟨{78, 13, 6, 3}, by decide, by decide⟩
  · exact ⟨{78, 13, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{78, 13, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{78, 13, 6, 3, 2, 1}, by decide, by decide⟩
  · exact ⟨{78, 26}, by decide, by decide⟩
  · exact ⟨{78, 26, 1}, by decide, by decide⟩
  · exact ⟨{78, 26, 2}, by decide, by decide⟩
  · exact ⟨{78, 26, 3}, by decide, by decide⟩
  · exact ⟨{78, 26, 3, 1}, by decide, by decide⟩
  · exact ⟨{78, 26, 3, 2}, by decide, by decide⟩
  · exact ⟨{78, 26, 6}, by decide, by decide⟩
  · exact ⟨{78, 26, 6, 1}, by decide, by decide⟩
  · exact ⟨{78, 26, 6, 2}, by decide, by decide⟩
  · exact ⟨{78, 26, 6, 3}, by decide, by decide⟩
  · exact ⟨{78, 26, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{78, 26, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{78, 26, 6, 3, 2, 1}, by decide, by decide⟩
  · exact ⟨{78, 39}, by decide, by decide⟩
  · exact ⟨{78, 39, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 3}, by decide, by decide⟩
  · exact ⟨{78, 39, 3, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 3, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 6}, by decide, by decide⟩
  · exact ⟨{78, 39, 6, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 6, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 6, 3}, by decide, by decide⟩
  · exact ⟨{78, 39, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 6, 3, 2, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 13}, by decide, by decide⟩
  · exact ⟨{78, 39, 13, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 13, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 13, 3}, by decide, by decide⟩
  · exact ⟨{78, 39, 13, 3, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 13, 3, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 13, 6}, by decide, by decide⟩
  · exact ⟨{78, 39, 13, 6, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 13, 6, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 13, 6, 3}, by decide, by decide⟩
  · exact ⟨{78, 39, 13, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 13, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 13, 6, 3, 2, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 26}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 3}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 3, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 3, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 6}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 6, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 6, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 6, 3}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 6, 3, 2, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 13}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 13, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 13, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 13, 3}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 13, 3, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 13, 3, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 13, 6}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 13, 6, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 13, 6, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 13, 6, 3}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 13, 6, 3, 1}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 13, 6, 3, 2}, by decide, by decide⟩
  · exact ⟨{78, 39, 26, 13, 6, 3, 2, 1}, by decide, by decide⟩

theorem practical_80 : IsPractical 80 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hs : ArithmeticFunction.sigma 1 80 = 186 := by decide
  rw [hs] at hk
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{2, 1}, by decide, by decide⟩
  · exact ⟨{4}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{5, 1}, by decide, by decide⟩
  · exact ⟨{5, 2}, by decide, by decide⟩
  · exact ⟨{8}, by decide, by decide⟩
  · exact ⟨{8, 1}, by decide, by decide⟩
  · exact ⟨{10}, by decide, by decide⟩
  · exact ⟨{10, 1}, by decide, by decide⟩
  · exact ⟨{10, 2}, by decide, by decide⟩
  · exact ⟨{10, 2, 1}, by decide, by decide⟩
  · exact ⟨{10, 4}, by decide, by decide⟩
  · exact ⟨{10, 5}, by decide, by decide⟩
  · exact ⟨{16}, by decide, by decide⟩
  · exact ⟨{16, 1}, by decide, by decide⟩
  · exact ⟨{16, 2}, by decide, by decide⟩
  · exact ⟨{16, 2, 1}, by decide, by decide⟩
  · exact ⟨{20}, by decide, by decide⟩
  · exact ⟨{20, 1}, by decide, by decide⟩
  · exact ⟨{20, 2}, by decide, by decide⟩
  · exact ⟨{20, 2, 1}, by decide, by decide⟩
  · exact ⟨{20, 4}, by decide, by decide⟩
  · exact ⟨{20, 5}, by decide, by decide⟩
  · exact ⟨{20, 5, 1}, by decide, by decide⟩
  · exact ⟨{20, 5, 2}, by decide, by decide⟩
  · exact ⟨{20, 8}, by decide, by decide⟩
  · exact ⟨{20, 8, 1}, by decide, by decide⟩
  · exact ⟨{20, 10}, by decide, by decide⟩
  · exact ⟨{20, 10, 1}, by decide, by decide⟩
  · exact ⟨{20, 10, 2}, by decide, by decide⟩
  · exact ⟨{20, 10, 2, 1}, by decide, by decide⟩
  · exact ⟨{20, 10, 4}, by decide, by decide⟩
  · exact ⟨{20, 10, 5}, by decide, by decide⟩
  · exact ⟨{20, 16}, by decide, by decide⟩
  · exact ⟨{20, 16, 1}, by decide, by decide⟩
  · exact ⟨{20, 16, 2}, by decide, by decide⟩
  · exact ⟨{20, 16, 2, 1}, by decide, by decide⟩
  · exact ⟨{40}, by decide, by decide⟩
  · exact ⟨{40, 1}, by decide, by decide⟩
  · exact ⟨{40, 2}, by decide, by decide⟩
  · exact ⟨{40, 2, 1}, by decide, by decide⟩
  · exact ⟨{40, 4}, by decide, by decide⟩
  · exact ⟨{40, 5}, by decide, by decide⟩
  · exact ⟨{40, 5, 1}, by decide, by decide⟩
  · exact ⟨{40, 5, 2}, by decide, by decide⟩
  · exact ⟨{40, 8}, by decide, by decide⟩
  · exact ⟨{40, 8, 1}, by decide, by decide⟩
  · exact ⟨{40, 10}, by decide, by decide⟩
  · exact ⟨{40, 10, 1}, by decide, by decide⟩
  · exact ⟨{40, 10, 2}, by decide, by decide⟩
  · exact ⟨{40, 10, 2, 1}, by decide, by decide⟩
  · exact ⟨{40, 10, 4}, by decide, by decide⟩
  · exact ⟨{40, 10, 5}, by decide, by decide⟩
  · exact ⟨{40, 16}, by decide, by decide⟩
  · exact ⟨{40, 16, 1}, by decide, by decide⟩
  · exact ⟨{40, 16, 2}, by decide, by decide⟩
  · exact ⟨{40, 16, 2, 1}, by decide, by decide⟩
  · exact ⟨{40, 20}, by decide, by decide⟩
  · exact ⟨{40, 20, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 2}, by decide, by decide⟩
  · exact ⟨{40, 20, 2, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 4}, by decide, by decide⟩
  · exact ⟨{40, 20, 5}, by decide, by decide⟩
  · exact ⟨{40, 20, 5, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 5, 2}, by decide, by decide⟩
  · exact ⟨{40, 20, 8}, by decide, by decide⟩
  · exact ⟨{40, 20, 8, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 10}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 2}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 2, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 4}, by decide, by decide⟩
  · exact ⟨{40, 20, 10, 5}, by decide, by decide⟩
  · exact ⟨{40, 20, 16}, by decide, by decide⟩
  · exact ⟨{40, 20, 16, 1}, by decide, by decide⟩
  · exact ⟨{40, 20, 16, 2}, by decide, by decide⟩
  · exact ⟨{40, 20, 16, 2, 1}, by decide, by decide⟩
  · exact ⟨{80}, by decide, by decide⟩
  · exact ⟨{80, 1}, by decide, by decide⟩
  · exact ⟨{80, 2}, by decide, by decide⟩
  · exact ⟨{80, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 4}, by decide, by decide⟩
  · exact ⟨{80, 5}, by decide, by decide⟩
  · exact ⟨{80, 5, 1}, by decide, by decide⟩
  · exact ⟨{80, 5, 2}, by decide, by decide⟩
  · exact ⟨{80, 8}, by decide, by decide⟩
  · exact ⟨{80, 8, 1}, by decide, by decide⟩
  · exact ⟨{80, 10}, by decide, by decide⟩
  · exact ⟨{80, 10, 1}, by decide, by decide⟩
  · exact ⟨{80, 10, 2}, by decide, by decide⟩
  · exact ⟨{80, 10, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 10, 4}, by decide, by decide⟩
  · exact ⟨{80, 10, 5}, by decide, by decide⟩
  · exact ⟨{80, 16}, by decide, by decide⟩
  · exact ⟨{80, 16, 1}, by decide, by decide⟩
  · exact ⟨{80, 16, 2}, by decide, by decide⟩
  · exact ⟨{80, 16, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 20}, by decide, by decide⟩
  · exact ⟨{80, 20, 1}, by decide, by decide⟩
  · exact ⟨{80, 20, 2}, by decide, by decide⟩
  · exact ⟨{80, 20, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 20, 4}, by decide, by decide⟩
  · exact ⟨{80, 20, 5}, by decide, by decide⟩
  · exact ⟨{80, 20, 5, 1}, by decide, by decide⟩
  · exact ⟨{80, 20, 5, 2}, by decide, by decide⟩
  · exact ⟨{80, 20, 8}, by decide, by decide⟩
  · exact ⟨{80, 20, 8, 1}, by decide, by decide⟩
  · exact ⟨{80, 20, 10}, by decide, by decide⟩
  · exact ⟨{80, 20, 10, 1}, by decide, by decide⟩
  · exact ⟨{80, 20, 10, 2}, by decide, by decide⟩
  · exact ⟨{80, 20, 10, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 20, 10, 4}, by decide, by decide⟩
  · exact ⟨{80, 20, 10, 5}, by decide, by decide⟩
  · exact ⟨{80, 20, 16}, by decide, by decide⟩
  · exact ⟨{80, 20, 16, 1}, by decide, by decide⟩
  · exact ⟨{80, 20, 16, 2}, by decide, by decide⟩
  · exact ⟨{80, 20, 16, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 40}, by decide, by decide⟩
  · exact ⟨{80, 40, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 2}, by decide, by decide⟩
  · exact ⟨{80, 40, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 4}, by decide, by decide⟩
  · exact ⟨{80, 40, 5}, by decide, by decide⟩
  · exact ⟨{80, 40, 5, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 5, 2}, by decide, by decide⟩
  · exact ⟨{80, 40, 8}, by decide, by decide⟩
  · exact ⟨{80, 40, 8, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 10}, by decide, by decide⟩
  · exact ⟨{80, 40, 10, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 10, 2}, by decide, by decide⟩
  · exact ⟨{80, 40, 10, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 10, 4}, by decide, by decide⟩
  · exact ⟨{80, 40, 10, 5}, by decide, by decide⟩
  · exact ⟨{80, 40, 16}, by decide, by decide⟩
  · exact ⟨{80, 40, 16, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 16, 2}, by decide, by decide⟩
  · exact ⟨{80, 40, 16, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 2}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 4}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 5}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 5, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 5, 2}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 8}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 8, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 10}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 10, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 10, 2}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 10, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 10, 4}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 10, 5}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 2}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 4}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 5}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 5, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 5, 2}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 8}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 8, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 2}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 4}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 5}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 5, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 5, 2}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 8}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 8, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 8, 2}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 8, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 8, 4}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 8, 5}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 8, 5, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 8, 5, 2}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 8, 5, 2, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 8, 5, 4}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 8, 5, 4, 1}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 8, 5, 4, 2}, by decide, by decide⟩
  · exact ⟨{80, 40, 20, 16, 10, 8, 5, 4, 2, 1}, by decide, by decide⟩

/-- Every `3 ≤ n ≤ 397`, by explicit witnesses. -/
theorem small : ∀ n : ℕ, 3 ≤ n → n ≤ 397 →
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q + 2) ∧ 2 * n - 1 = p + q := by
  intro n h0 h1
  interval_cases n
  · exact ⟨3, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨5, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨7, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨7, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨11, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨13, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨13, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨17, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨19, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨19, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨23, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨23, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨23, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨29, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨31, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨31, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨31, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨37, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨37, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨41, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨43, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨43, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨47, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨47, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨47, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨53, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨53, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨53, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨59, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨61, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨61, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨61, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨67, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨67, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨71, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨73, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨73, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨73, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨79, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨79, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨83, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨83, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨83, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨89, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨89, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨89, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨79, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨97, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨97, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨101, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨103, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨103, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨107, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨109, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨109, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨113, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨113, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨113, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨103, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨107, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨109, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨109, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨127, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨127, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨131, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨131, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨131, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨137, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨139, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨139, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨139, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨131, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨131, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨149, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨151, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨151, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨151, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨157, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨157, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨157, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨163, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨163, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨167, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨167, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨167, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨173, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨173, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨173, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨179, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨181, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨181, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨181, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨173, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨173, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨191, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨193, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨193, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨197, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨199, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨199, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨199, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨191, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨193, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨193, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨211, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨211, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨211, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨191, 28, by norm_num, practical_28, practical_30, by norm_num⟩
  · exact ⟨193, 28, by norm_num, practical_28, practical_30, by norm_num⟩
  · exact ⟨193, 30, by norm_num, practical_30, practical_32, by norm_num⟩
  · exact ⟨223, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨223, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨227, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨229, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨229, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨233, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨233, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨233, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨239, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨241, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨241, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨241, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨233, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨233, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨251, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨251, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨251, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨257, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨257, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨257, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨263, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨263, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨263, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨269, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨271, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨271, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨271, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨277, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨277, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨281, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨283, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨283, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨283, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨263, 28, by norm_num, practical_28, practical_30, by norm_num⟩
  · exact ⟨277, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨293, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨293, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨293, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨283, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨263, 40, by norm_num, practical_40, practical_42, by norm_num⟩
  · exact ⟨277, 28, by norm_num, practical_28, practical_30, by norm_num⟩
  · exact ⟨277, 30, by norm_num, practical_30, practical_32, by norm_num⟩
  · exact ⟨307, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨307, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨311, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨313, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨313, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨317, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨317, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨317, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨307, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨311, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨313, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨313, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨331, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨331, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨331, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨337, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨337, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨337, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨317, 28, by norm_num, practical_28, practical_30, by norm_num⟩
  · exact ⟨331, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨347, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨349, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨349, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨353, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨353, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨353, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨359, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨359, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨359, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨349, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨367, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨367, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨367, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨373, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨373, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨373, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨379, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨379, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨383, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨383, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨383, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨389, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨389, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨389, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨379, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨397, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨397, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨401, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨401, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨401, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨379, 30, by norm_num, practical_30, practical_32, by norm_num⟩
  · exact ⟨409, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨409, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨409, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨401, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨401, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨419, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨421, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨421, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨421, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨401, 28, by norm_num, practical_28, practical_30, by norm_num⟩
  · exact ⟨401, 30, by norm_num, practical_30, practical_32, by norm_num⟩
  · exact ⟨431, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨433, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨433, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨433, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨439, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨439, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨443, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨443, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨443, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨449, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨449, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨449, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨439, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨457, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨457, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨461, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨463, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨463, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨467, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨467, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨467, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨457, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨461, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨463, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨479, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨479, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨479, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨457, 30, by norm_num, practical_30, practical_32, by norm_num⟩
  · exact ⟨487, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨487, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨491, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨491, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨491, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨421, 78, by norm_num, practical_78, practical_80, by norm_num⟩
  · exact ⟨499, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨499, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨503, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨503, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨503, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨509, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨509, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨509, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨499, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨503, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨503, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨521, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨523, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨523, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨523, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨503, 28, by norm_num, practical_28, practical_30, by norm_num⟩
  · exact ⟨503, 30, by norm_num, practical_30, practical_32, by norm_num⟩
  · exact ⟨457, 78, by norm_num, practical_78, practical_80, by norm_num⟩
  · exact ⟨521, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨523, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨523, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨541, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨541, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨541, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨547, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨547, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨547, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨491, 64, by norm_num, practical_64, practical_66, by norm_num⟩
  · exact ⟨541, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨557, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨557, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨557, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨563, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨563, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨563, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨569, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨571, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨571, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨571, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨577, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨577, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨577, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨569, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨571, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨587, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨587, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨587, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨593, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨593, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨593, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨599, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨601, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨601, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨601, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨607, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨607, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨607, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨613, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨613, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨617, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨619, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨619, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨619, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨599, 28, by norm_num, practical_28, practical_30, by norm_num⟩
  · exact ⟨613, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨613, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨631, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨631, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨631, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨599, 40, by norm_num, practical_40, practical_42, by norm_num⟩
  · exact ⟨613, 28, by norm_num, practical_28, practical_30, by norm_num⟩
  · exact ⟨641, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨643, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨643, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨647, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨647, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨647, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨653, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨653, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨653, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨659, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨661, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨661, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨661, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨653, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨653, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨643, 30, by norm_num, practical_30, practical_32, by norm_num⟩
  · exact ⟨673, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨673, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨677, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨677, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨677, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨683, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨683, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨683, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨673, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨691, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨691, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨691, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨683, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨683, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨701, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨701, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨701, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨691, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨709, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨709, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨709, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨701, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨701, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨719, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨719, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨719, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨709, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨727, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨727, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨727, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨733, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨733, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨733, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨739, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨739, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨743, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨743, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨743, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨733, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨751, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨751, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨751, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨757, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨757, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨761, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨761, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨761, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨751, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨769, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨769, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨773, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨773, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨773, 6, by norm_num, practical_6, practical_8, by norm_num⟩
  · exact ⟨751, 30, by norm_num, practical_30, practical_32, by norm_num⟩
  · exact ⟨743, 40, by norm_num, practical_40, practical_42, by norm_num⟩
  · exact ⟨769, 16, by norm_num, practical_16, practical_18, by norm_num⟩
  · exact ⟨769, 18, by norm_num, practical_18, practical_20, by norm_num⟩
  · exact ⟨787, 2, by norm_num, practical_2, practical_4, by norm_num⟩
  · exact ⟨787, 4, by norm_num, practical_4, practical_6, by norm_num⟩
  · exact ⟨787, 6, by norm_num, practical_6, practical_8, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a208243.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 397 n with hl | hs
  · rcases Nat.even_or_odd n with he | ho
    · exact h1 n hl he
    · exact h2 n hl ho
  · exact small n hn hs

end OMA.R_oeis_a208243_R1
