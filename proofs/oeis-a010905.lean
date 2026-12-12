import OMAStatements.S_oeis_a010905

-- Following @ivillar's quadratic invariant in the upstream proof
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a010905.lean
-- Keep the rounded recurrence together with the invariant in one induction.
open OMA.S_oeis_a010905

theorem OMA.solution : type_of% @OMA.S_oeis_a010905.main := by
  have K (n : ℕ) : (4 : ℚ) ≤ a n ∧ (a n : ℚ) ≤ a (n+1) ∧
      (a (n+1) : ℚ)^2 - (4 : ℚ) * a n * a (n+1) + (a n : ℚ)^2 = 1 ∧
      a (n+2) = 4 * a (n+1) - a n := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      obtain ⟨x, y, h, e⟩ := ih
      have hy := x.trans y
      rw [show a (n.succ+2) = ⌊(a (n+2) : ℚ)^2 / a (n+1) + 1/2⌋ from rfl, e]
      push_cast
      refine ⟨hy, by linarith, by linarith, ?_⟩
      rw [Int.floor_eq_iff, div_add' _ _ _ (by positivity),
        le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
      push_cast
      constructor <;> linarith
  rintro (_|_|n) hn
  · omega
  · omega
  exact (K n).2.2.2
