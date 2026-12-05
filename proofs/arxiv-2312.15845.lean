import OMAStatements.S_arxiv_2312_15845
import Mathlib

/-!
Closed form by induction: for every n, the sum over Ico 1 (n+1) equals
260/27 - (36 (n+1)^2 + 312 (n+1) + 692)/27 * (1/4)^(n+1), which is at most 260/27 < 14.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15845.main := by
  have key : ∀ n : ℕ, (∑ t ∈ Finset.Ico 1 (n + 1), ((t : ℝ) + 4) ^ 2 * (1 / 4 : ℝ) ^ t) =
      260 / 27 - (36 * ((n : ℝ) + 1) ^ 2 + 312 * ((n : ℝ) + 1) + 692) / 27 * (1 / 4 : ℝ) ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), ih, pow_succ]
      push_cast
      ring
  intro T
  rcases T with _ | n
  · simp
  · rw [key n]
    have h : 0 ≤ (36 * ((n : ℝ) + 1) ^ 2 + 312 * ((n : ℝ) + 1) + 692) / 27 * (1 / 4 : ℝ) ^ (n + 1) := by
      positivity
    linarith
