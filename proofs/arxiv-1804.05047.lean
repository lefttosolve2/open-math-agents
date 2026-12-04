import OMAStatements.S_arxiv_1804_05047
import Mathlib

open OMA.S_arxiv_1804_05047

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05047.main := by
  intro q a hq
  have hq0 : 0 < q := by omega
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq0
  refine ⟨?_, ?_⟩
  · apply congrArg (fun x : ℚ => 1 + x)
    apply Finset.sum_congr rfl
    intro i _
    have hden : ((q : ℚ) + 1) * (q : ℚ) ^ i ≠ 0 := by positivity
    rw [div_eq_iff hden, two_mul, pow_add]
    ring
  · induction a with
    | zero =>
      rw [Finset.sum_range_zero, add_zero, pow_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, pow_add (q : ℚ) n 1, pow_one]
      ring
