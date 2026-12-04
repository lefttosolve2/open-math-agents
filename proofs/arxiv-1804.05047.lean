import OMAStatements.S_arxiv_1804_05047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05047.main := by
  intro q a hq
  have hq0 : (q:ℚ) ≠ 0 := by
    have : (0:ℚ) < q := by exact_mod_cast (by omega : 0 < q)
    exact ne_of_gt this
  have hq1 : (q:ℚ) + 1 ≠ 0 := by positivity
  constructor
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [div_eq_iff (mul_ne_zero hq1 (pow_ne_zero _ hq0))]
    ring
  · induction a with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring
