import OMAStatements.S_mo_397280
import Mathlib

private lemma sin_bound (t : ℝ) : Real.sin t ^ 2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).2 (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)

theorem OMA.solution : type_of% @OMA.S_mo_397280.main := by
  intro θ x h n
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hl, hu⟩
    rw [pow_succ, h n]
    constructor
    · linarith only [hl, sq_nonneg (Real.sin (Real.pi * (θ n + x n / 2)))]
    · linarith only [hu, sin_bound (Real.pi * (θ n + x n / 2))]
