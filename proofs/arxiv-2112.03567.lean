import OMAStatements.S_arxiv_2112_03567
import Mathlib

/-!
If `π / β = q` is rational then `j * q + k` is rational; if `j * (π / β) + k = q` is rational
then `π / β = (q - k) / j` is rational (`j ≠ 0`).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_03567.main := by
  intro β _ j k hj _
  have hj' : (j : ℝ) ≠ 0 := by positivity
  constructor
  · rintro h ⟨q, hq⟩
    apply h
    refine ⟨(j : ℚ) * q + (k : ℚ), ?_⟩
    push_cast
    rw [hq]
  · rintro h ⟨q, hq⟩
    apply h
    refine ⟨(q - (k : ℚ)) / (j : ℚ), ?_⟩
    push_cast
    rw [hq, add_sub_cancel_right, mul_div_cancel_left₀ _ hj']
