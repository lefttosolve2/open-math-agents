import OMAStatements.S_mo_446552
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨x, hx⟩, by simp⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 := neg_le_abs (x - y)
  have h2 := abs_nonneg (x - y)
  show (y : ℝ) - n * |x - y| ≤ x
  nlinarith
