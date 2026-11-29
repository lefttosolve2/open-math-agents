import OMAStatements.S_mo_446552
import Mathlib

open OMA.S_mo_446552 in
theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨x, hx⟩, by simp⟩, ?_⟩
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  simp only
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
  have h2 := abs_nonneg (x - y)
  nlinarith
