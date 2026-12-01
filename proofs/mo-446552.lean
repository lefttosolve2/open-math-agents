import OMAStatements.S_mo_446552
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨x, hx⟩, by simp⟩, ?_⟩
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : y - x ≤ |x - y| := by
    rw [abs_sub_comm]
    exact le_abs_self (y - x)
  show y - n * |x - y| ≤ x
  nlinarith [abs_nonneg (x - y)]
