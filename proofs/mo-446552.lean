import OMAStatements.S_mo_446552
import Mathlib

open OMA.S_mo_446552

theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨x, hx⟩, by simp⟩, ?_⟩
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
  have h3 : |x - y| ≤ (n : ℝ) * |x - y| := le_mul_of_one_le_left (abs_nonneg _) h1
  simp only
  linarith
