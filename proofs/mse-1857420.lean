import OMAStatements.S_mse_1857420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1857420.main := by
  intro y
  ext x
  simp only [Set.mem_iInter, Set.mem_Iic]
  constructor
  · intro h
    by_contra hx
    push_neg at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    have h1 := h n
    linarith
  · intro hx i
    have h1 : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    linarith
