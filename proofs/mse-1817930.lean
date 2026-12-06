import OMAStatements.S_mse_1817930
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1817930.main := by
  ext x
  simp only [Set.mem_iInter, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
    have h1 : |x| < 1 / ((n : ℝ) + 1) := abs_lt.mpr ⟨(h n).1, (h n).2⟩
    linarith
  · rintro rfl n
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    constructor <;> linarith
