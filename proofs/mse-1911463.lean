import OMAStatements.S_mse_1911463
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1911463.main := by
  ext x
  simp only [Set.mem_iInter, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hx
    have hpos : 0 < |x| := abs_pos.mpr hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have h0 := h n
    have : |x| < 1 / ((n : ℝ) + 1) := abs_lt.mpr ⟨by linarith [h0.1], h0.2⟩
    linarith
  · rintro rfl n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨by linarith, this⟩
