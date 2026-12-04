import OMAStatements.S_mse_2869734
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2869734.main := by
  intro a b
  ext x
  simp only [Set.mem_Icc, Set.mem_iInter, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩ n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    constructor <;> linarith
  · intro h
    constructor
    · by_contra hlt
      push_neg at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have := (h n).1
      linarith
    · by_contra hlt
      push_neg at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have := (h n).2
      linarith
