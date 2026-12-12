import OMAStatements.S_mo_142818

open OMA.S_mo_142818

theorem OMA.solution : type_of% @OMA.S_mo_142818.main := by
  refine ⟨5, 7, by norm_num, by norm_num, ?_⟩
  rintro x ⟨h1, h2⟩ ⟨s, hs, hs2⟩
  have hp : 0 < (x - 5) * (7 - x) * (x + 12) :=
    mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (by linarith)
  nlinarith [sq_nonneg s]
