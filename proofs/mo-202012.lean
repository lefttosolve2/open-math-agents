import OMAStatements.S_mo_202012
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202012.main := by
  intro K h
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < Real.log 3 := Real.log_pos (by norm_num)
  generalize Real.log 2 = a at h ha ⊢
  generalize Real.log 3 = b at h hb ⊢
  have ha' : a ≠ 0 := ha.ne'
  have e : (b / a) * (1 + K / a) = b * (a + K) / a ^ 2 := by
    field_simp
  rw [e, lt_div_iff₀ (pow_pos ha 2)] at h
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hb]
  nlinarith [h]
