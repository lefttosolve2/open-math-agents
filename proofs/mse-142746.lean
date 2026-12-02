import OMAStatements.S_mse_142746
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_142746.main := by
  intro G _ H
  ext x
  simp only [Set.mem_setOf_eq, SetLike.mem_coe]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact H.mul_mem ha hb
  · intro hx
    exact ⟨x, hx, 1, H.one_mem, mul_one x⟩
