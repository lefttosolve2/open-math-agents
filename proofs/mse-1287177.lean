import OMAStatements.S_mse_1287177
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1287177.main := by
  refine ⟨1, fun x hx => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩ rfl
    simp at hy
  · intro hne
    have h1 : x - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hx0 : x ≠ 0 := hx.ne'
    refine ⟨x ^ 2 / (x - 1), ?_⟩
    field_simp
    ring
