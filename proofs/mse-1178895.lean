import OMAStatements.S_mse_1178895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1178895.main := by
  rintro ⟨e⟩
  have hsum : ((0 : ℚ), (1 : ZMod 2)) + ((0 : ℚ), (1 : ZMod 2)) = 0 := Prod.ext (by simp) (by rfl)
  have h1 : e ((0 : ℚ), (1 : ZMod 2)) + e ((0 : ℚ), (1 : ZMod 2)) = 0 := by
    rw [← map_add, hsum, map_zero]
  have h2 : e ((0 : ℚ), (1 : ZMod 2)) = 0 := by linarith
  have h3 : ((0 : ℚ), (1 : ZMod 2)) = 0 := e.injective (by rw [h2, map_zero])
  have h4 := congrArg Prod.snd h3
  simp at h4
