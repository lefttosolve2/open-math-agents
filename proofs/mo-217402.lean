import OMAStatements.S_mo_217402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hq hn h
  have h1 := hq.mul_left hn
  rw [h] at h1
  exact isCoprime_self.mp h1.of_mul_left_right
