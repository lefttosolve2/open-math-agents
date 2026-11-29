import OMAStatements.S_mo_181283
import Mathlib

open OMA.S_mo_181283 in
theorem OMA.solution : type_of% @OMA.S_mo_181283.main := by
  rintro a b c d x y hdet ⟨hT, hTx⟩
  unfold T at hT
  unfold Tx at hTx
  have hx := Real.sin_sq_add_cos_sq x
  have hy := Real.sin_sq_add_cos_sq y
  have hP : a * Real.cos y + b * Real.sin y = 0 := by
    linear_combination Real.cos x * hT - Real.sin x * hTx -
      (a * Real.cos y + b * Real.sin y) * hx
  have hQ : c * Real.cos y + d * Real.sin y = 0 := by
    linear_combination Real.sin x * hT + Real.cos x * hTx -
      (c * Real.cos y + d * Real.sin y) * hx
  have hc : (a * d - b * c) * Real.cos y = 0 := by linear_combination d * hP - b * hQ
  have hs : (a * d - b * c) * Real.sin y = 0 := by linear_combination a * hQ - c * hP
  have hc' := (mul_eq_zero.mp hc).resolve_left hdet
  have hs' := (mul_eq_zero.mp hs).resolve_left hdet
  rw [hc', hs'] at hy
  norm_num at hy
