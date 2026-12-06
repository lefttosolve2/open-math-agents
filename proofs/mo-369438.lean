import OMAStatements.S_mo_369438
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369438.main) := by
  intro h
  obtain ⟨e⟩ := h ℤ ℤ LinearMap.id
  rw [LinearMap.lTensor_id, LinearMap.range_id] at e
  have e' := (e.trans (TensorProduct.lid ℤ ℤ)).symm
  have hs : Subsingleton ℤ := e'.toEquiv.subsingleton
  have h01 : (0 : ℤ) = 1 := Subsingleton.elim _ _
  norm_num at h01
