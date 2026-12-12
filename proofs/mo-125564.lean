import OMAStatements.S_mo_125564
import Mathlib

open OMA.S_mo_125564

set_option maxHeartbeats 4000000 in
theorem c2 : CauchyTrig 2 := by
  intro μ ν h
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp only [Matrix.det_fin_two, Matrix.of_apply, Finset.prod_filter, Fintype.prod_prod_type,
    Fin.prod_univ_two]
  simp only [Fin.isValue, Fin.reduceLT, reduceIte, mul_one, one_mul]
  field_simp
  simp only [Real.cos_sub, Real.sin_sub]
  ring

set_option maxHeartbeats 16000000 in
theorem c3 : CauchyTrig 3 := by
  intro μ ν h
  have h00 := h 0 0
  have h01 := h 0 1
  have h02 := h 0 2
  have h10 := h 1 0
  have h11 := h 1 1
  have h12 := h 1 2
  have h20 := h 2 0
  have h21 := h 2 1
  have h22 := h 2 2
  simp only [Matrix.det_fin_three, Matrix.of_apply, Finset.prod_filter, Fintype.prod_prod_type,
    Fin.prod_univ_three]
  simp only [Fin.isValue, Fin.reduceLT, reduceIte, mul_one, one_mul]
  field_simp
  simp only [Real.cos_sub, Real.sin_sub]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_125564.main := ⟨c2, c3⟩
