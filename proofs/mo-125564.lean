import OMAStatements.S_mo_125564
import Mathlib

theorem OMA.cauchy2 : OMA.S_mo_125564.CauchyTrig 2 := by
  intro μ ν h
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  have hs : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.1 < p.2) = {(0,1)} := by decide
  rw [hs, Matrix.det_fin_two]
  simp only [Finset.prod_singleton, Fintype.prod_prod_type, Fin.prod_univ_two, Matrix.of_apply]
  field_simp
  simp only [Real.cos_sub, Real.sin_sub]
  ring

theorem OMA.cauchy3 : OMA.S_mo_125564.CauchyTrig 3 := by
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
  have hs : (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2) = {(0,1),(0,2),(1,2)} := by decide
  have m1 : ((0 : Fin 3), (1 : Fin 3)) ∉ ({(0,2),(1,2)} : Finset (Fin 3 × Fin 3)) := by decide
  have m2 : ((0 : Fin 3), (2 : Fin 3)) ∉ ({(1,2)} : Finset (Fin 3 × Fin 3)) := by decide
  rw [hs, Matrix.det_fin_three, Finset.prod_insert m1, Finset.prod_insert m2, Finset.prod_singleton,
    Finset.prod_insert m1, Finset.prod_insert m2, Finset.prod_singleton]
  simp only [Fintype.prod_prod_type, Fin.prod_univ_three, Matrix.of_apply]
  field_simp
  simp only [Real.cos_sub, Real.sin_sub]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_125564.main := by
  exact ⟨OMA.cauchy2, OMA.cauchy3⟩
