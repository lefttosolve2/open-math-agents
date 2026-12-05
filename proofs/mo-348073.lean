import OMAStatements.S_mo_348073
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  rintro B _ ⟨f, hf, h⟩
  obtain ⟨c, hc⟩ := h !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have v1 : !![(1 : ℝ), 1; 0, 1] *ᵥ ![1, 0] = ![1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have v2 : !![(1 : ℝ), 1; 0, 1] *ᵥ ![0, 1] = ![1, 1] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have n1 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h0; have := congrFun h0 0; simp at this
  have n2 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h0; have := congrFun h0 1; simp at this
  have e1 := hc _ n1
  rw [v1] at e1
  have hc0 : c = 0 := by
    have := e1.symm
    simpa using this
  have e2 := hc _ n2
  rw [v2, hc0, add_zero] at e2
  have := congrFun (hf e2) 0
  simp at this
