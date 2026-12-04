import OMAStatements.S_mo_348073
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  rintro B _ ⟨f, hinj, hf⟩
  obtain ⟨c, hc⟩ := hf !![1, 0; 0, 2] (by simp [Matrix.det_fin_two])
  have h1 : Matrix.mulVec (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] = ![1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : Matrix.mulVec (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) ![0, 1] = ![0, 2] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  have e2 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h => by
    have := congrFun h 1
    simp at this
  have hc1 := hc _ e1
  rw [h1] at hc1
  have hc0 : c = 0 := by simpa using hc1
  have hc2 := hc _ e2
  rw [h2, hc0, add_zero] at hc2
  have h3 := congrFun (hinj hc2) 1
  simp at h3
