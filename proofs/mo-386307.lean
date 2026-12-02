import OMAStatements.S_mo_386307
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386307.main) := by
  intro h
  let a : Fin 2 → ℤ := ![1, 0]
  let b : Fin 2 → ℤ := ![0, 1]
  have hV : OMA.S_mo_386307.V 1 a b = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_386307.V, a, b]
  have hdet : (OMA.S_mo_386307.V 1 a b).det ≠ 0 := by rw [hV, Matrix.det_one]; norm_num
  obtain ⟨μ, hμ⟩ := h 1 a b hdet !![1, 1; 0, 1] (by rw [Matrix.det_fin_two]; simp)
  rw [hV, inv_one, Matrix.mul_one] at hμ
  have h0 := congrFun hμ 0
  have h1 := congrFun hμ 1
  simp [OMA.S_mo_386307.V, a, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  norm_num at h0 h1
  linarith
