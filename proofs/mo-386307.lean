import OMAStatements.S_mo_386307
open OMA.S_mo_386307
lemma V_id : V 1 ![1, 0] ![0, 1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386307.main) := by
  intro h
  have hdet : (V 1 ![1, 0] ![0, 1]).det ≠ 0 := by rw [V_id]; simp
  have hM : IsUnit (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).det := by
    rw [Matrix.det_fin_two_of]; norm_num
  obtain ⟨μ, hμ⟩ := h 1 ![1, 0] ![0, 1] hdet !![1, 0; 0, -1] hM
  rw [V_id, inv_one, mul_one] at hμ
  have h0 := congrFun hμ 0
  have h1 := congrFun hμ 1
  simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  linarith
