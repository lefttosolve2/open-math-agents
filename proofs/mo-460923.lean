import OMAStatements.S_mo_460923
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main) := by
  intro h
  have hA : (!![0, -4; 1/4, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [Matrix.det_fin_two_of]; norm_num
  have hM : OMA.S_mo_460923.InSymmetricSpace (Matrix.diagonal ![(4:ℝ), 1/4]) := by
    refine ⟨Matrix.posDef_diagonal_iff.mpr ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have key := h 2 !![0, -4; 1/4, 0] (Matrix.diagonal ![(4:ℝ), 1/4]) hA hM
  have e1 : (!![0, -4; 1/4, 0] : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![(4:ℝ), 1/4]
      * (!![0, -4; 1/4, 0] : Matrix (Fin 2) (Fin 2) ℝ).transpose
      = Matrix.diagonal ![(4:ℝ), 1/4] := by
    have e0 : Matrix.diagonal ![(4:ℝ), 1/4] = !![4, 0; 0, 1/4] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [e0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e2 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * ((!![0, -4; 1/4, 0] : Matrix (Fin 2) (Fin 2) ℝ) * 1
      * (!![0, -4; 1/4, 0] : Matrix (Fin 2) (Fin 2) ℝ).transpose)
      = Matrix.diagonal ![(16:ℝ), 1/16] := by
    rw [inv_one, one_mul, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;> norm_num
  have e3 : (Matrix.diagonal ![(4:ℝ), 1/4])⁻¹ * Matrix.diagonal ![(4:ℝ), 1/4] = 1 := by
    apply Matrix.nonsing_inv_mul
    rw [hM.2]; exact isUnit_one
  unfold OMA.S_mo_460923.distance at key
  rw [e1, e2, e3, Matrix.charpoly_one, Matrix.charpoly_diagonal] at key
  have z : ((((Polynomial.X : Polynomial ℝ) - 1) ^ Fintype.card (Fin 2)).roots.map
      (fun t => (Real.log t)^2)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
    have h0 := Polynomial.isRoot_of_mem_roots ht
    simp [Polynomial.IsRoot] at h0
    have h1 : t = 1 := by linarith
    simp [h1]
  rw [z] at key
  have pos : 0 < ((∏ i, ((Polynomial.X : Polynomial ℝ) - Polynomial.C (![(16:ℝ), 1/16] i))).roots.map
      (fun t => (Real.log t)^2)).sum := by
    have hmem : (16:ℝ) ∈
        (∏ i, ((Polynomial.X : Polynomial ℝ) - Polynomial.C (![(16:ℝ), 1/16] i))).roots := by
      rw [Polynomial.mem_roots]
      · simp [Polynomial.IsRoot, Fin.prod_univ_two]
      · simp [Fin.prod_univ_two, Polynomial.X_sub_C_ne_zero]
    have h1 := Multiset.single_le_sum (s := (∏ i, ((Polynomial.X : Polynomial ℝ)
        - Polynomial.C (![(16:ℝ), 1/16] i))).roots.map (fun t => (Real.log t)^2))
      (fun x hx => by
        obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hx
        positivity) _ (Multiset.mem_map_of_mem (fun t => (Real.log t)^2) hmem)
    have h2 : 0 < Real.log 16 := Real.log_pos (by norm_num)
    have h3 : 0 < (Real.log 16)^2 := by positivity
    exact lt_of_lt_of_le h3 h1
  have h4 := Real.sqrt_pos.mpr pos
  rw [Real.sqrt_zero] at key
  linarith
