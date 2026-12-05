import OMAStatements.S_mo_91183
open OMA.S_mo_91183
namespace OMAAux_S_mo_91183

theorem main_aux : ∃ (x : Fin 3 → ℝ × ℝ) (u z : Fin 3 → ℝ) (s v : ℝ),
    Function.Injective x ∧ 0 < s ∧ (∑ i, (u i)^2) = 1 ∧ v^2 = 1 ∧
    (∀ i, column x i = u i * s * v) ∧ loss (column x) z = 0 ∧
    loss (column x) z < loss (column x) (fun i => u i * Real.sqrt s)  := by
  let x : Fin 3 → ℝ × ℝ := ![(1, 0), (1, 1), (0, 1)]
  let u : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
  let z : Fin 3 → ℝ := ![1, 1, 0]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcol : column x = ![1, 1, 0] := by
    funext i
    fin_cases i <;> simp [column, x]
  refine ⟨x, u, z, Real.sqrt 2, 1, ?_, h0, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [x] at h ⊢
  · simp [u, Fin.sum_univ_three, inv_pow, h2]
    norm_num
  · intro i
    rw [hcol]
    fin_cases i <;> simp [u, h0.ne']
  · rw [hcol]
    simp [loss, z, Fin.sum_univ_three]
  · have e : loss (column x) z = 0 := by
      rw [hcol]
      simp [loss, z, Fin.sum_univ_three]
    rw [e]
    unfold loss
    rw [hcol]
    apply Finset.sum_pos'
    · intro i _
      positivity
    · refine ⟨0, Finset.mem_univ _, ?_⟩
      have hs : (Real.sqrt (Real.sqrt 2)) ^ 2 = Real.sqrt 2 := Real.sq_sqrt h0.le
      apply sq_pos_of_ne_zero
      simp only [u, Matrix.cons_val_zero]
      intro h
      have h3 : (Real.sqrt 2)⁻¹ * Real.sqrt (Real.sqrt 2) * ((Real.sqrt 2)⁻¹ * Real.sqrt (Real.sqrt 2))
          = (Real.sqrt 2)⁻¹ := by
        have : (Real.sqrt 2)⁻¹ * Real.sqrt (Real.sqrt 2) * ((Real.sqrt 2)⁻¹ * Real.sqrt (Real.sqrt 2))
            = (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * (Real.sqrt (Real.sqrt 2)) ^ 2 := by ring
        rw [this, hs]
        field_simp
      rw [h3, sub_eq_zero] at h
      have h4 : Real.sqrt 2 = 1 := by
        have := congrArg (·⁻¹) h
        simpa using this.symm
      rw [h4] at h2
      norm_num at h2
end OMAAux_S_mo_91183

theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by exact @OMAAux_S_mo_91183.main_aux
