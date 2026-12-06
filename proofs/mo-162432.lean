import OMAStatements.S_mo_162432

theorem OMA.solution : type_of% @OMA.S_mo_162432.main := by
  let A : Matrix (Fin 2) (Fin 2) ℤ_[2] := !![1, 0; 0, -1]
  let B : Matrix (Fin 2) (Fin 2) ℤ_[2] := !![0, 1; 1, 0]
  let P : Matrix (Fin 2) (Fin 2) ℚ_[2] := !![1, -1; 1, 1]
  refine ⟨A, B, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : P.det = (2 : ℚ_[2]) := by
      simp only [P, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, P, Matrix.mul_apply, Fin.sum_univ_two]
  · have hAmod : A.map PadicInt.toZMod = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    rw [hAmod]
    refine ⟨!![1, 0; 0, 0], ?_, ?_, ?_, by simp⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> decide
    · intro h
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M 0 0) h
      simp at this
    · intro h
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M 1 1) h
      simp at this
  · have hBmod : B.map PadicInt.toZMod = !![(0 : ZMod 2), 1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B]
    rw [hBmod]
    intro e he_idem he_comm
    have h00 : e 0 1 = e 1 0 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M 0 0) he_comm
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h01 : e 0 0 = e 1 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M 0 1) he_comm
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have hidem01 : e 0 0 * e 0 1 + e 0 1 * e 1 1 = e 0 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M 0 1) he_idem
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have hidem00 : e 0 0 * e 0 0 + e 0 1 * e 1 0 = e 0 0 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M 0 0) he_idem
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz2 (e 0 0) with ha | ha <;> rcases hz2 (e 0 1) with hb | hb
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← h00, ← h01, ha, hb]
    · rw [ha, hb, ← h00, hb] at hidem00
      simp at hidem00
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← h00, ← h01, ha, hb]
    · rw [ha, hb, ← h01, ha] at hidem01
      exact absurd hidem01 (by decide)
