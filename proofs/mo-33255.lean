import OMAStatements.S_mo_33255

open Matrix Polynomial OMA.S_mo_33255

theorem OMA.solution : type_of% @OMA.S_mo_33255.main := by
  have helper : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ), A.IsHermitian → b ≤ a →
      A.trace = (a : ℂ) + (b : ℂ) → A.det = (a : ℂ) * (b : ℂ) → spectrum₂ A a b := by
    intro A a b hH hab htr hdet
    refine ⟨hH, hab, ?_⟩
    rw [Matrix.charpoly_fin_two, htr, hdet, map_add, map_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro m w hw f
    set p : Fin m → ℝ := fun j => if f j = false then w j else 0 with hp
    set q : Fin m → ℝ := fun j => if f j = true then w j else 0 with hq
    have hLf : load w f false = ∑ j, p j := rfl
    have hLt : load w f true = ∑ j, q j := rfl
    refine ⟨fun j => !![(p j : ℂ), 0; 0, (q j : ℂ)],
      !![-((load w f false : ℝ) : ℂ), 0; 0, -((load w f true : ℝ) : ℂ)], ?_, ?_, ?_⟩
    · ext i k
      fin_cases i <;> fin_cases k <;> simp [Matrix.sum_apply, hLf, hLt, Complex.ofReal_sum]
    · intro j
      apply helper
      · apply IsHermitian.ext
        intro i k
        fin_cases i <;> fin_cases k <;> simp [Complex.conj_ofReal]
      · exact hw j
      · rw [Matrix.trace_fin_two_of]
        cases hj : f j <;> simp [hp, hq, hj]
      · rw [Matrix.det_fin_two_of]
        cases hj : f j <;> simp [hp, hq, hj]
    · apply helper
      · apply IsHermitian.ext
        intro i k
        fin_cases i <;> fin_cases k <;> simp [Complex.conj_ofReal]
      · simp only [neg_le_neg_iff]
        exact min_le_max
      · rw [Matrix.trace_fin_two_of]
        rcases le_total (load w f false) (load w f true) with h | h
        · rw [min_eq_left h, max_eq_right h]
          push_cast
          ring
        · rw [min_eq_right h, max_eq_left h]
          push_cast
          ring
      · rw [Matrix.det_fin_two_of]
        rcases le_total (load w f false) (load w f true) with h | h
        · rw [min_eq_left h, max_eq_right h]
          push_cast
          ring
        · rw [min_eq_right h, max_eq_left h]
          push_cast
          ring
  · have hA0 : spectrum₂ !![(3 : ℂ), 0; 0, 0] 3 0 := by
      apply helper
      · apply IsHermitian.ext
        intro i k
        fin_cases i <;> fin_cases k <;> simp
      · norm_num
      · rw [Matrix.trace_fin_two_of]
        push_cast
        ring
      · rw [Matrix.det_fin_two_of]
        push_cast
        ring
    have hA1 : spectrum₂ !![(2 : ℂ), 2; 2, 2] 4 0 := by
      apply helper
      · apply IsHermitian.ext
        intro i k
        fin_cases i <;> fin_cases k <;> simp
      · norm_num
      · rw [Matrix.trace_fin_two_of]
        push_cast
        ring
      · rw [Matrix.det_fin_two_of]
        push_cast
        ring
    have hA2 : spectrum₂ !![(1 : ℂ), -2; -2, 4] 5 0 := by
      apply helper
      · apply IsHermitian.ext
        intro i k
        fin_cases i <;> fin_cases k <;> simp
      · norm_num
      · rw [Matrix.trace_fin_two_of]
        push_cast
        ring
      · rw [Matrix.det_fin_two_of]
        push_cast
        ring
    have hB : spectrum₂ !![(-6 : ℂ), 0; 0, -6] (-6) (-6) := by
      apply helper
      · apply IsHermitian.ext
        intro i k
        fin_cases i <;> fin_cases k <;> simp
      · norm_num
      · rw [Matrix.trace_fin_two_of]
        push_cast
        ring
      · rw [Matrix.det_fin_two_of]
        push_cast
        ring
    refine ⟨![!![(3 : ℂ), 0; 0, 0], !![(2 : ℂ), 2; 2, 2], !![(1 : ℂ), -2; -2, 4]],
      !![(-6 : ℂ), 0; 0, -6], ?_, ?_, hB⟩
    · rw [Fin.sum_univ_three]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> norm_num
    · intro j
      fin_cases j
      · exact hA0
      · exact hA1
      · exact hA2
  · intro f
    simp only [load, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> norm_num [h0, h1, h2, le_max_iff]
