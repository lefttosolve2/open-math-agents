import OMAStatements.S_mo_435903

open OMA.S_mo_435903
open scoped Matrix
theorem OMA.solution : type_of% @OMA.S_mo_435903.main := by
  let A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun i =>
    Matrix.diagonal (if i = 0 then ![1,0,1] else ![0,1,1])
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![!![0,1;1,0], !![0,2;2,0]]
  refine ⟨2, 3, 2, 2, A, B, fun i j k hjk => Matrix.diagonal_apply_ne _ hjk, ?_⟩
  rintro ⟨X,Y,hmin⟩
  let v := loss A B X Y
  have hn : 0 ≤ v := by dsimp [v, loss]; positivity
  have hv : v = 0 := by
    by_contra hnz
    have hvpos := lt_of_le_of_ne hn (Ne.symm hnz)
    let ε : ℝ := min 1 (v/34)
    have hε : 0 < ε := lt_min zero_lt_one (by positivity)
    have hsmall : ε ≤ 1 := min_le_left _ _
    have hbound : ε ≤ v/34 := min_le_right _ _
    have h := hmin !![-1,-1,1; ε,2*ε,0] !![ε⁻¹,-1; ε⁻¹,-2; ε⁻¹,0]
    change v ≤ _ at h
    norm_num [loss, A, B, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.diagonal_apply, Matrix.vecMul, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hε.ne'] at h
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hsmall)]
  have hall (i j k : Fin 2) : (X * A i * Y) j k = B i j k := by
    have h := hv
    change (∑ i, ∑ j, ∑ k, ((X * A i * Y - B i) j k)^2) = 0 at h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h i (Finset.mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ _)
    simpa [sub_eq_zero] using (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp hj k (Finset.mem_univ _)
  let u (i j : Fin 2) := X i 2 * Y 2 j
  have hentry (i j k : Fin 2) :
      B i j k - u j k = X j (Fin.castLE (by decide : 2 ≤ 3) i) * Y (Fin.castLE (by decide : 2 ≤ 3) i) k := by
    have h := hall i j k
    fin_cases i <;> first | change B 0 j k - u j k = X j 0 * Y 0 k | change B 1 j k - u j k = X j 1 * Y 1 k
    all_goals norm_num [A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, u] at h ⊢ <;> linarith
  have hd (i : Fin 2) :
      (B i 0 0-u 0 0)*(B i 1 1-u 1 1) - (B i 0 1-u 0 1)*(B i 1 0-u 1 0) = 0 := by
    simp only [hentry]
    ring
  have h₁ := hd 0
  have h₂ := hd 1
  norm_num [B] at h₁ h₂
  have h₀ : u 0 0 * u 1 1 = u 0 1 * u 1 0 := by dsimp [u]; ring
  linarith only [show (0:ℝ)=2 by linear_combination h₂+h₀-2*h₁]
