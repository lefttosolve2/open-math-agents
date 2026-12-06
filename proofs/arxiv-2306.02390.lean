import OMAStatements.S_arxiv_2306_02390

open OMA.S_arxiv_2306_02390

private lemma sum_fin9 {R : Type*} [AddCommMonoid R] (f : Fin 9 → R) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma prod_fin9 {R : Type*} [CommMonoid R] (f : Fin 9 → R) :
    ∏ i : Fin 9, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 := by
  simp [Fin.prod_univ_succ, mul_assoc]

private lemma xbar_sq (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    xbar F a ^ 2 = 1 := by
  rw [sq]
  ext i j
  rw [Matrix.mul_apply, sum_fin9]
  fin_cases i <;> fin_cases j <;> simp [xbar] <;> field_simp <;> ring

private lemma ybar_sq (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    ybar F * ybar F =
      !![0, 1, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0, 0, 0;
         1, 0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 1, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 1, 0;
         0, 0, 0, 0, 0, -1, 0, 0, -2;
         0, 0, 0, 0, 0, 0, 0, 0, -2;
         0, 0, 0, 1, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 1, -1 / 2, 0, 1] := by
  ext i j
  rw [Matrix.mul_apply, sum_fin9]
  fin_cases i <;> fin_cases j <;> simp [ybar] <;> field_simp <;> ring

private lemma ybar_cube (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    ybar F ^ 3 = 1 := by
  rw [pow_succ, sq, ybar_sq F h2]
  ext i j
  rw [Matrix.mul_apply, sum_fin9]
  fin_cases i <;> fin_cases j <;> simp [ybar] <;> field_simp <;> ring

private lemma xbar_transpose_J (F : Type) [Field F] (a : F) :
    (xbar F a).transpose * J F =
      !![1, 0, 0, 0, 0, 0, 0, 0, 0;
         0, 1, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 1, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 1, 0, 0, 0;
         0, 0, 0, 0, 1, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, a / 2, 0, 0;
         0, 0, 0, 0, 0, 0, 0, -1, 0;
         0, 0, 0, 0, 0, 0, 0, 0, 2 / a] := by
  ext i j
  rw [Matrix.mul_apply, sum_fin9]
  fin_cases i <;> fin_cases j <;> simp [xbar, J]

private lemma xbar_iso (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a).transpose * J F * xbar F a = J F := by
  rw [xbar_transpose_J]
  ext i j
  rw [Matrix.mul_apply, sum_fin9]
  fin_cases i <;> fin_cases j <;> simp [xbar, J] <;> field_simp <;> ring

private lemma ybar_transpose_J (F : Type) [Field F] :
    (ybar F).transpose * J F =
      !![0, 1, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0, 0, 0;
         1, 0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 1, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 1, 0;
         0, 0, 0, 0, 0, -1, 0, 0, -2;
         0, 0, 0, 0, 0, 1, -1 / 2, 0, 1;
         0, 0, 0, 1, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0, -2] := by
  ext i j
  rw [Matrix.mul_apply, sum_fin9]
  fin_cases i <;> fin_cases j <;> simp [ybar, J]

private lemma ybar_iso_lo (F : Type) [Field F] (i j : Fin 9) (hi : i.val < 5) :
    ((ybar F).transpose * J F * ybar F) i j = J F i j := by
  rw [ybar_transpose_J, Matrix.mul_apply, sum_fin9]
  fin_cases i
  · fin_cases j <;> simp [ybar, J]
  · fin_cases j <;> simp [ybar, J]
  · fin_cases j <;> simp [ybar, J]
  · fin_cases j <;> simp [ybar, J]
  · fin_cases j <;> simp [ybar, J]
  all_goals exact absurd hi (by decide)

private lemma ybar_iso_hi (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (i j : Fin 9) (hi : 5 ≤ i.val) :
    ((ybar F).transpose * J F * ybar F) i j = J F i j := by
  rw [ybar_transpose_J, Matrix.mul_apply, sum_fin9]
  fin_cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · fin_cases j <;> simp [ybar, J] <;> field_simp <;> ring
  · fin_cases j <;> simp [ybar, J] <;> field_simp <;> ring
  · fin_cases j <;> simp [ybar, J]
  · fin_cases j <;> simp [ybar, J] <;> field_simp <;> ring

private lemma ybar_iso (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    (ybar F).transpose * J F * ybar F = J F := by
  ext i j
  by_cases hi : i.val < 5
  · exact ybar_iso_lo F i j hi
  · exact ybar_iso_hi F h2 i j (Nat.le_of_not_lt hi)

private def σ9 : Equiv.Perm (Fin 9) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 4 7 * Equiv.swap 6 8

private lemma ybar_submatrix (F : Type) [Field F] :
    (ybar F).submatrix σ9 id =
      !![1, 0, 0, 0, 0, 0, 0, 0, 0;
         0, 1, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 1, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 1, 0, 0, 0, 0;
         0, 0, 0, 0, 0, -1, 1, 0, 0;
         0, 0, 0, 0, 0, 0, -1 / 2, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 1, 0;
         0, 0, 0, 0, 0, -2, 1, 0, -2] := by
  ext i j
  rw [Matrix.submatrix_apply, id_eq]
  fin_cases i
  · rw [show σ9 ((fun i : Fin 9 => i) ⟨0, by decide⟩) = 1 by decide]
    fin_cases j <;> simp [ybar]
  · rw [show σ9 ((fun i : Fin 9 => i) ⟨1, by decide⟩) = 2 by decide]
    fin_cases j <;> simp [ybar]
  · rw [show σ9 ((fun i : Fin 9 => i) ⟨2, by decide⟩) = 0 by decide]
    fin_cases j <;> simp [ybar]
  · rw [show σ9 ((fun i : Fin 9 => i) ⟨3, by decide⟩) = 4 by decide]
    fin_cases j <;> simp [ybar]
  · rw [show σ9 ((fun i : Fin 9 => i) ⟨4, by decide⟩) = 7 by decide]
    fin_cases j <;> simp [ybar]
  · rw [show σ9 ((fun i : Fin 9 => i) ⟨5, by decide⟩) = 5 by decide]
    fin_cases j <;> simp [ybar]
  · rw [show σ9 ((fun i : Fin 9 => i) ⟨6, by decide⟩) = 8 by decide]
    fin_cases j <;> simp [ybar]
  · rw [show σ9 ((fun i : Fin 9 => i) ⟨7, by decide⟩) = 3 by decide]
    fin_cases j <;> simp [ybar]
  · rw [show σ9 ((fun i : Fin 9 => i) ⟨8, by decide⟩) = 6 by decide]
    fin_cases j <;> simp [ybar]

private def L9 (F : Type) [Field F] : Matrix (Fin 9) (Fin 9) F :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, -2, -2, 0, 1]

private def U9 (F : Type) [Field F] : Matrix (Fin 9) (Fin 9) F :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, -1 / 2, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -2]

private lemma L9_mul_lo (F : Type) [Field F] (i j : Fin 9) (hi : i.val < 5) :
    (L9 F * (ybar F).submatrix σ9 id) i j = U9 F i j := by
  rw [ybar_submatrix, Matrix.mul_apply, sum_fin9]
  fin_cases i
  · fin_cases j <;> simp [L9, U9]
  · fin_cases j <;> simp [L9, U9]
  · fin_cases j <;> simp [L9, U9]
  · fin_cases j <;> simp [L9, U9]
  · fin_cases j <;> simp [L9, U9]
  all_goals exact absurd hi (by decide)

private lemma L9_mul_hi (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (i j : Fin 9) (hi : 5 ≤ i.val) :
    (L9 F * (ybar F).submatrix σ9 id) i j = U9 F i j := by
  rw [ybar_submatrix, Matrix.mul_apply, sum_fin9]
  fin_cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · fin_cases j <;> simp [L9, U9]
  · fin_cases j <;> simp [L9, U9]
  · fin_cases j <;> simp [L9, U9]
  · fin_cases j <;> simp [L9, U9] <;> field_simp <;> ring

private lemma ybar_det (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    (ybar F).det = 1 := by
  have hLU : L9 F * (ybar F).submatrix σ9 id = U9 F := by
    ext i j
    by_cases hi : i.val < 5
    · exact L9_mul_lo F i j hi
    · exact L9_mul_hi F h2 i j (Nat.le_of_not_lt hi)
  have hL : (L9 F).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    fin_cases i <;> fin_cases j <;> simp_all [L9] <;> exact absurd hij' (by decide)
  have hU : (U9 F).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [U9] <;> exact absurd hij (by decide)
  have hLdet : (L9 F).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (L9 F) hL, prod_fin9]
    simp [L9]
  have hUdet : (U9 F).det = -1 := by
    rw [Matrix.det_of_isUpperTriangular hU, prod_fin9]
    simp [U9]
    field_simp
  have hsig : Equiv.Perm.sign σ9 = -1 := by
    simp [σ9, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 9) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 9) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 9) ≠ 4),
      Equiv.Perm.sign_swap (by decide : (4 : Fin 9) ≠ 7),
      Equiv.Perm.sign_swap (by decide : (6 : Fin 9) ≠ 8)]
  have hdet := congr_arg Matrix.det hLU
  rw [Matrix.det_mul, hLdet, one_mul, Matrix.det_permute, hsig, hUdet] at hdet
  have hneg : -(ybar F).det = (-1 : F) := by simpa using hdet
  exact neg_inj.mp hneg

private lemma xy_trace (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  rw [Matrix.trace, sum_fin9]
  simp [Matrix.diag, Matrix.mul_apply, sum_fin9, xbar, ybar]
  field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  exact ⟨xbar_sq F h2 a ha, ybar_cube F h2, ybar_det F h2,
    xbar_iso F h2 a ha, ybar_iso F h2, xy_trace F h2 a ha⟩
