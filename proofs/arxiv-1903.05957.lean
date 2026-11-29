import OMAStatements.S_arxiv_1903_05957

namespace OMA.S_arxiv_1903_05957

open Finset Polynomial

noncomputable section

private def points : Fin 4 → Vec3 :=
  ![![0, 0, 0], ![220, 0, 0], ![0, 351, 468], ![0, -960, 720]]

private def sample : Configuration 4 := ⟨points, by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [points, funext_iff, Fin.forall_fin_succ] at h ⊢⟩

private def z (x y : ℝ) : ℂ := ⟨x, y⟩

private def numberTable : Fin 4 → Fin 4 → ℂ × ℂ :=
  ![![(1, 0), (1, 1), (1 / 5, z 0 (3 / 5)), (2 / 5, z 0 (-4 / 5))],
    ![(1, -1), (1, 0), (157 / 625, z (-44 / 125) (351 / 625)),
      (25 / 61, z (-11 / 61) (-48 / 61))],
    ![(9 / 5, z 0 (-3 / 5)), (1093 / 625, z (44 / 125) (-351 / 625)),
      (1, 0), (361 / 445, z 0 (-437 / 445))],
    ![(8 / 5, z 0 (4 / 5)), (97 / 61, z (11 / 61) (48 / 61)),
      (529 / 445, z 0 (437 / 445)), (1, 0)]]

private lemma sqrt_square (r : ℝ) (hr : 0 ≤ r) : Real.sqrt (r ^ 2) = r := by
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hr]

private lemma stereo_sample (a b : Fin 4) :
    stereo (direction sample a b) = numberTable a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [stereo, direction, sample, points, numberTable, Fin.sum_univ_succ, z,
      Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Matrix.cons_val_two, Matrix.cons_val_three,
      Prod.mk.injEq, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]

private lemma coeff_mul_three (u v w : ℂ × ℂ) :
    linearFactor u * linearFactor v * linearFactor w =
      C (u.1 * v.1 * w.1) * X ^ 3 +
      C (-(u.2 * v.1 * w.1 + u.1 * v.2 * w.1 + u.1 * v.1 * w.2)) * X ^ 2 +
      C (u.2 * v.2 * w.1 + u.2 * v.1 * w.2 + u.1 * v.2 * w.2) * X +
      C (-(u.2 * v.2 * w.2)) := by
  simp only [linearFactor, C_mul, C_add, C_neg]
  ring

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3000 in
private lemma sample_imaginary : (atiyahSutcliffe sample).im = 9 / 217160 := by
  rw [atiyahSutcliffe]
  simp only [stereo_sample]
  unfold normalizedDet
  let p := fun a : Fin 4 => ∏ b ∈ univ.erase a, linearFactor (numberTable a b)
  change ((Matrix.det (fun i a => (p a).coeff (4 - 1 - (i : ℕ)) :
    Matrix (Fin 4) (Fin 4) ℂ)) /
    (∏ a : Fin 4, ∏ b ∈ univ.filter (a < ·), bracket (numberTable a b) (numberTable b a))).im = _
  have h0 : p 0 = linearFactor (numberTable 0 1) * linearFactor (numberTable 0 2) *
      linearFactor (numberTable 0 3) := by
    unfold p
    rw [show (univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide]
    simp [Finset.prod_insert, mul_assoc]
  have h1 : p 1 = linearFactor (numberTable 1 0) * linearFactor (numberTable 1 2) *
      linearFactor (numberTable 1 3) := by
    unfold p
    rw [show (univ : Finset (Fin 4)).erase 1 = {0, 2, 3} by decide]
    simp [Finset.prod_insert, mul_assoc]
  have h2 : p 2 = linearFactor (numberTable 2 0) * linearFactor (numberTable 2 1) *
      linearFactor (numberTable 2 3) := by
    unfold p
    rw [show (univ : Finset (Fin 4)).erase 2 = {0, 1, 3} by decide]
    simp [Finset.prod_insert, mul_assoc]
  have h3 : p 3 = linearFactor (numberTable 3 0) * linearFactor (numberTable 3 1) *
      linearFactor (numberTable 3 2) := by
    unfold p
    rw [show (univ : Finset (Fin 4)).erase 3 = {0, 1, 2} by decide]
    simp [Finset.prod_insert, mul_assoc]
  have hp : p = ![
      linearFactor (numberTable 0 1) * linearFactor (numberTable 0 2) *
        linearFactor (numberTable 0 3),
      linearFactor (numberTable 1 0) * linearFactor (numberTable 1 2) *
        linearFactor (numberTable 1 3),
      linearFactor (numberTable 2 0) * linearFactor (numberTable 2 1) *
        linearFactor (numberTable 2 3),
      linearFactor (numberTable 3 0) * linearFactor (numberTable 3 1) *
        linearFactor (numberTable 3 2)] := by
    funext a
    fin_cases a
    exacts [h0, h1, h2, h3]
  have matrixEq : (fun i a => (p a).coeff (4 - 1 - (i : ℕ)) :
      Matrix (Fin 4) (Fin 4) ℂ) =
      !![2 / 25, 157 / 1525, 3551157 / 1390625, 410504 / 135725;
        z (-2 / 25) (-2 / 25), z (11152 / 38125) (-1239 / 38125),
          z (-142956 / 278125) (6622887 / 1390625), z (-46552 / 135725) (-29900 / 5429);
        z (12 / 25) (2 / 25), z (5299 / 7625) (1092 / 7625),
          z (-3193539 / 1390625) (-220704 / 278125), z (-438932 / 135725) (1012 / 2225);
        -12 / 25, z (19268 / 38125) (6699 / 38125),
          z (57684 / 278125) (-460161 / 1390625), z (19228 / 135725) (83904 / 135725)] := by
    rw [hp]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_succ', coeff_mul_three,
        coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] <;>
      norm_num [numberTable, z, Complex.ext_iff, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
        Complex.neg_re, Complex.neg_im, Matrix.cons_val_two, Matrix.cons_val_three]
  have denominator :
      (∏ a : Fin 4, ∏ b ∈ univ.filter (a < ·),
          bracket (numberTable a b) (numberTable b a)) =
        z (2248291584 / 424140625) (-6466649088 / 424140625) := by
    simp_rw [Finset.prod_filter]
    simp only [Fin.prod_univ_succ]
    apply Complex.ext <;>
      norm_num [bracket, numberTable, z, Fin.lt_def, Matrix.cons_val_two,
        Matrix.cons_val_three, Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im]
  have numerator :
      Matrix.det (fun i a => (p a).coeff (4 - 1 - (i : ℕ)) :
        Matrix (Fin 4) (Fin 4) ℂ) =
      z (1945678325592096 / 287832431640625) (-5595671297256672 / 287832431640625) := by
    rw [matrixEq, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
    apply Complex.ext <;>
      norm_num [z, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
        Complex.neg_re, Complex.neg_im, Matrix.cons_val_two, Matrix.cons_val_three,
        Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.castAdd, Fin.castLE]
  rw [numerator, denominator]
  norm_num [z, Complex.div_im, Complex.normSq_apply]

end

end OMA.S_arxiv_1903_05957

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1903_05957.main) := by
  intro h
  obtain ⟨terms, hterms⟩ := h 4 (by decide)
  have him := congrArg Complex.im (hterms OMA.S_arxiv_1903_05957.sample)
  rw [OMA.S_arxiv_1903_05957.sample_imaginary, Complex.ofReal_im] at him
  norm_num at him
