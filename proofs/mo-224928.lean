import OMAStatements.S_mo_224928

open OMA.S_mo_224928

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_224928.main := by
  let P : M := !![Complex.I, 0; 0, -Complex.I]
  let R : M := !![3 / 5, 4 / 5; -(4 / 5), 3 / 5]
  let U : G := ⟨R, by
    apply Matrix.mem_specialUnitaryGroup_iff.mpr
    constructor
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.one_apply, Complex.star_def, Complex.conj_ofNat, Matrix.cons_val_one]
    · norm_num [R, Matrix.det_fin_two, Matrix.cons_val_one]⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Matrix.conjTranspose_apply, Complex.star_def, Matrix.cons_val_one]
  · simp [P, Matrix.trace_fin_two_of]
  · intro h
    have he := h U U
    change (R * R) * P * (R * R).conjTranspose - P =
      R.conjTranspose * (R * P * R.conjTranspose - P) * R +
      (R * P * R.conjTranspose - P) at he
    have him := congrArg (fun X : M => (X 0 0).im) he
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.star_def] at him
    norm_num [R, P, Matrix.cons_val_one, Complex.conj_ofNat,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im] at him
