import OMAStatements.S_mo_356819

open OMA.S_mo_356819

theorem OMA.solution : type_of% @OMA.S_mo_356819.main := by
  intro p k a b c
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h00 : (upper p a b c ^ k * upper p a b c) 0 0 =
        (upper p a b c ^ k) 0 0 * a := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp [upper]
    have h01 : (upper p a b c ^ k * upper p a b c) 0 1 =
        (upper p a b c ^ k) 0 0 * c + (upper p a b c ^ k) 0 1 * b := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp [upper]
    rw [h00, h01, ih.1]
    constructor
    · simp [pow_succ]
    · rw [pow_succ, pow_succ]
      linear_combination b * ih.2