import OMAStatements.S_mo_387001

open OMA.S_mo_387001 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_387001.main := by
  intro X Y Z
  constructor
  · unfold F
    rw [← integral_neg]
    congr 1; funext p
    simp [columns, Matrix.det_fin_three]
    ring
  · unfold F
    have h0 : ∀ p : V, (columns (X p) (X p) (Z p)).det = 0 := fun p => by
      simp [columns, Matrix.det_fin_three]
    simp only [h0, integral_zero]
