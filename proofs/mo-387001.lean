import OMAStatements.S_mo_387001

open OMA.S_mo_387001 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_387001.main := by
  intro X Y Z
  have swap_columns (a b c : V) : (columns a b c).det = -(columns b a c).det := by
    simp [Matrix.det_fin_three, columns]
    ring
  have repeat_column (a c : V) : (columns a a c).det = 0 := by
    simp [Matrix.det_fin_three, columns]
  simp only [F]
  constructor
  · rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => swap_columns (X p) (Y p) (Z p))
  · calc
      (∫ p : V, (columns (X p) (X p) (Z p)).det) = ∫ _ : V, (0 : ℝ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun p => repeat_column (X p) (Z p))
      _ = 0 := integral_zero V ℝ
