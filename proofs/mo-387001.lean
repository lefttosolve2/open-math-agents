import OMAStatements.S_mo_387001

open OMA.S_mo_387001 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_387001.main := by
  intro X Y Z
  have h (a b c : V) : (columns a b c).det = -(columns b a c).det := by
    simp [Matrix.det_fin_three, columns]
    ring
  constructor
  · unfold F
    rw [show (fun p : V => (columns (X p) (Y p) (Z p)).det) =
        (fun p : V => -(columns (Y p) (X p) (Z p)).det) from funext fun p => h _ _ _]
    exact integral_neg _
  · have e (p : V) : (columns (X p) (X p) (Z p)).det = 0 := by
      have hh := h (X p) (X p) (Z p)
      linarith
    simp [F, e]
