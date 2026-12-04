import OMAStatements.S_mo_214996

namespace OMA.P_mo_214996
open OMA.S_mo_214996 Matrix

theorem solution : ∀ a b x : ℝ,
    (!![x, -a, 0; -a, x, -b; 0, -b, x] : Matrix (Fin 3) (Fin 3) ℝ).det =
      x * (x ^ 2 - a ^ 2 - b ^ 2) := by
  intro a b x
  simp [Matrix.det_fin_three]
  ring

end OMA.P_mo_214996

theorem OMA.solution : type_of% @OMA.S_mo_214996.main := OMA.P_mo_214996.solution
