import OMAStatements.S_mo_430934
open OMA.S_mo_430934
namespace OMAAux_S_mo_430934

theorem main_aux :
    (∀ a b s t u v : ℂ,
      (hankel (a*s^4+b*u^4) (a*s^3*t+b*u^3*v)
        (a*s^2*t^2+b*u^2*v^2) (a*s*t^3+b*u*v^3)
        (a*t^4+b*v^4)).det = 0) ∧
    (hankel 0 0 1 0 0).det = -1  := by
  refine ⟨?_, ?_⟩
  · intro a b s t u v
    rw [hankel, Matrix.det_fin_three]
    simp
    ring
  · rw [hankel, Matrix.det_fin_three]
    simp
end OMAAux_S_mo_430934

theorem OMA.solution : type_of% @OMA.S_mo_430934.main := by exact @OMAAux_S_mo_430934.main_aux
