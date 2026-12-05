import OMAStatements.S_mo_353150

namespace OMA.P_mo_353150
open OMA.S_mo_353150

theorem solution : ∀ (x y z : ℤ),
    expand row x y z = 3*schur3 x y z+schur21 x y z+x*y*z ∧
    expand hook x y z = 5*schur3 x y z+3*schur21 x y z+x*y*z ∧
    expand column x y z = 3*schur3 x y z+schur21 x y z+x*y*z := by
  have hr1 : tableaux [3] row = 1 := by decide
  have hr2 : tableaux [1, 2] row = 1 := by decide
  have hr3 : tableaux [1, 1, 1] row = 1 := by decide
  have hh1 : tableaux [3] hook = 1 := by decide
  have hh2 : tableaux [1, 2] hook = 2 := by decide
  have hh3 : tableaux [1, 1, 1] hook = 2 := by decide
  have hc1 : tableaux [3] column = 1 := by decide
  have hc2 : tableaux [1, 2] column = 1 := by decide
  have hc3 : tableaux [1, 1, 1] column = 1 := by decide
  intro x y z
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [expand, schur3, schur21]
    rw [hr1, hr2, hr3]; norm_num; ring
  · dsimp only [expand, schur3, schur21]
    rw [hh1, hh2, hh3]; norm_num; ring
  · dsimp only [expand, schur3, schur21]
    rw [hc1, hc2, hc3]; norm_num; ring

end OMA.P_mo_353150

theorem OMA.solution : type_of% @OMA.S_mo_353150.main := OMA.P_mo_353150.solution
