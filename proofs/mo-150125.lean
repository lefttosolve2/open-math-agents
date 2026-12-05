import OMAStatements.S_mo_150125

open OMA.S_mo_150125

namespace OMA.P_mo_150125
end OMA.P_mo_150125

theorem OMA.solution : type_of% @OMA.S_mo_150125.main := by
  intro E _ _ O
  have h2 : ‖(2:ℝ)‖ = 2 := by norm_num
  refine ⟨contDiff_const_smul _, contDiff_const_smul _, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [norm_smul, h2]
    constructor <;> rintro ⟨h1, h3⟩ <;> constructor <;> linarith
  · intro x
    rw [smul_smul]
    norm_num
  · intro x
    rw [smul_smul]
    norm_num
  · intro x
    exact O.map_smul _ _
