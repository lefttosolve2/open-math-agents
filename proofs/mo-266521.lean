import OMAStatements.S_mo_266521
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_266521.main := by
  intro G hG
  constructor
  · intro a
    constructor
    · constructor
      · intro x y h
        exact mul_left_cancel h
      · intro y
        refine ⟨a⁻¹ * y, ?_⟩
        simp
    · constructor
      · intro x y h
        exact mul_right_cancel h
      · intro y
        refine ⟨y * a⁻¹, ?_⟩
        simp
  · let invEquiv : Equiv.Perm G :=
      { toFun := fun x => x⁻¹
        invFun := fun x => x⁻¹
        left_inv := fun x => inv_inv x
        right_inv := fun x => inv_inv x }
    refine ⟨invEquiv, invEquiv, invEquiv, ?_⟩
    intro a b
    change (a * b)⁻¹ = b⁻¹ * a⁻¹
    simp [mul_inv_rev]
