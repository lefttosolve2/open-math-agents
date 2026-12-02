import OMAStatements.S_mo_356194
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_356194.main := by
  intro R _
  constructor
  · rintro ⟨h⟩
    have key : ∀ (a : R) (n : ℤ), a • n = n * (a • (1:ℤ)) := by
      intro a n
      have := map_zsmul (DistribMulAction.toAddMonoidHom ℤ a) n (1:ℤ)
      simpa [mul_comm] using this
    refine ⟨?_⟩
    exact
      { toFun := fun r => r • (1:ℤ)
        map_one' := one_smul _ _
        map_zero' := zero_smul _ _
        map_add' := fun a b => add_smul _ _ _
        map_mul' := fun a b => by
          show (a*b) • (1:ℤ) = (a • (1:ℤ)) * (b • (1:ℤ))
          rw [mul_smul, key, mul_comm] }
  · rintro ⟨f⟩
    exact ⟨Module.compHom ℤ f⟩
