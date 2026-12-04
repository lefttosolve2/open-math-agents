import OMAStatements.S_mo_372590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372590.main := by
  intro R M _ _ _ _
  constructor
  · rintro ⟨B, -, hB⟩
    exact ⟨(LinearEquiv.ofBijective B hB).rTensor M ≪≫ₗ Module.Invertible.linearEquiv R M⟩
  · rintro ⟨e⟩
    refine ⟨TensorProduct.curry e.toLinearMap, fun x y => ?_, Module.Invertible.bijective_curry e⟩
    simp [Module.Invertible.tmul_comm (R := R) (m₁ := x) (m₂ := y)]
