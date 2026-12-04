import OMAStatements.S_mo_72584

open OMA.S_mo_72584
open scoped Manifold ContDiff
theorem OMA.solution : type_of% @OMA.S_mo_72584.main := by
  intro E _ _ _ G _ _ _ _ _ _ P Q hP hQ hPQ f g h
  have hmix := congrArg (fun X => X h) (hPQ.2 f g)
  have h₁ := congrArg (fun X => X h) (hP.2 f g)
  have h₂ := congrArg (fun X => X h) (hQ.2 f g)
  simp only [LinearMap.add_apply, Derivation.add_apply, Derivation.commutator_apply,
    map_add] at hmix h₁ h₂
  unfold tensorLieDerivative
  rw [Derivation.commutator_apply]
  constructor
  · linear_combination hmix - h₁ - h₂
  · constructor <;> abel
