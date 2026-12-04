import OMAStatements.S_mo_241877

namespace OMA.P_mo_241877
open OMA.S_mo_241877

theorem solution : ∀ {M : Type*} [AddCommGroup M] (d : M →+ M),
  (∀ x, d (d x) = 0) →
  (∀ x, coneD d (coneD d x) = 0) ∧
  (∀ x, coneD d (coneH x) + coneH (coneD d x) = x) ∧
  (∀ x, coneD d (x,0) = (d x,0)) := by
  intro M _ d hd
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · ext <;> simp [coneD, hd]
  · ext <;> simp [coneD, coneH]
  · ext <;> simp [coneD]

end OMA.P_mo_241877

theorem OMA.solution : type_of% @OMA.S_mo_241877.main := OMA.P_mo_241877.solution
