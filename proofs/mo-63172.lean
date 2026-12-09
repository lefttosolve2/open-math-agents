import OMAStatements.S_mo_63172

open OMA.S_mo_63172
open CategoryTheory CategoryTheory.Limits
universe v u w t

theorem OMA.solution : type_of% @OMA.S_mo_63172.main := by
  intro C _ J _ F c
  constructor
  · intro h X
    exact ⟨(Limits.Cone.isLimitCoyonedaEquiv c).toFun h.some (Opposite.op X)⟩
  · intro h
    exact ⟨coyonedaJointlyReflectsLimits F c (fun X => (h X.unop).some)⟩
