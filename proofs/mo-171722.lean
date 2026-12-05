import OMAStatements.S_mo_171722
import Mathlib

open MulAction Topology

theorem OMA.solution : type_of% @OMA.S_mo_171722.main := by
  constructor
  · intro G X _ _ _ _ _ _ _ x
    let e := (orbitEquivQuotientStabilizer G x).symm
    have h : Continuous e := by
      apply isQuotientMap_quotient_mk'.continuous_iff.mpr
      exact (continuous_id.smul continuous_const).subtype_mk _
    exact ⟨h.homeoOfEquivCompactToT2, fun g => orbitEquivQuotientStabilizer_symm_apply G x g⟩
  · intro M X _ _ _ _ _ _ _ x
    let e := Setoid.quotientKerEquivRange (fun m : M => m • x)
    have h : Continuous e := by
      apply isQuotientMap_quotient_mk'.continuous_iff.mpr
      exact (continuous_id.smul continuous_const).subtype_mk _
    exact ⟨h.homeoOfEquivCompactToT2, fun _ => rfl⟩
