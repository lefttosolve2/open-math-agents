import OMAStatements.S_mo_171722
import Mathlib

open MulAction in
theorem OMA.solution : type_of% @OMA.S_mo_171722.main := by
  refine ⟨?_, ?_⟩
  · intro G X _ _ _ _ _ _ _ x
    have : CompactSpace (G ⧸ stabilizer G x) := Quotient.compactSpace
    have hc : Continuous (orbitEquivQuotientStabilizer G x).symm := by
      rw [Topology.IsQuotientMap.continuous_iff isQuotientMap_quotient_mk']
      exact (continuous_id.smul continuous_const).subtype_mk _
    refine ⟨hc.homeoOfEquivCompactToT2, fun g => ?_⟩
    rfl
  · intro M X _ _ _ _ _ _ _ x
    have hc : Continuous (Setoid.quotientKerEquivRange (fun m : M => m • x)) := by
      rw [Topology.IsQuotientMap.continuous_iff isQuotientMap_quotient_mk']
      exact (continuous_id.smul continuous_const).subtype_mk _
    exact ⟨hc.homeoOfEquivCompactToT2, fun m => rfl⟩

