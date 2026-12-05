import OMAStatements.S_mo_415555

/-!
# Characterization of strong measurability via a target sigma-algebra (proof of OMA.S_mo_415555.main)
-/

namespace OMA.Proof_mo_415555

open MeasureTheory TopologicalSpace
universe u

lemma main_proof : type_of% @OMA.S_mo_415555.main := by
  intro E _ _ _
  constructor
  · rintro ⟨m, hm⟩
    let : MeasurableSpace E := m
    have hP : IsProbabilityMeasure (Measure.dirac (0 : E)) := inferInstance
    have hsm : StronglyMeasurable (id : E → E) :=
      (hm E m (Measure.dirac 0) hP id).2 measurable_id
    obtain ⟨s, hs_count, hs_sub⟩ := hsm.isSeparable_range
    exact ⟨⟨s, hs_count, fun x => hs_sub (Set.mem_range_self x)⟩⟩
  · intro hsep
    refine ⟨borel E, fun Ω mΩ P _ X => ?_⟩
    let : MeasurableSpace Ω := mΩ
    let : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
    exact ⟨fun hX => hX.measurable, fun hX => hX.stronglyMeasurable⟩

end OMA.Proof_mo_415555

theorem OMA.solution : type_of% @OMA.S_mo_415555.main :=
  OMA.Proof_mo_415555.main_proof
