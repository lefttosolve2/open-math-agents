import OMAStatements.S_mo_326406

namespace OMA.Mo326406

abbrev WitnessGroup := DihedralGroup 4 × Multiplicative (ZMod 2)

def differenceSet : Finset WitnessGroup :=
  {(1, 1), (1, Multiplicative.ofAdd 1), (.sr 0, 1), (.r 1, 1),
    (.sr 2, Multiplicative.ofAdd 1), (.r 3, 1)}

end OMA.Mo326406

open OMA.Mo326406 in
theorem OMA.solution : type_of% @OMA.S_mo_326406.main := by
  refine ⟨WitnessGroup, inferInstance, inferInstance, inferInstance, differenceSet, 2, ?_⟩
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact ⟨(.r 1, 1), (.sr 0, 1), by decide +kernel⟩
