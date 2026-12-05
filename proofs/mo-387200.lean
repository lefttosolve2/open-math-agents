import OMAStatements.S_mo_387200
import Mathlib

namespace OMA.P_mo_387200

theorem solution :
    ∀ (K V : Type) [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (f : Module.End K V),
      ∃ N ∈ Algebra.adjoin K {f}, ∃ S ∈ Algebra.adjoin K {f},
        IsNilpotent N ∧ S.IsSemisimple ∧ f = N + S :=
  fun _ _ _ _ _ _ _ f => f.exists_isNilpotent_isSemisimple

end OMA.P_mo_387200

theorem OMA.solution : type_of% @OMA.S_mo_387200.main :=
  OMA.P_mo_387200.solution
