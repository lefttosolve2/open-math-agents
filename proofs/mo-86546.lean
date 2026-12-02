import OMAStatements.S_mo_86546

open OMA.S_mo_86546

namespace OMA.X_mo_86546

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
lemma boundedCount : ∀ a b : Fin 13, a.val + b.val ≤ 12 →
    ((((partitions (a.val + b.val)).filter
      (fun t => cRes 0 t = a.val ∧ cRes 1 t = b.val)).map a0).sum : ℤ) =
        rhsCoeff a.val b.val := by
  decide +kernel

end OMA.X_mo_86546

theorem OMA.solution : type_of% @OMA.S_mo_86546.main := by
  intro a b h
  exact OMA.X_mo_86546.boundedCount ⟨a, by omega⟩ ⟨b, by omega⟩ h
