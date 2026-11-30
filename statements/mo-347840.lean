import Mathlib

/-!
# Properness of precomposition for split surjections
Source: https://mathoverflow.net/questions/347840

A continuous map admitting a continuous section induces a proper
precomposition map on compact-open function spaces into every compact
Hausdorff target. The argument uses only Hausdorffness of the target.
-/

namespace OMA.S_mo_347840

theorem main :
    ∀ (A B X : Type*) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
      [T2Space X] (f : C(A, B)) (s : C(B, A)), Function.RightInverse s f →
      IsProperMap (fun g : C(B, X) => g.comp f) := by
  sorry

end OMA.S_mo_347840
