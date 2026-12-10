import Mathlib

namespace OMA.S_mo_30661

/-!
MathOverflow 30661: Non-homeomorphic spaces that have continuous bijections between them
https://mathoverflow.net/questions/30661

There exist two topological spaces `X` and `Y` and a continuous bijection `f : X → Y`
such that `X` and `Y` are not homeomorphic (`IsEmpty (X ≃ₜ Y)`).
-/

theorem main :
    ∃ (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y) (f : X → Y),
      @Continuous X Y tX tY f ∧ Function.Bijective f ∧ IsEmpty (@Homeomorph X Y tX tY) := by
  sorry

end OMA.S_mo_30661
