import Mathlib

/-!
# span{u, v, w} = span{u + v, v + w, w + u}

The question: given vectors `u, v, w` in a vector space `V`, prove that `Span{u, v, w} = Span{u + v, v + w, w + u}`. Real scalars (the halving needs `2 ≠ 0`). `u = ½((u + v) − (v + w) + (w + u))` and similarly for `v`, `w`; the other inclusion is immediate.

Source: https://math.stackexchange.com/questions/2985086
-/

namespace OMA.S_mse_2985086

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (u v w : V), Submodule.span ℝ ({u, v, w} : Set V) = Submodule.span ℝ ({u + v, v + w, w + u} : Set V) := by
  sorry

end OMA.S_mse_2985086
