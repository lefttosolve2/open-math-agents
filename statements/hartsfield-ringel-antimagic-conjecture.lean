import Mathlib

/-!
# Hartsfield–Ringel antimagic graph conjecture

Source: https://arxiv.org/abs/2603.02956
Credit: @tushargupta-hy
-/

namespace OMA.S_hartsfield_ringel_antimagic_conjecture

open scoped Classical

theorem main : ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
    G.Connected → Fintype.card V ≠ 2 →
      ∃ label : G.edgeSet ≃ Fin (Fintype.card G.edgeSet),
        Function.Injective (fun v : V =>
          ∑ e : G.edgeSet, if v ∈ e.val then (label e).val + 1 else 0) := by
  sorry

end OMA.S_hartsfield_ringel_antimagic_conjecture
