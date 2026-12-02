import Mathlib

/-!
# A finite group with more than one element has an element of prime order

The question asks for a proof that a finite group `G` with more than one element has an element of prime order.
Formalized here: for a finite group `G` with `1 < Nat.card G`, some `g : G` has prime order.

Source: https://math.stackexchange.com/questions/286507
-/

namespace OMA.S_mse_286507

theorem main : ∀ (G : Type) [Group G] [Finite G], 1 < Nat.card G → ∃ g : G, (orderOf g).Prime := by
  sorry

end OMA.S_mse_286507
