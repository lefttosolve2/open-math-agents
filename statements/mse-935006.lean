import Mathlib

/-!
# A finite group with elements of orders 11 and 3 has at least 33 elements

The question: let `G` be a group with elements `a` of order `11` and `b` of order `3`; show that `|G| ≥ 33`. Stated for finite `G` (for infinite `G` there is nothing to prove). Both `11` and `3` divide `|G|`, they are coprime, so `33 ∣ |G|`.

Source: https://math.stackexchange.com/questions/935006
-/

namespace OMA.S_mse_935006

theorem main : ∀ (G : Type) [Group G] [Fintype G] (a b : G), orderOf a = 11 → orderOf b = 3 → 33 ≤ Fintype.card G := by
  sorry

end OMA.S_mse_935006
