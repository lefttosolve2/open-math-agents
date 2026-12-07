import Mathlib

/-!
# o(g³) = 2 does not force o(g) = 6

The question: prove or disprove that in a group, `o(g³) = 2` implies `o(g) = 6`. It is false: in the group of order `2` (here `Multiplicative (ZMod 2)`), the generator `g` has `g³ = g` of order `2`, while `o(g) = 2`.

Source: https://math.stackexchange.com/questions/4375660
-/

namespace OMA.S_mse_4375660

theorem main : ¬ ∀ (G : Type) [Group G] (g : G), orderOf (g ^ 3) = 2 → orderOf g = 6 := by
  sorry

end OMA.S_mse_4375660
