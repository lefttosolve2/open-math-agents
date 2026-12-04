import Mathlib

/-!
# If abc and cba are always conjugate then the group is abelian

The question asks to prove that a group `G` is abelian when, for all `a, b, c ∈ G`, the elements `abc` and `cba` are conjugate.
Formalized here with `IsConj` for conjugacy.

Source: https://math.stackexchange.com/questions/823835
-/

namespace OMA.S_mse_823835

theorem main : ∀ (G : Type) [Group G], (∀ a b c : G, IsConj (a * b * c) (c * b * a)) → ∀ x y : G, x * y = y * x := by
  sorry

end OMA.S_mse_823835
