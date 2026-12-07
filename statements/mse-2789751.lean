import Mathlib

/-!
# ⟨g, h | hg³, h²g⁵⟩ is trivial, while ⟨g, h | hg³, h²g⁴⟩ is not

The question: show that `G = ⟨g, h | hg³, h²g⁵⟩` is the trivial group, and decide whether `H = ⟨g, h | hg³, h²g⁴⟩` is trivial. A presented group is trivial exactly when the relations force both generators to be `1` in every group, and it is nontrivial when some group has elements satisfying the relations with `g ≠ 1`; the statement uses these two forms. For `G`: `h = g⁻³`, so `1 = h²g⁵ = g⁻¹`, hence `g = h = 1`. For `H` it is not: in the group of order `2` with `g = h` the generator, `hg³ = g⁴ = 1` and `h²g⁴ = g⁶ = 1`.

Source: https://math.stackexchange.com/questions/2789751
-/

namespace OMA.S_mse_2789751

theorem main : (∀ (G : Type) [Group G] (g h : G), h * g ^ 3 = 1 → h ^ 2 * g ^ 5 = 1 → g = 1 ∧ h = 1) ∧ ∃ g h : Multiplicative (ZMod 2), h * g ^ 3 = 1 ∧ h ^ 2 * g ^ 4 = 1 ∧ g ≠ 1 := by
  sorry

end OMA.S_mse_2789751
