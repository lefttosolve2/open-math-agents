import Mathlib

/-!
# Ha = Hb if and only if ab⁻¹ ∈ H

The question: for a subgroup `H` of a group `G` and `a, b ∈ G`, show that `Ha = Hb` if and only if `ab⁻¹ ∈ H`. Right cosets are stated as images `{ha : h ∈ H}`. If `Ha = Hb`, then `a = 1·a ∈ Hb`, so `a = hb` and `ab⁻¹ = h ∈ H`; conversely `ha = (h·ab⁻¹)b` and `hb = (h·(ab⁻¹)⁻¹)a`.

Source: https://math.stackexchange.com/questions/1136168
-/

namespace OMA.S_mse_1136168

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G) (a b : G), (fun h => h * a) '' (H : Set G) = (fun h => h * b) '' (H : Set G) ↔ a * b⁻¹ ∈ H := by
  sorry

end OMA.S_mse_1136168
