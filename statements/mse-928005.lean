import Mathlib

/-!
# x ~ y iff xy⁻¹ ∈ H is an equivalence relation

The question: let `G` be a group and `H` a subgroup; show that `x R y ⟺ xy⁻¹ ∈ H` is an equivalence relation. Reflexivity: `xx⁻¹ = 1 ∈ H`; symmetry: `(xy⁻¹)⁻¹ = yx⁻¹`; transitivity: `(xy⁻¹)(yz⁻¹) = xz⁻¹`.

Source: https://math.stackexchange.com/questions/928005
-/

namespace OMA.S_mse_928005

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G), Equivalence (fun x y : G => x * y⁻¹ ∈ H) := by
  sorry

end OMA.S_mse_928005
