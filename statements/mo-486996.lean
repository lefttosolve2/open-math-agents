import Mathlib

/-!
# Existence of quasi-invariant smooth function with eigencharacter for reductive Lie group
Source: https://mathoverflow.net/questions/486996

We work in real vector-space coordinates on the Lie algebra, with `act` denoting
its adjoint action. The quoted invariant bump theorem is supplied as the first
existence hypothesis. The criterion works for any action for which that bump
exists. Membership in the complex copy of the real unit interval expresses (1).
-/

namespace OMA.S_mo_486996

open Filter Topology

theorem main : ∀ {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : G → E → E) (η : G →* Circle) (X : E) (Ω : Set E),
    (∃ b : E → ℝ, ContDiff ℝ ⊤ b ∧ (∀ Y, b Y ∈ Set.Icc 0 1) ∧
      (∀ᶠ Y in 𝓝 X, b Y = 1) ∧ tsupport b ⊆ Ω ∧ ∀ g Y, b (act g Y) = b Y) →
    ((∃ f : E → ℂ, ContDiff ℝ ⊤ f ∧
      (∀ Y, f Y ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1) ∧
      (∀ᶠ Y in 𝓝 X, f Y = 1) ∧ tsupport f ⊆ Ω ∧
      ∀ g Y, f (act g Y) = (η g : ℂ) * f Y) ↔ ∀ g, η g = 1) := by
  sorry

end OMA.S_mo_486996
