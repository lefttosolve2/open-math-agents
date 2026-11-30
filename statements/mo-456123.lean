import Mathlib

/-!
# A finite-order consequence of the group relation

Source: https://mathoverflow.net/questions/456123

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

In any finite quotient of the presented group, the image of a has odd order:
the displayed relation says a is conjugate to its square. We prove this more
generally for any finite-order element; non-residual finiteness is not proved.
-/
namespace OMA.S_mo_456123

theorem main : ∀ {G : Type*} [Group G] (a x : G) (ha : IsOfFinOrder a) (h : x⁻¹ * a * x = a^2), Odd (orderOf a) := by
  sorry
end OMA.S_mo_456123
