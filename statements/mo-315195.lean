import Mathlib

/-!
# Descent of the specified linear lift between compact flat manifolds

MathOverflow 315195 asks whether the linear map obtained from a surjection
on fundamental groups must descend when the source has larger dimension.
https://mathoverflow.net/questions/315195

A compact flat manifold is presented in deck coordinates by a free isometric
action on Euclidean space with full translation subgroup the integer lattice.
The premise specifies the restriction to those deck translations. Descent
means the orbit of the image depends only on the source orbit.
-/

open scoped BigOperators

namespace OMA.S_mo_315195

def IsTranslation {V : Type} {Γ : Type} (act : Γ → (V → ℝ) → V → ℝ)
    (g : Γ) (v : V → ℝ) : Prop :=
  ∀ x, act g x = x + v

def latticeCast {V : Type} (v : V → ℤ) : V → ℝ := fun i => v i

structure FlatDeck (V Γ : Type) [Fintype V] [Group Γ] where
  act : Γ → (V → ℝ) → V → ℝ
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ g h x, act (g * h) x = act g (act h x)
  free : ∀ g x, act g x = x → g = 1
  metric : ∀ g x y, ∑ i, (act g x i - act g y i) ^ 2 = ∑ i, (x i - y i) ^ 2
  lattice : ∀ v, (∃ g, IsTranslation act g v) ↔ ∃ z, latticeCast z = v

theorem main :
    ∀ (V W Γ Δ : Type) [Fintype V] [Fintype W] [Group Γ] [Group Δ],
    Fintype.card W < Fintype.card V →
    ∀ (A : FlatDeck V Γ) (B : FlatDeck W Δ) (f : Γ →* Δ),
      Function.Surjective f →
    ∀ T : (V → ℝ) →ₗ[ℝ] (W → ℝ),
      (∀ g v, IsTranslation A.act g v → IsTranslation B.act (f g) (T v)) →
      ∀ x y, (∃ g, A.act g x = y) → ∃ h, B.act h (T x) = T y := by
  sorry

end OMA.S_mo_315195
