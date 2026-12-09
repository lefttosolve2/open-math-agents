import Mathlib

theorem main {G H : Type} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ H V) (σ : Representation ℂ H W) (φ : V →ₗ[ℂ] W) :
    (∀ g : G, φ ∘ₗ ρ (f g) = σ (f g) ∘ₗ φ) ↔ (∀ h : H, φ ∘ₗ ρ h = σ h ∘ₗ φ) := by
  sorry