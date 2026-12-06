import OMAStatements.S_mo_254860
import Mathlib

/-!
# Proof of mo-254860: Trivializing a character-twisted Galois action via an eigenvector

Uses left multiplication `f(x) = b * x : K →ₗ[K] K` by the nonzero eigenvector `b`, which is
bijective because `K` is a field and satisfies
`A.act g (b * x) = A.act g b * A.act g x = (χ g * b) * A.act g x = b * (χ g * A.act g x)`.
-/

namespace OMA.P_mo_254860

open OMA.S_mo_254860

theorem main_proof :
    ∀ (G K : Type*) [Group G] [Field K] (A : GAction G K)
      (χ : G →* Kˣ),
      (∀ g : G, (χ g : K) * (χ g : K) = 1) →
      ∀ b : K, b ≠ 0 →
      (∀ g : G, A.act g b = (χ g : K) * b) →
      ∃ f : K →ₗ[K] K, Function.Bijective f ∧
        ∀ g x, A.act g (f x) = f ((χ g : K) * A.act g x) := by
  intro G K _ _ A χ _ b hb heig
  refine ⟨LinearMap.mulLeft K b,
    ⟨fun _ _ h => mul_left_cancel₀ hb h, fun y => ⟨b⁻¹ * y, by simp [hb]⟩⟩, ?_⟩
  intro g x
  simp only [LinearMap.mulLeft_apply]
  rw [A.act_mulK, heig g]
  ring

end OMA.P_mo_254860

theorem OMA.solution : type_of% @OMA.S_mo_254860.main := OMA.P_mo_254860.main_proof
