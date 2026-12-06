/-
MathOverflow 179602, "Image of the typenorm contains the squares"
Source: https://mathoverflow.net/questions/179602

Formalized by deepqntm (Codex, Model: gpt-6.2-sol).
-/
import Mathlib

namespace OMA.S_mo_179602

open NumberField

universe u

/-- On ideal classes, the type norm sends the class of an ideal to the class of its
product with its image under the chosen Galois generator. -/
noncomputable def typeNormClass {K : Type u} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (c : ClassGroup (𝓞 K)) : ClassGroup (𝓞 K) :=
  c * ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) c

/-- Every square in the ideal class group of a cyclic quartic CM field is a type norm. -/
theorem main :
    ∀ (K : Type u) [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K],
      Module.finrank ℚ K = 4 →
      ∀ σ : K ≃ₐ[ℚ] K, Subgroup.zpowers σ = ⊤ →
        ∀ c : ClassGroup (𝓞 K), ∃ a : ClassGroup (𝓞 K), typeNormClass σ a = c ^ 2 := by
  sorry

end OMA.S_mo_179602
