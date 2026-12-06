import Mathlib

/-!
# Image of the typenorm on the class group of a cyclic quartic CM-field

Source: https://mathoverflow.net/questions/179602
Credit: @kent234535

Let `K` be a cyclic CM-field of degree `4` over `ℚ` (that is, `K / ℚ` is a cyclic Galois
extension of degree `4`, `K` is totally complex, and `K` is a quadratic extension of a
totally real quadratic number field `K₀`). Let `σ` be a generator of `Gal(K/ℚ)`, and
consider the map on `Cl(𝓞 K)` sending `[𝔭] ↦ [𝔭 𝔭^σ]` for degree 1 prime ideals `𝔭`.

The source asks about the claim (Lemma 6.5 of Bröker–Gruenewald–Lauter) that the image of
this map contains all squares in `Cl(𝓞 K)`.
-/

namespace OMA.S_mo_179602

open NumberField

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      Module.finrank ℚ K = 4 →
      IsTotallyComplex K →
      (∃ K₀ : IntermediateField ℚ K,
        Module.finrank ℚ K₀ = 2 ∧ IsTotallyReal K₀) →
      ∀ σ : K ≃ₐ[ℚ] K, Subgroup.zpowers σ = ⊤ →
        ∀ x : ClassGroup (𝓞 K),
          ∃ 𝔭 : Ideal (𝓞 K),
            𝔭 ≠ ⊥ ∧ 𝔭.IsPrime ∧ Nat.Prime (Ideal.absNorm 𝔭) ∧
            ∃ hprod : 𝔭 * Ideal.map (RingOfIntegers.mapRingHom σ.toRingHom) 𝔭 ∈
                nonZeroDivisors (Ideal (𝓞 K)),
              ClassGroup.mk0
                ⟨𝔭 * Ideal.map (RingOfIntegers.mapRingHom σ.toRingHom) 𝔭, hprod⟩ = x ^ 2 := by
  sorry

end OMA.S_mo_179602
