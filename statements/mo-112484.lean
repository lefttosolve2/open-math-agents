import Mathlib

/-!
# MathOverflow 112484: Comparing ideal class numbers of different orders

Source: https://mathoverflow.net/questions/112484
Credit: @YevhenDiachenko0

The asker considers a monic irreducible `P ∈ ℤ[X]`, the number field `K = ℚ[X]/(P)`, its ring of
integers `𝓞 K` and the order `R = ℤ[X]/(P)`, and states that `· ⊗_R 𝓞 K` gives a natural map from
ideal classes of `R` to ideal classes of `𝓞 K` "which is surjective if I am not wrong". We prove
this claim. The pair `(K, R)` is described as: `K` a number field, `θ ∈ 𝓞 K` with `ℚ[θ] = K`, and
`R = ℤ[θ] = Algebra.adjoin ℤ {θ} ⊆ 𝓞 K` (this is `ℤ[X]/(P)` for `P` the minimal polynomial of `θ`,
and every monic irreducible `P` arises this way from the root `θ` of `P` in `ℚ[X]/(P)`).
Ideal classes of the (possibly non-maximal) order `R` are taken in the standard sense of Mathlib's
`ClassGroup R` (invertible fractional ideals modulo principal ones, i.e. the Picard group), and the
map is `ClassGroup.extendedHom`, `[I] ↦ [I·𝓞 K]`, which is `I ↦ I ⊗_R 𝓞 K` on invertible ideals.
-/

open scoped nonZeroDivisors NumberField

namespace OMA.S_mo_112484

theorem main : ∀ (K : Type) [Field K] [NumberField K] (θ : 𝓞 K),
    Algebra.adjoin ℚ {(θ : K)} = ⊤ →
    Function.Surjective (ClassGroup.extendedHom (Algebra.adjoin ℤ {θ}) (𝓞 K)) := by
  sorry

end OMA.S_mo_112484
