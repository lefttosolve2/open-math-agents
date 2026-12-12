import Mathlib

/-!
# The construction of the 257gon

Source: https://mathoverflow.net/questions/182674
Credit: @bry789123-star

The post starts from this fact: if `ζ` is a complex primitive 257th root of
unity, then the Galois group of `ℚ(ζ)` over `ℚ` is cyclic of order `256`.
That fact is what is stated here, with the Galois group taken as the group of
`ℚ`-algebra automorphisms of the subfield `ℚ(ζ)` of `ℂ`.
The post's wider question (how to make sense of the coefficients of the
quadratic polynomials it lists) is not what is stated.
-/

namespace OMA.S_mo_182674

theorem main : ∀ ζ : ℂ, IsPrimitiveRoot ζ 257 →
    IsCyclic ((IntermediateField.adjoin ℚ {ζ}) ≃ₐ[ℚ] (IntermediateField.adjoin ℚ {ζ})) ∧
    Nat.card ((IntermediateField.adjoin ℚ {ζ}) ≃ₐ[ℚ] (IntermediateField.adjoin ℚ {ζ}))
      = 256 := by
  sorry

end OMA.S_mo_182674
