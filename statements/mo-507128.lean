import Mathlib

/-!
# MathOverflow 507128: Embeddability order on Picard groups

Source: https://mathoverflow.net/questions/507128
Credit: @YevhenDiachenko0

The post orders `Pic(R)` by `[M] ≤ [N]` iff there is an injective `R`-linear map `M → N`, and
focuses on rings with `R = Q(R)` (every element is a unit or a zero divisor). Main question:
can some `[M] ∈ Pic(R)` of infinite order be comparable to `[R]`? Equivalently (as the post
notes), can such an `R` have an invertible proper ideal?

The statement asks for a commutative ring `R` in which every element is a unit or a zero
divisor (that is, `R` is its own total ring of fractions), with an ideal `I ≠ R` that is an
invertible `R`-module (Mathlib's `Module.Invertible`: the canonical map `I^∨ ⊗ I → R` is
bijective, equivalent to `I ⊗ N ≅ R` for some `N`) and whose class in `Pic(R)` has infinite
order. Since `I ⊆ R`, the inclusion witnesses `[I] ≤ [R]`. So the statement settles both
forms of the question.
-/

namespace OMA.S_mo_507128

theorem main : ∃ (R : Type) (_ : CommRing R),
    (∀ r : R, IsUnit r ∨ ∃ s : R, s ≠ 0 ∧ r * s = 0) ∧
    ∃ I : Ideal R, I ≠ ⊤ ∧ ∃ (_ : Module.Invertible R I),
      ∀ n : ℕ, 0 < n → CommRing.Pic.mk R I ^ n ≠ 1 := by
  sorry

end OMA.S_mo_507128
