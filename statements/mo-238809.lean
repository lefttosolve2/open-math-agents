import Mathlib

/-!
# Is every Polish ring topology on ℂ defined by an absolute value?

Source: https://mathoverflow.net/questions/238809
-- Credit: @max-otc

Claim (the asker's question, stated as a conjecture): every Polish ring topology on the field
`K ≅ ℂ` (the algebraically closed field of characteristic 0 and cardinality continuum) is defined
by an absolute value. The answers refute this, so the proof may be a disproof.

Conventions: `K` is modelled by the type `ℂ` with an arbitrary topology `t`, not necessarily the
standard one. A ring topology is one for which addition and multiplication are continuous.
Polish means separable and completely metrizable (`PolishSpace`). The topology `t` is defined by
an absolute value `v : AbsoluteValue ℂ ℝ` (a multiplicative norm with values in `[0, ∞)`) when
`t` is the metric topology of `(x, y) ↦ v (x - y)`: a set `s` is open iff every point `x ∈ s` has
some `ε > 0` with `{y | v (y - x) < ε} ⊆ s`.
-/

namespace OMA.S_mo_238809

theorem main :
    ∀ t : TopologicalSpace ℂ,
      @ContinuousAdd ℂ t _ → @ContinuousMul ℂ t _ → @PolishSpace ℂ t →
        ∃ v : AbsoluteValue ℂ ℝ,
          ∀ s : Set ℂ, @IsOpen ℂ t s ↔
            ∀ x ∈ s, ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℂ, v (y - x) < ε → y ∈ s := by
  sorry

end OMA.S_mo_238809
