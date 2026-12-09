import Mathlib

/-!
# Constructing non-torsion rational points (over $\mathbb{Q}$) on elliptic curves of rank $>1$

Source: https://mathoverflow.net/questions/55423
Credit: @PetrouilFan

The source asks how to *construct* a point of infinite order on `E(ℚ)` when the rank of `E(ℚ)`
is at least 2 (allowing the Birch–Swinnerton-Dyer conjecture to identify the analytic and the
algebraic rank). The construction discussed there (a modular parametrisation `X₀(N) → E`, its
ramification points on the imaginary axis, and the trace of their images to `E(ℚ)`) cannot be
expressed with the current Mathlib API: there is no `X₀(N)`, no Heegner point and no modular
parametrisation. The statement therefore records the existence content of the question:

  an elliptic curve over `ℚ` of Mordell–Weil rank at least 2 has a rational point of
  infinite order.

Reading of the source:
* "elliptic curve over `ℚ`" is `E : WeierstrassCurve ℚ` with `[E.IsElliptic]`.
* "the rank of `E(ℚ)`" is the Mordell–Weil rank, i.e. the `ℤ`-module rank of the torsion-free
  quotient `E(ℚ) ⧸ E(ℚ)_tors`. This equals `dim_ℚ (E(ℚ) ⊗ ℚ)` once `E(ℚ)` is finitely
  generated (Mordell–Weil); finite generation is not needed to state it.
* "point of infinite order" is a point outside the torsion subgroup.
-/

namespace OMA.S_mo_55423

open WeierstrassCurve

/-- The Mordell–Weil rank of `E(ℚ)`: the `ℤ`-module rank of `E(ℚ)` modulo its torsion
subgroup. -/
noncomputable def mwRank (E : WeierstrassCurve ℚ) : Cardinal :=
  Module.rank ℤ (E.toAffine.Point ⧸ AddCommGroup.torsion E.toAffine.Point)

/-- An elliptic curve over `ℚ` whose Mordell–Weil rank is at least 2 has a rational point of
infinite order. -/
theorem main : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], 2 ≤ mwRank E →
    ∃ P : E.toAffine.Point, P ∉ AddCommGroup.torsion E.toAffine.Point := by
  sorry

end OMA.S_mo_55423
