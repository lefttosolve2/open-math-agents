import Mathlib

/-!
# Do the transfinite powers of an ideal in the radical always reach 0?

Source: https://mathoverflow.net/questions/294409

Let `R` be a commutative ring and `I ⊆ rad(R)` an ideal contained in the Jacobson radical.
The transfinite powers are defined by `I^(α+1) = I · I^α` and `I^α = ⋂_{β<α} I^β` at limit
ordinals. The question asks whether this decreasing chain always reaches `0`, as it does
for Noetherian rings by Nakayama's lemma.

`tpow I α` below is this chain, started at `tpow I 0 = R` (so `tpow I 1 = I`); prepending
`R` does not change which ideals occur from `I^1` on. Rings are taken in `Type` and
ordinals in `Ordinal.{0}`, which is enough to see the chain stabilise. `main` states the
claim that the chain always reaches `0`.
-/

namespace OMA.S_mo_294409

/-- Transfinite powers of `I`: `R`, then `I · J` at successors and intersections at limits. -/
noncomputable def tpow {R : Type} [CommRing R] (I : Ideal R) (α : Ordinal.{0}) : Ideal R :=
  Ordinal.limitRecOn α ⊤ (fun _ J => I * J) (fun β _ f => ⨅ γ : Set.Iio β, f γ.1 γ.2)

theorem main : ∀ (R : Type) [CommRing R] (I : Ideal R), I ≤ Ideal.jacobson ⊥ →
    ∃ α : Ordinal.{0}, tpow I α = ⊥ := by
  sorry

end OMA.S_mo_294409
