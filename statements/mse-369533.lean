import Mathlib

/-!
# An identity of a subring of an integral domain is the identity of the domain

The question asks how to show `1_S = 1_R` when `S` is a subring with identity `1_S` of an integral domain `R`.
Formalized here: if `e ≠ 0` lies in a subset `S` of a domain `R` and acts as an identity on `S`
(`e * s = s` for `s ∈ S`), then `e = 1`.

Source: https://math.stackexchange.com/questions/369533
-/

namespace OMA.S_mse_369533

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] (S : Set R) (e : R), e ∈ S → e ≠ 0 →
    (∀ s ∈ S, e * s = s) → e = 1 := by
  sorry

end OMA.S_mse_369533
