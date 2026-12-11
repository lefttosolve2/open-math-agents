import Mathlib

/-!
# An onto ring homomorphism sends 1 to the unit element

The question (Herstein 3.4.20): if `R` is a ring with unit element `1` and `φ` is a homomorphism of `R` onto `R′`, prove that `φ(1)` is the unit element of `R′`. Stated for a multiplicative, additive map `φ : R →ₙ+* R′` (not assumed to preserve `1`) between rings with unit. Pick `r` with `φ(r) = 1`; then `φ(1) = φ(1)·φ(r) = φ(1·r) = φ(r) = 1`.

Source: https://math.stackexchange.com/questions/1241280
-/

namespace OMA.S_mse_1241280

theorem main : ∀ (R S : Type) [Ring R] [Ring S] (φ : R →ₙ+* S), Function.Surjective φ → φ 1 = 1 := by
  sorry

end OMA.S_mse_1241280
