import Mathlib

/-!
# A root a of F in R[X] gives F = (X - a) G

The question asks whether, for a ring `R` and `a ∈ R` a root of `F ∈ R[X]`, there is `G ∈ R[X]` with `F = (X - a) G`.
Formalized here: for a commutative ring `R`, `F : R[X]` and `a : R` with `F.eval a = 0`, there is `G` with `F = (X - C a) * G`.

Source: https://math.stackexchange.com/questions/652123
-/

namespace OMA.S_mse_652123

theorem main : ∀ (R : Type) [CommRing R] (F : Polynomial R) (a : R), F.eval a = 0 → ∃ G : Polynomial R, F = (Polynomial.X - Polynomial.C a) * G := by
  sorry

end OMA.S_mse_652123
