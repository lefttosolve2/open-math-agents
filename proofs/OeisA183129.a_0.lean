import FormalConjectures.OEIS.«183129»

/-! Only the zeroth power of the inner series contributes to the constant coefficient. -/

open PowerSeries OeisA183129

theorem OMA.solution : type_of% @OeisA183129.a_0 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_single _ 0] <;> aesop
