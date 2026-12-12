import FormalConjectures.OEIS.«183128»

-- Credit: @science-prince for this shortening; original proof by @jlgmaarav.
-- Use the coefficient identity as the first equality, with its inputs inferred
-- from the target. Only the zeroth summand survives. The singleton observation
-- is the same as in the earlier proof of this registered warm-up.
theorem OMA.solution : type_of% @OeisA183128.a_0 :=
  (PowerSeries.coeff_subst' ⟨1, rfl⟩ _ _).trans
    (by rw [finsum_eq_single _ 0] <;> aesop)
