import FormalConjectures.OEIS.«158110»

-- Shorter proof: @rabinpatra. The zero constant coefficient is definitionally nilpotent.
open OeisA158110 PowerSeries

theorem OMA.solution : type_of% @OeisA158110.a_1 := by
  rw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_single _ 1]
  · simp [coeff_exp, logSeries]
  · rintro (_ | _ | d) hd <;> simp_all [coeff_one_pow, logSeries]
