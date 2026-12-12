import OMAStatements.S_mo_497600
import Mathlib

open PowerSeries
theorem OMA.solution : type_of% @OMA.S_mo_497600.main := by
  constructor
  · intro R _ _ x z t h
    refine ⟨?_,?_,?_⟩
    · linear_combination h
    · linear_combination h
    · linear_combination x*h
  · intro R _ _
    refine ⟨⟨1+X,by ring⟩,?_⟩
    intro a b x t h
    have hd := X_pow_dvd_iff.mp h 2 (by decide)
    let q := (1+X*a)*(1+X*b+X*(1+X*a)^2)
    have eq : x*(t+x^2) = X^2*q := by unfold x t q; ring
    rw [eq,show 2=0+2 by rfl,coeff_X_pow_mul,coeff_zero_eq_constantCoeff_apply] at hd
    simpa [q] using hd
