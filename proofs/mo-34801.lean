import OMAStatements.S_mo_34801

/-!
Both sides are classes modulo "same real part", and the real part of `Complex.log z` is
`Real.log ‖z‖`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_34801.main := by
  intro F _ _ u σ
  show Quotient.mk OMA.S_mo_34801.realPeriod (Complex.log _) = Quotient.mk _ _
  refine Quotient.sound ?_
  show (Complex.log _).re = ((Real.log _ : ℝ) : ℂ).re
  rw [Complex.log_re, Complex.ofReal_re]
  rfl
