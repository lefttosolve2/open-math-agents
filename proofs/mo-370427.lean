import OMAStatements.S_mo_370427
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_370427.main := by
  intro f
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    have h := Polynomial.sub_dvd_eval_sub x 0 f
    rw [hx, sub_zero, zero_sub, ← Polynomial.coeff_zero_eq_eval_zero] at h
    exact (dvd_neg).1 h
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩
