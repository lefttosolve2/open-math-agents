import OMAStatements.S_mo_257399

open OMA.S_mo_257399

namespace OMA.P_mo_257399
end OMA.P_mo_257399

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  intro h
  unfold OMA.S_mo_257399.e at h
  have h1 := Complex.abs_arg_le_pi (-Complex.I / Complex.exp (Real.pi / 4 * Complex.I))
  have hpi := Real.two_le_pi
  rw [div_eq_iff (mul_pos two_pos Real.pi_pos).ne'] at h
  have hp := Real.pi_pos
  have h3 : Real.pi * Real.pi ≥ 2 * Real.pi := by nlinarith
  linarith
