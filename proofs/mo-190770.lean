import OMAStatements.S_mo_190770
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  have key : ∀ g h : Equiv.Perm (Fin 3), (g * h * g⁻¹ * h⁻¹) ^ 3 = 1 := by
    set_option maxRecDepth 100000 in decide
  constructor
  · intro g h h2
    have := orderOf_dvd_of_pow_eq_one (key g h)
    rw [h2] at this
    norm_num at this
  · decide
