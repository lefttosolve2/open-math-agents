import OMAStatements.S_mo_430668
import Mathlib

open scoped TensorProduct ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  refine ⟨fun a b c d ha h1 h2 => ?_, fun a t => ⟨by ring, by ring, by ring⟩⟩
  have e1 : a*(b/a)^2 = b^2/a := by field_simp
  have e2 : a*(b/a)^3 = b^3/a^2 := by field_simp
  rw [e1, e2, eq_div_iff ha, eq_div_iff (pow_ne_zero 2 ha)]
  exact ⟨by linear_combination h1, by linear_combination a*h2 + b*h1⟩
