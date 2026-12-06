import OMAStatements.S_mo_219262
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  have e : ∀ k, ζ ^ (d * k) = (ζ ^ d) ^ k := fun k => pow_mul ζ d k
  simp only [e]
  rw [geom_sum_eq hd, pow_right_comm, hN, one_pow, sub_self, zero_div]
