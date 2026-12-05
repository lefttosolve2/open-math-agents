import OMAStatements.S_mo_430668
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  refine ⟨fun a b c d ha h1 h2 => ⟨?_, ?_⟩, fun a t => ⟨by ring, by ring, by ring⟩⟩
  · rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 ha)]
    linear_combination a * h1
  · rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 3 ha)]
    linear_combination a ^ 2 * h2 + a * b * h1
