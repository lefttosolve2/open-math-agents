import OMAStatements.S_mo_430668
import Mathlib

/- From `a * c = b ^ 2` and `a * d = b * c` with `a ≠ 0`: `c = b ^ 2 / a` and `d = b ^ 3 / a ^ 2`. -/
theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  refine ⟨fun a b c d ha h1 h2 => ?_, fun a t => ⟨by ring, by ring, by ring⟩⟩
  have hc : c = b ^ 2 / a := by
    rw [eq_div_iff ha]
    linear_combination h1
  have hd : d = b ^ 3 / a ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 ha)]
    linear_combination a * h2 + b * h1
  constructor
  · rw [hc]
    field_simp
  · rw [hd]
    field_simp
