import OMAStatements.S_mo_424653
import Mathlib

/-!
Since ζ^n = 1 and η^m = 1, (ζ s)^n = s^n and (η t)^m = t^m by mul_pow. Both roots are nonzero
(otherwise 0^n = 1 with n > 0), so the inverse scalings cancel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424653.main := by
  intro K _ n m hn hm ζ η s t hζ hη
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hζ
    exact zero_ne_one hζ
  have hη0 : η ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hη
    exact zero_ne_one hη
  refine ⟨?_, inv_mul_cancel_left₀ hζ0 s, inv_mul_cancel_left₀ hη0 t⟩
  rw [mul_pow, mul_pow, hζ, hη, one_mul, one_mul]
