import OMAStatements.S_mo_424653
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_424653.main := by
  intro K _ n m hn hm ζ η s t hζ hη
  have h1 : ζ ≠ 0 := by
    rintro rfl
    simp [zero_pow hn.ne'] at hζ
  have h2 : η ≠ 0 := by
    rintro rfl
    simp [zero_pow hm.ne'] at hη
  refine ⟨?_, inv_mul_cancel_left₀ h1 s, inv_mul_cancel_left₀ h2 t⟩
  rw [mul_pow, mul_pow, hζ, hη]
  simp
