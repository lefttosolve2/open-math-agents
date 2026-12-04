import OMAStatements.S_mse_3267739
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3267739.main := by
  intro k _ _ x hx
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y / x, ?_⟩
    rw [div_mul_div_comm, ← hy, eq_div_iff (mul_ne_zero hx hx)]
    ring
  · rintro ⟨z, hz⟩
    exact ⟨z ^ 3, by rw [hz]; ring⟩
