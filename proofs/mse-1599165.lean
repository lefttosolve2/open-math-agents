import OMAStatements.S_mse_1599165
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1599165.main := by
  intro p a h
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h
  refine ⟨q, hq, fun hp => ?_⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hp hq
  rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hq0, Polynomial.natDegree_X_sub_C]
  omega
