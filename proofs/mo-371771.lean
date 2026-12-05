import OMAStatements.S_mo_371771
import Mathlib

/-!
The hypothesis at the matrix entries `(0, 1)` and `(1, 1)` gives
`X e - Y c + a * e + c * f - c * c - e * d = u * N - w * M` and
`X f - Y d + b * e + d * f - d * c - f * d = v * N - z * M`. The definitions of `u`, `v`, `w`, `z`
give `E * u + F * v = L` and `E * w + F * z = M`. So the numerator on the left is
`L * N - M ^ 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371771.main := by
  intro k _ _ X Y E F G L M N _ hΔ Δ a b c d e f u v w z A B h
  have h01 := h 0 1
  have h11 := h 1 1
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] at h01 h11
  have hu : E * u + F * v = L := by
    show E * ((G * L - F * M) / (E * G - F ^ 2)) + F * ((E * M - F * L) / (E * G - F ^ 2)) = L
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hΔ]
    ring
  have hw : E * w + F * z = M := by
    show E * ((G * M - F * N) / (E * G - F ^ 2)) + F * ((E * N - F * M) / (E * G - F ^ 2)) = M
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hΔ]
    ring
  have key : E * (X e - Y c + a * e + c * f - c * c - e * d) +
      F * (X f - Y d + b * e + d * f - d * c - f * d) = L * N - M ^ 2 := by
    linear_combination E * h01 + F * h11 + N * hu - M * hw
  rw [key]
