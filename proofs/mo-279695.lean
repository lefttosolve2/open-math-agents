import OMAStatements.S_mo_279695
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279695.main := by
  intro x y P Q h1 h2
  simp only []
  have h3 : x * ((x ^ 2 + y ^ 2) / (y * P - x * Q) * Q) - y * ((x ^ 2 + y ^ 2) / (y * P - x * Q) * P)
      = -(x ^ 2 + y ^ 2) := by
    field_simp
    ring
  rw [h3, neg_div, div_self h1]
