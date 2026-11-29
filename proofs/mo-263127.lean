import OMAStatements.S_mo_263127
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263127.main := by
  intro t z ht hz
  have hfact : (z - t) * (z + t) = 0 := by
    calc
      (z - t) * (z + t) = z ^ 2 - t ^ 2 := by ring
      _ = 0 := hz
  rcases mul_eq_zero.mp hfact with h | h
  · have hzt : z = t := sub_eq_zero.mp h
    simpa [hzt] using ht
  · have hzt : z = -t := by
      exact eq_neg_of_add_eq_zero_left h
    simp [hzt, ht]
