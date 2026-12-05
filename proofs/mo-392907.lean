import OMAStatements.S_mo_392907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392907.main := by

  intro f K hf x h hh
  have hpos : 0 < |h| := abs_pos.mpr hh
  rw [div_le_iff₀ hpos]
  have h1 := hf (x - h) x
  have h2 := hf (x + h) x
  rw [show x - h - x = -h by ring, abs_neg] at h1
  rw [show x + h - x = h by ring] at h2
  have e : f (x - h) + f (x + h) - 2 * f x = (f (x - h) - f x) + (f (x + h) - f x) := by ring
  rw [e]
  have h3 : |(f (x - h) - f x) + (f (x + h) - f x)| ≤ |f (x - h) - f x| + |f (x + h) - f x| := by
    first
      | exact abs_add_le _ _
      | exact abs_add _ _
  linarith
