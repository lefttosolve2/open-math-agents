import OMAStatements.S_mo_392907
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_392907.main := by
  intro f K hf x h hh
  rw [div_le_iff₀ (abs_pos.mpr hh)]
  have h1 := hf (x - h) x
  have h2 := hf (x + h) x
  have e1 : |x - h - x| = |h| := by rw [sub_sub_cancel_left, abs_neg]
  have e2 : |x + h - x| = |h| := by rw [add_sub_cancel_left]
  rw [e1] at h1
  rw [e2] at h2
  calc |f (x - h) + f (x + h) - 2 * f x| = |(f (x - h) - f x) + (f (x + h) - f x)| := by
        congr 1
        ring
    _ ≤ |f (x - h) - f x| + |f (x + h) - f x| := abs_add_le _ _
    _ ≤ 2 * K * |h| := by linarith
