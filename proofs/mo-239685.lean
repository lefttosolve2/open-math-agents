import OMAStatements.S_mo_239685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β hc hnz hb x y z
  apply hnz
  apply hnz
  have e : ∀ u v : R, h * (h * β (β u v) z) = (u * v - v * u) * z - z * (u * v - v * u) := by
    intro u v
    rw [hb (β u v) z, mul_sub, ← mul_assoc, hb u v, ← mul_assoc, hc z, mul_assoc, hb u v]
  have e1 : h * (h * β (β x y) z) = (x * y - y * x) * z - z * (x * y - y * x) := e x y
  have e2 : h * (h * β (β y z) x) = (y * z - z * y) * x - x * (y * z - z * y) := by
    rw [hb (β y z) x, mul_sub, ← mul_assoc, hb y z, ← mul_assoc, hc x, mul_assoc, hb y z]
  have e3 : h * (h * β (β z x) y) = (z * x - x * z) * y - y * (z * x - x * z) := by
    rw [hb (β z x) y, mul_sub, ← mul_assoc, hb z x, ← mul_assoc, hc y, mul_assoc, hb z x]
  rw [mul_add, mul_add, mul_add, mul_add, e1, e2, e3]
  noncomm_ring
