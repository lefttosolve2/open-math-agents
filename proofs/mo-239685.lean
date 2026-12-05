import OMAStatements.S_mo_239685
import Mathlib

open OMA.S_mo_239685


theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β hc hn hb x y z
  have e : ∀ u v w, h * (h * β (β u v) w) = (u*v - v*u)*w - w*(u*v - v*u) := by
    intro u v w
    rw [hb, mul_sub, ← mul_assoc, ← mul_assoc, hc w, mul_assoc w, hb u v]
  apply hn
  apply hn
  simp only [mul_add, e]
  noncomm_ring
