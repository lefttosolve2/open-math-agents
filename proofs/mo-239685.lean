import OMAStatements.S_mo_239685
import Mathlib

/-!
Multiplying a term β (β a b) c twice by the central element h gives the double commutator
[[a, b], c]. The cyclic sum of double commutators vanishes (Jacobi), so h * (h * S) = 0 for the
cyclic sum S, and cancelling h twice gives S = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β hc hn hb x y z
  have key : ∀ a b c, h * (h * β (β a b) c) = (a * b - b * a) * c - c * (a * b - b * a) := by
    intro a b c
    have e : h * (c * β a b) = c * (h * β a b) := by rw [← mul_assoc, hc c, mul_assoc]
    rw [hb, mul_sub, ← mul_assoc h (β a b) c, hb, e, hb]
  apply hn
  apply hn
  simp only [mul_add, key]
  noncomm_ring
