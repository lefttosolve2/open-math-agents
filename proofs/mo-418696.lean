-- Upstream: statements/mo-418696.lean (declaration OMA.S_mo_418696.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_418696
import Mathlib

open OMA.S_mo_418696

theorem OMA.solution : type_of% @OMA.S_mo_418696.main := by
  intro R _ _ _ s t hs ht hst
  have hts : star t * s = 0 := by simpa using congrArg star hst
  have e1 : ∀ x : R, star s * (s * x) = x := fun x => by rw [← mul_assoc, hs, one_mul]
  have e2 : ∀ x : R, star t * (t * x) = x := fun x => by rw [← mul_assoc, ht, one_mul]
  have e3 : ∀ x : R, star s * (t * x) = 0 := fun x => by rw [← mul_assoc, hst, zero_mul]
  have e4 : ∀ x : R, star t * (s * x) = 0 := fun x => by rw [← mul_assoc, hts, zero_mul]
  refine ⟨⟨s * t * star s * star t + t * s * star t * star s +
      (1 - s * t * star t * star s - t * s * star s * star t), ?_, ?_, ?_⟩, ?_⟩
  · simp only [star_add, star_sub, star_one, star_mul, star_star, mul_assoc]
    abel
  · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, e1, e2, e3, e4,
      mul_zero, zero_mul]
    abel
  · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, e1, e2, e3, e4,
      hs, ht, hst, hts, mul_zero, zero_mul]
    abel
  · rintro ⟨q, hq, h⟩
    have h1 : s * t = q * (t * s) := sub_eq_zero.mp h
    have h2 : t = 0 := by
      have : star s * (s * t) = star s * (q * (t * s)) := by rw [h1]
      rw [e1, ← mul_assoc, ← hq, mul_assoc, e3, mul_zero] at this
      exact this
    rw [h2, star_zero, zero_mul] at ht
    exact zero_ne_one ht
