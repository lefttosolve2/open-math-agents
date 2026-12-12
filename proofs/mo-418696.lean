import OMAStatements.S_mo_418696

open OMA.S_mo_418696

theorem OMA.solution : type_of% @OMA.S_mo_418696.main := by
  intro R _ _ _ s t hs ht hst
  have hts : star t * s = 0 := by
    have := congrArg star hst
    simpa [star_mul] using this
  have a1 : ∀ x : R, star s * (s * x) = x := fun x => by rw [← mul_assoc, hs, one_mul]
  have a2 : ∀ x : R, star t * (t * x) = x := fun x => by rw [← mul_assoc, ht, one_mul]
  have a3 : ∀ x : R, star s * (t * x) = 0 := fun x => by rw [← mul_assoc, hst, zero_mul]
  have a4 : ∀ x : R, star t * (s * x) = 0 := fun x => by rw [← mul_assoc, hts, zero_mul]
  refine ⟨⟨s*t*star (t*s) + t*s*star (s*t) + 1 - s*t*star (s*t) - t*s*star (t*s), ?_, ?_, ?_⟩, ?_⟩
  · simp only [star_mul, star_add, star_sub, star_one, star_star, mul_assoc]
    abel
  · simp only [star_mul, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul,
      a1, a2, a3, a4, mul_zero]
    abel
  · simp only [star_mul, mul_assoc, add_mul, sub_mul, mul_one, one_mul,
      a2, a3, mul_zero, hs]
    abel
  · rintro ⟨q, hq, h⟩
    have h' : s * t = q * (t * s) := sub_eq_zero.mp h
    have e : star s * (star t * (s * t)) = star s * (star t * (q * (t * s))) := by rw [h']
    rw [hq (t * s), a4, mul_zero, mul_assoc t s q, a2, a1] at e
    have hst0 : s * t = 0 := by rw [h', ← e, zero_mul]
    have e2 : star t * (star s * (s * t)) = 1 := by rw [a1, ht]
    rw [hst0, mul_zero, mul_zero] at e2
    exact zero_ne_one e2
