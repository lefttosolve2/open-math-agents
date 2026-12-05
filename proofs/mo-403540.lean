import OMAStatements.S_mo_403540
import Mathlib

/-!
Forward: take v = u p and w = u (1 - p).
Backward: the C*-identity gives v p = v, q v = v, w p = 0 and q w = 0, so the cross terms
vanish and u = v + w is a unitary with u p u* = v v* = q.
-/

theorem OMA.solution : type_of% @OMA.S_mo_403540.main := by
  intro A _ p q hp hq
  obtain ⟨hp2, hps⟩ := isStarProjection_iff'.mp hp
  obtain ⟨hq2, hqs⟩ := isStarProjection_iff'.mp hq
  obtain ⟨hp'2, hp's⟩ := isStarProjection_iff'.mp hp.one_sub
  constructor
  · rintro ⟨u, hu, huq⟩
    have h1 : star u * u = 1 := Unitary.star_mul_self_of_mem hu
    have h2 : u * star u = 1 := Unitary.mul_star_self_of_mem hu
    have conj : ∀ r : A, star r = r → r * r = r → star (u * r) * (u * r) = r :=
      fun r hr hr2 => by rw [star_mul, hr, mul_assoc, ← mul_assoc (star u), h1, one_mul, hr2]
    refine ⟨⟨u * p, conj p hps hp2, ?_⟩, ⟨u * (1 - p), conj (1 - p) hp's hp'2, ?_⟩⟩
    · rw [star_mul, hps, ← huq, ← mul_assoc, mul_assoc u p p, hp2]
    · rw [star_mul, hp's, ← mul_assoc, mul_assoc u (1 - p) (1 - p), hp'2, mul_sub, sub_mul,
        mul_one, h2, huq]
  · rintro ⟨⟨v, hv1, hv2⟩, ⟨w, hw1, hw2⟩⟩
    have hva : v * p = v := by
      have h0 : star (v - v * p) * (v - v * p) = 0 := by
        have e : star (v - v * p) * (v - v * p) = (1 - p) * (star v * v) * (1 - p) := by
          rw [star_sub, star_mul, hps]; noncomm_ring
        rw [e, hv1, sub_mul, one_mul, hp2, sub_self, zero_mul]
      rw [CStarRing.star_mul_self_eq_zero_iff, sub_eq_zero] at h0
      exact h0.symm
    have hqv : q * v = v := by
      have h0 : (v - q * v) * star (v - q * v) = 0 := by
        have e : (v - q * v) * star (v - q * v) = (1 - q) * (v * star v) * (1 - q) := by
          rw [star_sub, star_mul, hqs]; noncomm_ring
        rw [e, hv2, sub_mul, one_mul, hq2, sub_self, zero_mul]
      rw [CStarRing.mul_star_self_eq_zero_iff, sub_eq_zero] at h0
      exact h0.symm
    have hwp : w * p = 0 := by
      have e : star (w * p) * (w * p) = p * (star w * w) * p := by
        rw [star_mul, hps]; noncomm_ring
      rw [← CStarRing.star_mul_self_eq_zero_iff, e, hw1, mul_sub, mul_one, hp2, sub_self,
        zero_mul]
    have hqw : q * w = 0 := by
      have e : (q * w) * star (q * w) = q * (w * star w) * q := by
        rw [star_mul, hqs]; noncomm_ring
      rw [← CStarRing.mul_star_self_eq_zero_iff, e, hw2, mul_sub, mul_one, hq2, sub_self,
        zero_mul]
    have hvw : star v * w = 0 := by
      rw [← hqv, star_mul, hqs, mul_assoc, hqw, mul_zero]
    have hwv : star w * v = 0 := by
      have h := congrArg star hvw
      rwa [star_mul, star_star, star_zero] at h
    have hvw' : v * star w = 0 := by
      rw [← hva, mul_assoc, ← hps, ← star_mul, hwp, star_zero, mul_zero]
    have hwv' : w * star v = 0 := by
      have h := congrArg star hvw'
      rwa [star_mul, star_star, star_zero] at h
    refine ⟨v + w, ?_, ?_⟩
    · rw [Unitary.mem_iff]
      constructor
      · rw [star_add, add_mul, mul_add, mul_add, hv1, hvw, hwv, hw1]
        abel
      · rw [star_add, mul_add, add_mul, add_mul, hv2, hvw', hwv', hw2]
        abel
    · rw [add_mul, hva, hwp, add_zero, star_add, mul_add, hv2, hvw', add_zero]
