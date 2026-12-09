import OMAStatements.S_mo_403540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403540.main := by
  intro A _ p q hp hq
  have hp2 : p * p = p := hp.isIdempotentElem.eq
  have hq2 : q * q = q := hq.isIdempotentElem.eq
  have hps : star p = p := hp.isSelfAdjoint.star_eq
  have hqs : star q = q := hq.isSelfAdjoint.star_eq
  have assoc (a b c d : A) : a * b * (c * d) = a * (b * c) * d := by
    simp only [mul_assoc]
  have hs : star (1 - p) = 1 - p := by rw [star_sub, star_one, hps]
  have hi : (1 - p) * (1 - p) = 1 - p := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hp2, sub_self, sub_zero]
  constructor
  · rintro ⟨u, hu, huq⟩
    have h1 := Unitary.star_mul_self_of_mem hu
    have h2 := Unitary.mul_star_self_of_mem hu
    refine ⟨⟨u * p, ?_, ?_⟩, ⟨u * (1 - p), ?_, ?_⟩⟩
    · rw [star_mul, hps, assoc, h1, mul_one, hp2]
    · rw [star_mul, hps, assoc, hp2, huq]
    · rw [star_mul, hs, assoc, h1, mul_one, hi]
    · rw [star_mul, hs, assoc, hi, mul_sub, mul_one, sub_mul, h2, huq]
  · rintro ⟨⟨v, hvv, hvv'⟩, ⟨w, hww, hww'⟩⟩
    have right {x e : A} (he : star e = e) (h : e * (star x * x) = 0) : x * e = 0 := by
      rw [← CStarRing.star_mul_self_eq_zero_iff, star_mul, he, assoc, h, zero_mul]
    have left {x e : A} (he : star e = e) (h : e * (x * star x) = 0) : e * x = 0 := by
      rw [← CStarRing.mul_star_self_eq_zero_iff, star_mul, he, assoc, h, zero_mul]
    have hv1 : v * (1 - p) = 0 := right hs (by rw [hvv, sub_mul, one_mul, hp2, sub_self])
    have hv2 : (1 - q) * v = 0 := left (by rw [star_sub, star_one, hqs])
      (by rw [hvv', sub_mul, one_mul, hq2, sub_self])
    have hw1 : w * p = 0 := right hps (by rw [hww, mul_sub, mul_one, hp2, sub_self])
    have hw2 : q * w = 0 := left hqs (by rw [hww', mul_sub, mul_one, hq2, sub_self])
    have hvp : v * p = v := (sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using hv1)).symm
    have hqv : q * v = v := (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using hv2)).symm
    have c1 : star v * w = 0 := by
      calc star v * w = star (q * v) * w := by rw [hqv]
        _ = 0 := by simp [star_mul, hqs, mul_assoc, hw2]
    have c2 : star w * v = 0 := by simpa [star_mul] using congrArg star c1
    have c3 : v * star w = 0 := by
      calc v * star w = (v * p) * star w := by rw [hvp]
        _ = v * star (w * p) := by rw [star_mul, hps, mul_assoc]
        _ = 0 := by rw [hw1, star_zero, mul_zero]
    have c4 : w * star v = 0 := by simpa [star_mul] using congrArg star c3
    refine ⟨v + w, Unitary.mem_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [star_add, mul_add, add_mul, hvv, c1, c2, hww]
      abel
    · simp only [star_add, mul_add, add_mul, hvv', c3, c4, hww']
      abel
    · simp only [add_mul, mul_add, star_add, hvp, hw1, zero_mul, hvv', c3, add_zero, zero_add]
