import OMAStatements.S_mo_403540
import Mathlib

/-- A partial isometry with initial projection `p` satisfies `v * p = v`. -/
lemma OMA.aux_right_403540 {A : Type*} [CStarAlgebra A] (v p : A) (hpp : p * p = p)
    (hps : star p = p) (hv : star v * v = p) : v * p = v := by
  have h : star (v - v * p) * (v - v * p) = 0 := by
    calc star (v - v * p) * (v - v * p)
        = star v * v - (star v * v) * p - p * (star v * v) + p * (star v * v) * p := by
          simp only [star_sub, star_mul, hps]
          noncomm_ring
      _ = 0 := by
          rw [hv]
          simp only [hpp]
          abel
  have h0 : v - v * p = 0 := (CStarRing.star_mul_self_eq_zero_iff _).1 h
  exact (sub_eq_zero.1 h0).symm

/-- A partial isometry with final projection `q` satisfies `q * v = v`. -/
lemma OMA.aux_left_403540 {A : Type*} [CStarAlgebra A] (v q : A) (hqq : q * q = q)
    (hqs : star q = q) (hv : v * star v = q) : q * v = v := by
  have h1 : star v * q = star v :=
    OMA.aux_right_403540 (star v) q hqq hqs (by rw [star_star, hv])
  have h2 := congrArg star h1
  rw [star_mul, star_star, hqs] at h2
  exact h2

/-- Forward computation: `u * p` is a partial isometry from `p` to `u * p * star u`. -/
lemma OMA.fwd_403540 {A : Type*} [CStarAlgebra A] (u p : A) (hu1 : star u * u = 1)
    (hpp : p * p = p) (hps : star p = p) :
    star (u * p) * (u * p) = p ∧ (u * p) * star (u * p) = u * p * star u := by
  constructor
  · calc star (u * p) * (u * p) = p * (star u * u) * p := by
          simp only [star_mul, hps, mul_assoc]
      _ = p := by rw [hu1, mul_one, hpp]
  · calc (u * p) * star (u * p) = u * (p * p) * star u := by
          simp only [star_mul, hps, mul_assoc]
      _ = u * p * star u := by rw [hpp]

theorem OMA.solution : type_of% @OMA.S_mo_403540.main := by
  intro A inst p q hp hq
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have hps : star p = p := hp.isSelfAdjoint.star_eq
  have hqq : q * q = q := hq.isIdempotentElem.eq
  have hqs : star q = q := hq.isSelfAdjoint.star_eq
  have hpp' : (1 - p) * (1 - p) = 1 - p := hp.one_sub.isIdempotentElem.eq
  have hps' : star (1 - p) = 1 - p := hp.one_sub.isSelfAdjoint.star_eq
  have hqq' : (1 - q) * (1 - q) = 1 - q := hq.one_sub.isIdempotentElem.eq
  have hqs' : star (1 - q) = 1 - q := hq.one_sub.isSelfAdjoint.star_eq
  constructor
  · rintro ⟨u, hu, huq⟩
    obtain ⟨hu1, hu2⟩ := Unitary.mem_iff.1 hu
    obtain ⟨a1, a2⟩ := OMA.fwd_403540 u p hu1 hpp hps
    obtain ⟨b1, b2⟩ := OMA.fwd_403540 u (1 - p) hu1 hpp' hps'
    refine ⟨⟨u * p, a1, by rw [a2, huq]⟩, ⟨u * (1 - p), b1, ?_⟩⟩
    rw [b2, mul_sub, mul_one, sub_mul, hu2, huq]
  · rintro ⟨⟨v, hv1, hv2⟩, ⟨w, hw1, hw2⟩⟩
    have hvp : v * p = v := OMA.aux_right_403540 v p hpp hps hv1
    have hqv : q * v = v := OMA.aux_left_403540 v q hqq hqs hv2
    have hwp' : w * (1 - p) = w := OMA.aux_right_403540 w (1 - p) hpp' hps' hw1
    have hqw' : (1 - q) * w = w := OMA.aux_left_403540 w (1 - q) hqq' hqs' hw2
    have hwp : w * p = 0 := by
      rw [mul_sub, mul_one] at hwp'
      exact sub_eq_self.1 hwp'
    have hqw : q * w = 0 := by
      rw [sub_mul, one_mul] at hqw'
      exact sub_eq_self.1 hqw'
    have h1 : star v * w = 0 := by
      rw [← hqv, star_mul, hqs, mul_assoc, hqw, mul_zero]
    have h2 : star w * v = 0 := by
      have h := congrArg star h1
      rw [star_mul, star_star, star_zero] at h
      exact h
    have hpw : p * star w = 0 := by
      have h := congrArg star hwp
      rw [star_mul, hps, star_zero] at h
      exact h
    have h3 : v * star w = 0 := by
      rw [← hvp, mul_assoc, hpw, mul_zero]
    have h4 : w * star v = 0 := by
      have h := congrArg star h3
      rw [star_mul, star_star, star_zero] at h
      exact h
    refine ⟨v + w, Unitary.mem_iff.2 ⟨?_, ?_⟩, ?_⟩
    · calc star (v + w) * (v + w)
          = star v * v + star v * w + star w * v + star w * w := by
            rw [star_add]
            noncomm_ring
        _ = 1 := by
            rw [hv1, h1, h2, hw1]
            abel
    · calc (v + w) * star (v + w)
          = v * star v + v * star w + w * star v + w * star w := by
            rw [star_add]
            noncomm_ring
        _ = 1 := by
            rw [hv2, h3, h4, hw2]
            abel
    · rw [add_mul, hvp, hwp, add_zero, star_add, mul_add, hv2, h3, add_zero]
