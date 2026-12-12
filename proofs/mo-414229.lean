import OMAStatements.S_mo_414229
import Mathlib

namespace OMA.Sol414229
open OMA.S_mo_414229 Polynomial

theorem dq_sub {R : Type*} [CommRing R] (P : Polynomial R) (x y : R) :
    P.eval x - P.eval y = (x - y) * diffQuot P x y := by
  rw [eval_eq_sum, eval_eq_sum, diffQuot, Polynomial.sum_def, Polynomial.sum_def,
    Polynomial.sum_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul]; ring

theorem dq_diag {R : Type*} [CommRing R] (P : Polynomial R) (y : R) :
    diffQuot P y y = (Polynomial.derivative P).eval y := by
  rw [derivative_eval, diffQuot, Polynomial.sum_def, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∑ j ∈ Finset.range k, y ^ j * y ^ (k - 1 - j) = ∑ j ∈ Finset.range k, y ^ (k - 1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← pow_add]; congr 1; have := Finset.mem_range.mp hj; omega
  rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem part1b {K : Type*} [Field K] (P Q : Polynomial K) (hQ : Q ≠ 0) :
    P ^ 2 ≠ Polynomial.X * Q ^ 2 := by
  intro h
  have h1 := congrArg Polynomial.natDegree h
  by_cases hP : P = 0
  · subst hP
    have h0 : (X : Polynomial K) * Q ^ 2 = 0 := by rw [← h]; simp
    rcases mul_eq_zero.mp h0 with h3 | h3
    · exact X_ne_zero h3
    · exact hQ ((pow_eq_zero_iff two_ne_zero).mp h3)
  rw [natDegree_pow, natDegree_mul X_ne_zero (pow_ne_zero 2 hQ), natDegree_pow, natDegree_X] at h1
  omega

end OMA.Sol414229

/-- Divided differences via `x^k - y^k = (x - y)·Σ xʲ y^{k-1-j}`, whose diagonal is the
derivative; parity of degrees rules out `P² = X Q²`; dual numbers model first-order evaluation;
Newton steps are controlled by the Taylor expansion `P(a+h) = P(a) + P'(a)h + h²r` and
`1 - P'(a₁)u₁ = (1 - P'(a₁)u)²`. -/
theorem OMA.solution : type_of% @OMA.S_mo_414229.main := by
  open OMA.S_mo_414229 OMA.Sol414229 Polynomial in
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro K _ h2 V φ v y hy hφ
    refine ⟨⟨(y, v), by simp [hφ]⟩, ⟨(-y, v), by simp [hφ]⟩, rfl, rfl, ?_⟩
    intro h
    have : y = -y := congrArg (fun p => p.1.1) h
    have : 2 * y = 0 := by linear_combination this
    exact hy ((mul_eq_zero.mp this).resolve_left h2)
  · intro K _ P Q hQ; exact part1b P Q hQ
  · intro R _ P x y
    exact ⟨dq_sub P x y, dq_diag P y⟩
  · intro R _ _ P x y hd
    constructor
    · constructor
      · intro h
        have := dq_sub P x y
        rw [h, sub_self] at this
        rcases mul_eq_zero.mp this.symm with h1 | h1
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr h1
      · rintro (h | h)
        · rw [h]
        · have := dq_sub P x y
          rw [h, mul_zero] at this
          exact sub_eq_zero.mp this
    · rintro ⟨rfl, h⟩
      rw [dq_diag] at h
      exact hd h
  · intro R _ P Q a b
    simp only [evalDual, dualAdd, dualMul, eval_add, derivative_add, eval_mul, derivative_mul,
      Prod.mk.injEq]
    refine ⟨⟨trivial, by ring⟩, trivial, by ring⟩
  · intro K _ P a w hd
    refine ⟨w / (derivative P).eval a, ?_, ?_⟩
    · simp only [evalDual, Prod.mk.injEq, true_and]
      field_simp
    · intro b hb
      simp only [evalDual, Prod.mk.injEq, true_and] at hb
      rw [← hb]; field_simp
  · intro R _ P a h
    obtain ⟨k, hk⟩ := Polynomial.binomExpansion P a h
    exact ⟨k, by rw [hk]; ring⟩
  · intro R _ P a u m h1 h2
    simp only
    obtain ⟨k, hk⟩ := Polynomial.binomExpansion P a (-(u * P.eval a))
    have ha1 : newtonStep P a u = a + -(u * P.eval a) := by simp [newtonStep, sub_eq_add_neg]
    refine ⟨?_, ?_, ?_⟩
    · rw [ha1]
      have : a + -(u * P.eval a) - a = -u * P.eval a := by ring
      rw [this]; exact Dvd.dvd.mul_left h1 _
    · rw [ha1, hk]
      obtain ⟨c, hc⟩ := h1
      obtain ⟨d, hd⟩ := h2
      rw [hc]
      have e : m * c + (derivative P).eval a * -(u * (m * c)) + k * (-(u * (m * c))) ^ 2 =
          m * c * (1 - (derivative P).eval a * u) + m ^ 2 * (k * u ^ 2 * c ^ 2) := by ring
      rw [e, hd]
      exact ⟨c * d + k * u ^ 2 * c ^ 2, by ring⟩
    · set a1 := newtonStep P a u
      have hdiff := dq_sub (derivative P) a1 a
      have hm1 : m ∣ a1 - a := by
        rw [ha1]
        have : a + -(u * P.eval a) - a = -u * P.eval a := by ring
        rw [this]; exact Dvd.dvd.mul_left h1 _
      have he : m ∣ 1 - (derivative P).eval a1 * u := by
        have : 1 - (derivative P).eval a1 * u =
            (1 - (derivative P).eval a * u) - (a1 - a) * diffQuot (derivative P) a1 a * u := by
          linear_combination (-u) * hdiff
        rw [this]
        exact dvd_sub h2 (Dvd.dvd.mul_right (Dvd.dvd.mul_right hm1 _) _)
      have : 1 - (derivative P).eval a1 * newtonInvStep P a1 u =
          (1 - (derivative P).eval a1 * u) ^ 2 := by
        simp only [newtonInvStep]; ring
      rw [this]
      exact pow_dvd_pow_of_dvd he 2
