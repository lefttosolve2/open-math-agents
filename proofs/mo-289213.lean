import OMAStatements.S_mo_289213
import Mathlib

/-!
Everything reduces to polynomial identities in the coordinates of the quadratic
extension.  The discriminant of the image point is 4 d im^2, which gives orbit
separation, the square-class description of the image and the disjointness of the
planes of two different square classes; over the rationals the last point uses that
2 is not a rational square.
-/

open OMA.S_mo_289213 in
theorem OMA.solution : type_of% @OMA.S_mo_289213.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ h2 d hd
    have hd0 : d ≠ 0 := fun h => hd 0 (by rw [h]; ring)
    have h4 : (4 : K) ≠ 0 := by
      have e : (4 : K) = 2 * 2 := by norm_num
      rw [e]
      exact mul_ne_zero h2 h2
    have ht : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z
      change ((z.re ^ 2 - d * (-z.im) ^ 2, 2 * z.re, (1 : K)) : K × K × K) =
        (z.re ^ 2 - d * z.im ^ 2, 2 * z.re, 1)
      rw [neg_sq]
    · intro z1 z2
      obtain ⟨a1, b1⟩ := z1
      obtain ⟨a2, b2⟩ := z2
      change ((a1 ^ 2 - d * b1 ^ 2, 2 * a1, (1 : K)) : K × K × K) =
          (a2 ^ 2 - d * b2 ^ 2, 2 * a2, 1) ↔
        (⟨a2, b2⟩ : QuadExt K d) = ⟨a1, b1⟩ ∨ (⟨a2, b2⟩ : QuadExt K d) = ⟨a1, -b1⟩
      constructor
      · intro h
        have hn : a1 ^ 2 - d * b1 ^ 2 = a2 ^ 2 - d * b2 ^ 2 := congrArg Prod.fst h
        have htr : 2 * a1 = 2 * a2 := congrArg (fun p : K × K × K => p.2.1) h
        have ha : a1 = a2 := mul_left_cancel₀ h2 htr
        have hb : (b2 - b1) * (b2 + b1) = 0 := by
          have h' : d * ((b2 - b1) * (b2 + b1)) = 0 := by
            rw [ha] at hn
            linear_combination hn
          exact (mul_eq_zero.mp h').resolve_left hd0
        rcases mul_eq_zero.mp hb with h' | h'
        · left
          rw [ha, sub_eq_zero.mp h']
        · right
          rw [ha, eq_neg_of_add_eq_zero_left h']
      · rintro (h | h)
        · rw [QuadExt.mk.injEq] at h
          rw [h.1, h.2]
        · rw [QuadExt.mk.injEq] at h
          rw [h.1, h.2, neg_sq]
    · intro z
      have e : (2 * z.re) ^ 2 - 4 * (z.re ^ 2 - d * z.im ^ 2) * 1 = 4 * d * z.im ^ 2 := by
        ring
      change (2 * z.re) ^ 2 - 4 * (z.re ^ 2 - d * z.im ^ 2) * 1 = 4 * d * z.im ^ 2 ∧
        ((2 * z.re) ^ 2 - 4 * (z.re ^ 2 - d * z.im ^ 2) * 1 = 0 ↔ z.im = 0)
      refine ⟨e, ?_⟩
      rw [e]
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' (mul_ne_zero h4 hd0)
        · exact (pow_eq_zero_iff two_ne_zero).mp h'
      · intro h
        rw [h]
        ring
    · intro P hP
      obtain ⟨X, Y, Z⟩ := P
      change Z ≠ 0 at hP
      constructor
      · rintro ⟨z, hz, c, _, h⟩
        have e1 : z.re ^ 2 - d * z.im ^ 2 = c * X := congrArg Prod.fst h
        have e2 : 2 * z.re = c * Y := congrArg (fun p : K × K × K => p.2.1) h
        have e3 : 1 = c * Z := congrArg (fun p : K × K × K => p.2.2) h
        refine ⟨2 * z.im * Z, mul_ne_zero (mul_ne_zero h2 hz) hP, ?_⟩
        change Y ^ 2 - 4 * X * Z = d * (2 * z.im * Z) ^ 2
        linear_combination ((Y ^ 2 - 4 * X * Z) * (1 + c * Z) + 4 * c * X * Z ^ 2) * e3 -
          Z ^ 2 * (2 * z.re + c * Y) * e2 + 4 * Z ^ 2 * e1
      · rintro ⟨y, hy, h⟩
        change Y ^ 2 - 4 * X * Z = d * y ^ 2 at h
        have hi : Z * Z⁻¹ = 1 := mul_inv_cancel₀ hP
        refine ⟨⟨Y / (2 * Z), y / (2 * Z)⟩, ?_, Z⁻¹, inv_ne_zero hP, ?_⟩
        · change y / (2 * Z) ≠ 0
          exact div_ne_zero hy (mul_ne_zero h2 hP)
        · have c1 : (Y / (2 * Z)) ^ 2 - d * (y / (2 * Z)) ^ 2 = Z⁻¹ * X := by
            linear_combination (2⁻¹ : K) ^ 2 * Z⁻¹ ^ 2 * h +
              Z⁻¹ * X * (4 * (2⁻¹ : K) ^ 2 * hi + (2 * (2⁻¹ : K) + 1) * ht)
          have c2 : 2 * (Y / (2 * Z)) = Z⁻¹ * Y := by
            linear_combination Z⁻¹ * Y * ht
          change (((Y / (2 * Z)) ^ 2 - d * (y / (2 * Z)) ^ 2, 2 * (Y / (2 * Z)), (1 : K)) :
            K × K × K) = (Z⁻¹ * X, Z⁻¹ * Y, Z⁻¹ * Z)
          rw [c1, c2, inv_mul_cancel₀ hP]
  · intro K _ h2 d
    have ht : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
    refine ⟨?_, ?_, ?_⟩
    · intro p q z
      obtain ⟨a, b⟩ := z
      constructor
      · change ((a - p) * (a - q) + d * (b - 0) * (-b - 0)) +
            ((a - p) * (a - q) + d * (-b - 0) * (b - 0)) =
          2 * (a ^ 2 - d * b ^ 2) - (p + q) * (2 * a) + 2 * p * q * 1
        ring
      · change ((a - p) * (-b - 0) + (b - 0) * (a - q)) +
            ((a - p) * (b - 0) + (-b - 0) * (a - q)) = 0
        ring
    · intro p q hpq
      refine ⟨?_, ?_, ?_⟩
      · change 2 * (p ^ 2 - d * 0 ^ 2) - (p + q) * (2 * p) + 2 * p * q * 1 = 0
        ring
      · change 2 * (q ^ 2 - d * 0 ^ 2) - (p + q) * (2 * q) + 2 * p * q * 1 = 0
        ring
      · intro α β γ h1 h3
        change α * (p ^ 2 - d * 0 ^ 2) + β * (2 * p) + γ = 0 at h1
        change α * (q ^ 2 - d * 0 ^ 2) + β * (2 * q) + γ = 0 at h3
        have key : α * (p + q) + 2 * β = 0 := by
          have h' : (p - q) * (α * (p + q) + 2 * β) = 0 := by
            linear_combination h1 - h3
          exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hpq)
        refine ⟨α * 2⁻¹, ?_, ?_, ?_⟩
        · linear_combination (-α) * ht
        · linear_combination (2⁻¹ : K) * key - β * ht
        · linear_combination h1 - p * key - α * p * q * ht
    · intro α β γ
      constructor
      · have e : α * (1 ^ 2 - d * 0 ^ 2) +
            β * ((1 * 0 + d * 0 * (-0)) + (1 * 0 + d * (-0) * 0)) +
            γ * (0 ^ 2 - d * 0 ^ 2) = α := by ring
        change α * (1 ^ 2 - d * 0 ^ 2) +
            β * ((1 * 0 + d * 0 * (-0)) + (1 * 0 + d * (-0) * 0)) +
            γ * (0 ^ 2 - d * 0 ^ 2) = 0 ↔ α = 0
        rw [e]
      · intro hα z
        change α * (z.re ^ 2 - d * z.im ^ 2) + β * (2 * z.re) + γ * 1 = β * (2 * z.re) + γ
        rw [hα]
        ring
  · intro K _ d a b c e
    constructor
    · intro u v
      obtain ⟨u1, u2⟩ := u
      obtain ⟨v1, v2⟩ := v
      simp only [phiHom, mobiusAct, pgl3Act, qNorm, qAdd, qMul, qConj, qSmul, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
    · intro P
      obtain ⟨X, Y, Z⟩ := P
      change (2 * a * c * X + (a * e + b * c) * Y + 2 * b * e * Z) ^ 2 -
          4 * (a ^ 2 * X + a * b * Y + b ^ 2 * Z) * (c ^ 2 * X + c * e * Y + e ^ 2 * Z) =
        (a * e - b * c) ^ 2 * (Y ^ 2 - 4 * X * Z)
      ring
  · intro K _ h2 d1 d2 _ _ hsep P
    obtain ⟨X, Y, Z⟩ := P
    rintro ⟨⟨z1, _, c1, hc1, h1⟩, ⟨z2, hz2, c2, _, h3⟩⟩
    have h4 : (4 : K) ≠ 0 := by
      have e : (4 : K) = 2 * 2 := by norm_num
      rw [e]
      exact mul_ne_zero h2 h2
    have e11 : z1.re ^ 2 - d1 * z1.im ^ 2 = c1 * X := congrArg Prod.fst h1
    have e12 : 2 * z1.re = c1 * Y := congrArg (fun p : K × K × K => p.2.1) h1
    have e13 : 1 = c1 * Z := congrArg (fun p : K × K × K => p.2.2) h1
    have e21 : z2.re ^ 2 - d2 * z2.im ^ 2 = c2 * X := congrArg Prod.fst h3
    have e22 : 2 * z2.re = c2 * Y := congrArg (fun p : K × K × K => p.2.1) h3
    have e23 : 1 = c2 * Z := congrArg (fun p : K × K × K => p.2.2) h3
    have k1 : c1 ^ 2 * (Y ^ 2 - 4 * X * Z) = 4 * d1 * z1.im ^ 2 := by
      linear_combination (-(2 * z1.re + c1 * Y)) * e12 + 4 * e11 + 4 * c1 * X * e13
    have k2 : c2 ^ 2 * (Y ^ 2 - 4 * X * Z) = 4 * d2 * z2.im ^ 2 := by
      linear_combination (-(2 * z2.re + c2 * Y)) * e22 + 4 * e21 + 4 * c2 * X * e23
    have key4 : 4 * ((c2 * z1.im) ^ 2 * d1 - (c1 * z2.im) ^ 2 * d2) = 0 := by
      linear_combination (-c2 ^ 2) * k1 + c1 ^ 2 * k2
    have key : (c2 * z1.im) ^ 2 * d1 - (c1 * z2.im) ^ 2 * d2 = 0 :=
      (mul_eq_zero.mp key4).resolve_left h4
    refine hsep (c2 * z1.im / (c1 * z2.im)) ?_
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 (mul_ne_zero hc1 hz2))]
    linear_combination key
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s h
      nlinarith [sq_nonneg s]
    · intro s h
      nlinarith [sq_nonneg s]
    · change ((0 : ℚ) ^ 2 - 4 * 1 * 2) = -8
      norm_num
    · refine ⟨⟨0, 1 / 2⟩, ?_, 1 / 2, by norm_num, ?_⟩
      · change (1 / 2 : ℚ) ≠ 0
        norm_num
      · change (((0 : ℚ) ^ 2 - (-2) * (1 / 2) ^ 2, 2 * (0 : ℚ), (1 : ℚ)) : ℚ × ℚ × ℚ) =
          (1 / 2 * 1, 1 / 2 * 0, 1 / 2 * 2)
        norm_num
    · rintro ⟨z, _, c, _, h⟩
      have e1 : z.re ^ 2 - (-1) * z.im ^ 2 = c * 1 := congrArg Prod.fst h
      have e2 : 2 * z.re = c * 0 := congrArg (fun p : ℚ × ℚ × ℚ => p.2.1) h
      have e3 : 1 = c * 2 := congrArg (fun p : ℚ × ℚ × ℚ => p.2.2) h
      have hre : z.re = 0 := by linarith
      have him : (2 * z.im) ^ 2 = 2 := by
        rw [hre] at e1
        linarith
      have hr : ((2 * z.im : ℚ) : ℝ) ^ 2 = 2 := by exact_mod_cast him
      have hs : Real.sqrt 2 = |((2 * z.im : ℚ) : ℝ)| := by
        have h' := Real.sqrt_sq_eq_abs ((2 * z.im : ℚ) : ℝ)
        rw [hr] at h'
        exact h'
      refine irrational_sqrt_two.ne_rat |2 * z.im| ?_
      rw [hs, Rat.cast_abs]
