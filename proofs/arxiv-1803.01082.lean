import OMAStatements.S_arxiv_1803_01082
import Mathlib

/-!
The Gamma integral gives, for r > 0, the integral over (0, ∞) of x ^ k * exp (-(r x)) as
k! / r ^ (k + 1). Hence the first moment is p / r + (1 - p) / s and the second moment is
2 p / r ^ 2 + 2 (1 - p) / s ^ 2. With t = √2, the inverses of the four rates are linear in t
(for example 1 / a = (15 + 2 t) / 7), so every claim reduces to linear arithmetic in t, t ^ 2
and t ^ 3, using t ^ 2 = 2 and 1.41 < t < 1.42.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01082.main := by
  have gen : ∀ (k : ℕ) (r : ℝ), 0 < r →
      IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-(r * x))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-(r * x)) = (k.factorial : ℝ) / r ^ (k + 1) := by
    intro k r hr
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have key := Real.integral_rpow_mul_exp_neg_mul_Ioi hk hr
    have hint : IntegrableOn (fun x : ℝ => x ^ (((k : ℝ) + 1) - 1) * Real.exp (-(r * x)))
        (Ioi 0) :=
      .of_integral_ne_zero (by rw [key]; positivity)
    have e : ∀ x : ℝ, x ^ (((k : ℝ) + 1) - 1) = x ^ k := by
      intro x
      rw [add_sub_cancel_right, Real.rpow_natCast]
    simp only [e] at hint key
    refine ⟨hint, ?_⟩
    rw [key, Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, Real.rpow_natCast, one_div,
      inv_pow]
    ring
  have mom : ∀ (p r s : ℝ) (k : ℕ), 0 < r → 0 < s →
      OMA.S_arxiv_1803_01082.moment p r s k =
        p * (r * ((k.factorial : ℝ) / r ^ (k + 1))) +
          (1 - p) * (s * ((k.factorial : ℝ) / s ^ (k + 1))) := by
    intro p r s k hr hs
    obtain ⟨i1, v1⟩ := gen k r hr
    obtain ⟨i2, v2⟩ := gen k s hs
    unfold OMA.S_arxiv_1803_01082.moment OMA.S_arxiv_1803_01082.momentDensity
    rw [integral_add (Integrable.const_mul (Integrable.const_mul i1 r) p)
        (Integrable.const_mul (Integrable.const_mul i2 s) (1 - p)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, v1, v2]
  have h1r : ∀ r : ℝ, r ≠ 0 → r * ((Nat.factorial 1 : ℝ) / r ^ (1 + 1)) = r⁻¹ := by
    intro r hr
    rw [Nat.factorial_one, Nat.cast_one, pow_succ, pow_one, one_div, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hr, one_mul]
  have h2r : ∀ r : ℝ, r ≠ 0 → r * ((Nat.factorial 2 : ℝ) / r ^ (2 + 1)) = 2 * r⁻¹ ^ 2 := by
    intro r hr
    rw [Nat.factorial_two]
    field_simp
    ring
  have mom1 : ∀ p r s : ℝ, 0 < r → 0 < s →
      OMA.S_arxiv_1803_01082.moment p r s 1 = p * r⁻¹ + (1 - p) * s⁻¹ := by
    intro p r s hr hs
    rw [mom p r s 1 hr hs, h1r r hr.ne', h1r s hs.ne']
  have mom2 : ∀ p r s : ℝ, 0 < r → 0 < s →
      OMA.S_arxiv_1803_01082.moment p r s 2 = p * (2 * r⁻¹ ^ 2) + (1 - p) * (2 * s⁻¹ ^ 2) := by
    intro p r s hr hs
    rw [mom p r s 2 hr hs, h2r r hr.ne', h2r s hs.ne']
  intro a b p c d q θ
  have ht2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * ht2
  have hlo : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have ha : a = (15 - 2 * Real.sqrt 2) / 31 := rfl
  have hb : b = 2 * Real.sqrt 2 := rfl
  have hp : p = (121 - 32 * Real.sqrt 2) / 257 := rfl
  have hc : c = (3 - Real.sqrt 2) / 7 := rfl
  have hd : d = Real.sqrt 2 := rfl
  have hq : q = (7 - 4 * Real.sqrt 2) / 17 := rfl
  have hθ : θ = 1 / 5 := rfl
  have a0 : 0 < a := by rw [ha]; linarith
  have b0 : 0 < b := by rw [hb]; linarith
  have c0 : 0 < c := by rw [hc]; linarith
  have d0 : 0 < d := by rw [hd]; linarith
  have ia : a⁻¹ = (15 + 2 * Real.sqrt 2) / 7 := by
    rw [ha, inv_div, div_eq_div_iff (show (0 : ℝ) < 15 - 2 * Real.sqrt 2 by linarith).ne'
      (by norm_num)]
    linarith
  have ib : b⁻¹ = Real.sqrt 2 / 4 := by
    rw [hb, inv_eq_iff_eq_inv, inv_div, eq_div_iff (show (0 : ℝ) < Real.sqrt 2 by linarith).ne']
    linarith
  have ic : c⁻¹ = 3 + Real.sqrt 2 := by
    rw [hc, inv_div, div_eq_iff (show (0 : ℝ) < 3 - Real.sqrt 2 by linarith).ne']
    linarith
  have idd : d⁻¹ = Real.sqrt 2 / 2 := by
    rw [hd, inv_eq_iff_eq_inv, inv_div, eq_div_iff (show (0 : ℝ) < Real.sqrt 2 by linarith).ne']
    linarith
  refine ⟨by rw [hθ]; norm_num, by rw [hθ, ha]; linarith, by rw [hθ, hb]; linarith,
    by rw [hθ, hc]; linarith, by rw [hθ, hd]; linarith, by rw [hp]; linarith,
    by rw [hp]; linarith, by rw [hq]; linarith, by rw [hq]; linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mom1 p a b a0 b0, ia, ib, hp]
    linarith
  · rw [mom1 q c d c0 d0, ic, idd, hq]
    linarith
  · rw [mom2 p a b a0 b0, ia, ib, hp]
    linarith
  · rw [mom2 q c d c0 d0, ic, idd, hq]
    linarith
  · have D1 : 0 < 2 * (θ + a + b - 1) := by rw [hθ, ha, hb]; linarith
    have D2 : 0 < 2 * (θ + c + d - 1) := by rw [hθ, hc, hd]; linarith
    unfold OMA.S_arxiv_1803_01082.rateFormula
    rw [Ne, div_eq_div_iff D1.ne' D2.ne', hθ, ha, hb, hc, hd]
    intro h
    linarith
