import OMAReductions.R_oeis_a062964_R2

-- Step H1 of reduction oeis-a062964.R2 (reductions/oeis-a062964.R2.lean)
-- Credit: @julianibarz

open MeasureTheory OMA.S_oeis_a062964

namespace OMA.BBPTail

private noncomputable def numerator (t : ℝ) : ℝ := 4 - 2 * t^3 - t^4 - t^5

private noncomputable def denominator (t : ℝ) : ℝ := 1 - t^8 / 16

private noncomputable def weight (t : ℝ) : ℝ := numerator t / denominator t

private theorem denominator_lower {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ denominator t := by
  unfold denominator
  linarith [pow_le_one₀ (n := 8) ht.1 ht.2]

private theorem denominator_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < denominator t :=
  lt_of_lt_of_le (by norm_num) (denominator_lower ht)

private theorem weight_continuous : ContinuousOn weight (Set.Icc (0 : ℝ) 1) := by
  unfold weight
  exact ContinuousOn.div (by unfold numerator; fun_prop) (by unfold denominator; fun_prop)
    (fun _ ht => (denominator_pos ht).ne')

-- The logarithm terms in the antiderivative cancel at both endpoints.
private theorem integral_weight : (∫ t in (0 : ℝ)..1, weight t) = Real.pi := by
  have order : (0 : ℝ) ≤ 1 := zero_le_one
  let primitive := fun t : ℝ =>
    2 * Real.log (2 - t^2) - 2 * Real.log (1 + (t - 1)^2) + 4 * Real.arctan (t - 1)
  have derivative (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt primitive (weight t) t := by
    rw [Set.uIcc_of_le order] at ht
    have hminus : 0 < 2 - t^2 := by linarith [pow_le_one₀ (n := 2) ht.1 ht.2]
    have hshift : 0 < 1 + (t - 1)^2 := by positivity
    have hid := hasDerivAt_id' t
    have hfirst := (Real.hasDerivAt_log hminus.ne').comp t
      ((hid.pow 2).const_sub 2)
    have hsecond := (Real.hasDerivAt_log hshift.ne').comp t
      (((hid.sub_const 1).pow 2).const_add 1)
    have hthird := (Real.hasDerivAt_arctan (t - 1)).comp t (hid.sub_const 1)
    convert (((hfirst.const_mul 2).sub (hsecond.const_mul 2)).add (hthird.const_mul 4))
      using 1 <;> try rfl
    unfold weight numerator denominator
    have hd : 16 - t^8 ≠ 0 := by linarith [pow_le_one₀ (n := 8) ht.1 ht.2]
    field_simp [hd, hminus.ne', hshift.ne']
    ring
  have hint : IntervalIntegrable weight volume 0 1 :=
    (Set.uIcc_of_le order ▸ weight_continuous).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt derivative hint]
  have hneg : Real.arctan (-1) = -(Real.pi / 4) := by
    rw [Real.arctan_neg, Real.arctan_one]
  dsimp [primitive]
  norm_num [hneg, Real.arctan_zero]
  ring

private noncomputable def coeff (n : ℕ) : ℝ :=
  4 / (8 * (n : ℝ) + 1) - 2 / (8 * (n : ℝ) + 4) - 1 / (8 * (n : ℝ) + 5) - 1 / (8 * (n : ℝ) + 6)

private theorem integral_power (k : ℕ) :
    (∫ t in (0 : ℝ)..1, t^k) = 1 / ((k : ℝ) + 1) := by
  simp [integral_pow]

private theorem integral_coeff (n : ℕ) :
    (∫ t in (0 : ℝ)..1, numerator t * t^(8 * n)) = coeff n := by
  have hp (k : ℕ) : IntervalIntegrable (fun t : ℝ => t^k) volume 0 1 :=
    (continuous_id.pow k).intervalIntegrable _ _
  have h4 := (hp (8 * n)).const_mul 4
  have h2 := (hp (8 * n + 3)).const_mul 2
  calc
    _ = ∫ t in (0 : ℝ)..1, 4 * t^(8 * n) - 2 * t^(8 * n + 3) - t^(8 * n + 4) - t^(8 * n + 5) := by
      congr 1
      funext t
      simp only [numerator, pow_add]
      ring
    _ = coeff n := by
      rw [intervalIntegral.integral_sub ((h4.sub h2).sub (hp _)) (hp _),
        intervalIntegral.integral_sub (h4.sub h2) (hp _),
        intervalIntegral.integral_sub h4 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [integral_power, coeff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring

private theorem x_succ_real (n : ℕ) : (x (n + 1) : ℝ) = 16 * (x n : ℝ) + coeff n := by
  rw [x]
  push_cast
  congr 1
  unfold coeff
  have hz : 0 ≤ (n : ℝ) := by positivity
  generalize (n : ℝ) = z at *
  have ha : 0 < 8 * z + 1 := by positivity
  have hb : 0 < 8 * z + 4 := by positivity
  have hc : 0 < 8 * z + 5 := by positivity
  have hd : 0 < 8 * z + 6 := by positivity
  rw [show 512 * (z + 1)^4 - 1024 * (z + 1)^3 + 712 * (z + 1)^2 - 206 * (z + 1) + 21 =
    (8 * z + 1) * (8 * z + 4) * (8 * z + 5) * (8 * z + 6) / 8 by ring]
  field_simp [ha.ne', hb.ne', hc.ne', hd.ne']
  ring

private noncomputable def moment (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, weight t * t^(8 * n)

private theorem moment_continuous (n : ℕ) :
    ContinuousOn (fun t => weight t * t^(8 * n)) (Set.Icc (0 : ℝ) 1) :=
  weight_continuous.mul (continuous_id.pow _).continuousOn

private theorem moment_integrable (n : ℕ) :
    IntervalIntegrable (fun t => weight t * t^(8 * n)) volume 0 1 :=
  (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ moment_continuous n).intervalIntegrable

-- Subtracting the next scaled moment cancels the geometric denominator.
private theorem moment_step (n : ℕ) : moment n - moment (n + 1) / 16 = coeff n := by
  rw [moment, moment, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (moment_integrable n) ((moment_integrable (n + 1)).div_const 16),
    ← integral_coeff]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
  change weight t * t^(8 * n) - weight t * t^(8 * (n + 1)) / 16 = numerator t * t^(8 * n)
  have hweight : weight t - weight t * t^8 / 16 = numerator t := by
    calc
      _ = weight t * denominator t := by unfold denominator; ring
      _ = numerator t := div_mul_cancel₀ _ (denominator_pos ht).ne'
  rw [show 8 * (n + 1) = 8 * n + 8 by omega, pow_add, ← hweight]
  ring

-- The moments satisfy the same recurrence as the scaled remainder.
private theorem moment_eq (n : ℕ) : moment n = Real.pi * 16^n - 16 * (x n : ℝ) := by
  induction n with
  | zero => simpa [moment, x] using integral_weight
  | succ n ih =>
    calc
      moment (n + 1) = 16 * (moment n - coeff n) := by linarith [moment_step n]
      _ = _ := by rw [ih, x_succ_real, pow_succ]; ring

private theorem weight_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ weight t := by
  apply div_nonneg _ (denominator_pos ht).le
  have hp : numerator t = (1 - t) * (t^2 + 2) * (t^2 + 2 * t + 2) := by unfold numerator; ring
  rw [hp]
  have ht0 := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  positivity

private theorem weight_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : weight t ≤ 8 := by
  apply (div_le_iff₀ (denominator_pos ht)).2
  unfold numerator
  linarith [denominator_lower ht, pow_nonneg ht.1 3, pow_nonneg ht.1 4, pow_nonneg ht.1 5]

private theorem moment_pos (n : ℕ) : 0 < moment n := by
  apply intervalIntegral.integral_pos zero_lt_one (moment_continuous n)
  · intro t ht
    exact mul_nonneg (weight_nonneg ⟨ht.1.le, ht.2⟩) (pow_nonneg ht.1.le _)
  · refine ⟨1 / 2, by norm_num, mul_pos ?_ (pow_pos (by norm_num) _)⟩
    norm_num [weight, numerator, denominator]

private theorem moment_lt_one (n : ℕ) (hn : 17 ≤ n) : moment n < 1 := by
  have hp : IntervalIntegrable (fun t : ℝ => t^(8 * n)) volume 0 1 :=
    (continuous_id.pow _).intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on zero_le_one
    (moment_integrable n) (hp.const_mul 8)
    (fun t ht => mul_le_mul_of_nonneg_right (weight_le ht) (pow_nonneg ht.1 _))
  rw [intervalIntegral.integral_const_mul, integral_power, mul_one_div] at hle
  refine hle.trans_lt ((div_lt_iff₀ (by positivity)).2 ?_)
  have hn' : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast
  linarith

private theorem tail (n : ℕ) (hn : 17 ≤ n) :
    Real.pi * 16^(n - 1) - (x n : ℝ) = moment n / 16 := by
  have hp : (16 : ℝ)^n = 16^(n - 1) * 16 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [moment_eq, hp]
  ring

end OMA.BBPTail

theorem OMA.solution : OMA.R_oeis_a062964_R2.H1 := by
  intro n hn
  rw [OMA.BBPTail.tail n hn]
  constructor
  · exact div_pos (OMA.BBPTail.moment_pos n) (by norm_num)
  · exact div_lt_div_of_pos_right (OMA.BBPTail.moment_lt_one n hn) (by norm_num)
