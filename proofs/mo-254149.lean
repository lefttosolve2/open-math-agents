import OMAStatements.S_mo_254149

open OMA.S_mo_254149 MeasureTheory Set
open scoped ENNReal

/-- The character `x ↦ exp (2 π i m x)`. -/
noncomputable def E (m : ℤ) (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * m * x : ℝ) : ℂ))

lemma E_add (m : ℤ) (x y : ℝ) : E m (x + y) = E m x * E m y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_E (m : ℤ) (x : ℝ) : ‖E m x‖ = 1 := by
  unfold E
  exact Complex.norm_exp_I_mul_ofReal _

lemma E_one (m : ℤ) : E m 1 = 1 := by
  unfold E
  have := Complex.exp_int_mul_two_pi_mul_I m
  rw [← this]
  congr 1
  push_cast
  ring

lemma E_mul (m n : ℤ) (x : ℝ) : E m x * E n x = E (m + n) x := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma E_continuous (m : ℤ) : Continuous (E m) := by
  unfold E
  fun_prop

lemma E_sub_le (m : ℤ) (x y : ℝ) : ‖E m x - E m y‖ ≤ min 2 (2 * Real.pi * |(m : ℝ)| * |x - y|) := by
  apply le_min
  · calc ‖E m x - E m y‖ ≤ ‖E m x‖ + ‖E m y‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_E, norm_E]; norm_num
  · have h1 : E m x - E m y = E m y * (E m (x - y) - 1) := by
      have : E m x = E m y * E m (x - y) := by rw [← E_add]; congr 1; ring
      rw [mul_sub, ← this, mul_one]
    rw [h1, norm_mul, norm_E, one_mul]
    have := @Real.norm_exp_I_mul_ofReal_sub_one_le (2 * Real.pi * m * (x - y))
    unfold E
    refine this.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    norm_num

/-- the dyadic Hoelder sum -/
noncomputable def S (α : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (2 : ℝ) ^ (-((k : ℝ) * α)) * min 2 (2 * Real.pi * (2 : ℝ) ^ k * r)

lemma S_succ (α : ℝ) (N : ℕ) (r : ℝ) :
    S α (N + 1) r = min 2 (2 * Real.pi * r) + (2 : ℝ) ^ (-α) * S α N (2 * r) := by
  unfold S
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro k _
    have : (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * α)) = (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-((k : ℝ) * α)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    rw [this]
    have h2 : 2 * Real.pi * (2 : ℝ) ^ (k + 1) * r = 2 * Real.pi * (2 : ℝ) ^ k * (2 * r) := by
      ring
    rw [h2]
    ring

lemma S_nonneg (α : ℝ) (N : ℕ) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ S α N r := by
  unfold S
  apply Finset.sum_nonneg
  intro k _
  apply mul_nonneg (by positivity)
  apply le_min (by norm_num)
  positivity

lemma S_le_top (α : ℝ) (hα : 0 < α) (N : ℕ) (r : ℝ) :
    S α N r ≤ 2 / (1 - (2 : ℝ) ^ (-α)) := by
  have hq : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq0 : 0 < (2 : ℝ) ^ (-α) := by positivity
  induction N generalizing r with
  | zero => unfold S; simp; apply div_nonneg (by norm_num); linarith
  | succ N ih =>
    rw [S_succ]
    have h1 : min 2 (2 * Real.pi * r) ≤ 2 := min_le_left _ _
    have h2 := ih (2 * r)
    have hne : 1 - (2 : ℝ) ^ (-α) ≠ 0 := by linarith
    have h3 : (2 : ℝ) ^ (-α) * (2 / (1 - (2 : ℝ) ^ (-α))) + 2 = 2 / (1 - (2 : ℝ) ^ (-α)) := by
      field_simp
      ring
    nlinarith [mul_le_mul_of_nonneg_left h2 hq0.le]

lemma S_le (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ (N : ℕ) (r : ℝ), 0 ≤ r → S α N r ≤ K0 * r ^ α := by
  set q : ℝ := (2 : ℝ) ^ (-α) with hqdef
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq0 : 0 < q := by positivity
  set c : ℝ := 2 * Real.pi with hc
  have hc0 : 0 < c := by positivity
  set d : ℝ := (2 : ℝ) ^ (1 - α) - 1 with hd
  have hd0 : 0 < d := by
    have : (1 : ℝ) < (2 : ℝ) ^ (1 - α) := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  set B : ℝ := c / d with hB
  set T : ℝ := 2 / (1 - q) with hT
  have hT0 : 0 ≤ T := by apply div_nonneg (by norm_num); linarith
  have hB0 : 0 ≤ B := by positivity
  set A : ℝ := (T + B) * 2 ^ α + B with hA
  have key : ∀ (N : ℕ) (r : ℝ), 0 < r → r ≤ 1 → S α N r ≤ A * r ^ α - B * r := by
    intro N
    induction N with
    | zero =>
      intro r hr0 hr1
      unfold S
      simp
      have h1 : r ^ α ≥ r := by
        calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
          _ ≤ r ^ α := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hα1.le
      have h2 : 0 ≤ (T + B) * 2 ^ α := by positivity
      nlinarith [mul_nonneg h2 (Real.rpow_nonneg hr0.le α)]
    | succ N ih =>
      intro r hr0 hr1
      rw [S_succ]
      by_cases hr : r ≤ 1 / 2
      · have hih := ih (2 * r) (by linarith) (by linarith)
        have h1 : min 2 (c * r) ≤ c * r := min_le_right _ _
        have h2 : (2 * r) ^ α = 2 ^ α * r ^ α := Real.mul_rpow (by norm_num) hr0.le
        have h3 : q * (2 : ℝ) ^ α = 1 := by
          rw [hqdef, ← Real.rpow_add (by norm_num)]; simp
        have h4 : q * 2 = 2 ^ (1 - α) := by
          rw [hqdef, show (2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-α) by
            rw [← Real.rpow_add (by norm_num)]; ring_nf]
          simp; ring
        have h5 : q * (A * (2 * r) ^ α - B * (2 * r)) = A * r ^ α - B * r - B * d * r + c * r - c * r := by
          rw [h2]
          have : q * (A * (2 ^ α * r ^ α) - B * (2 * r)) =
              A * (q * 2 ^ α) * r ^ α - B * (q * 2) * r := by ring
          rw [this, h3, h4, hd]
          ring
        have h6 : B * d = c := by rw [hB]; field_simp
        have h7 := mul_le_mul_of_nonneg_left hih hq0.le
        nlinarith
      · push Not at hr
        have h1 : min 2 (2 * Real.pi * r) ≤ 2 := min_le_left _ _
        have h2 : S α N (2 * r) ≤ T := S_le_top α hα0 N (2 * r)
        have hne : 1 - q ≠ 0 := by linarith
        have h11 : r ≤ r ^ α := by
          calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
            _ ≤ r ^ α := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hα1.le
        have h3 : 1 / 2 < r := hr
        have h4 : (1 / 2 : ℝ) ^ α ≤ r ^ α := Real.rpow_le_rpow (by norm_num) h3.le hα0.le
        have h5 : (1 / 2 : ℝ) ^ α * 2 ^ α = 1 := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        have h6 : q * T + 2 = T := by rw [hT]; field_simp; ring
        have h7 : q * S α N (2 * r) ≤ q * T := mul_le_mul_of_nonneg_left h2 hq0.le
        have h8 : T ≤ (T + B) * 2 ^ α * r ^ α := by
          have : T ≤ (T + B) * 2 ^ α * (1 / 2) ^ α := by
            have : (T + B) * 2 ^ α * (1 / 2) ^ α = T + B := by
              rw [mul_assoc, mul_comm ((2 : ℝ) ^ α), h5]; ring
            linarith
          have h9 : 0 ≤ (T + B) * 2 ^ α := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h4 h9]
        nlinarith [mul_le_mul_of_nonneg_left h11 hB0]
  refine ⟨A + T, by positivity, ?_⟩
  intro N r hr
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0
    unfold S
    simp [Real.zero_rpow hα0.ne']
  · rcases le_or_gt r 1 with h1 | h1
    · have := key N r hpos h1
      have h2 : 0 ≤ B * r := by positivity
      have h3 : 0 ≤ T * r ^ α := by positivity
      nlinarith
    · have h2 := S_le_top α hα0 N r
      have h3 : 1 ≤ r ^ α := Real.one_le_rpow h1.le hα0.le
      have h4 : 0 ≤ A * r ^ α := by positivity
      nlinarith

/-- test functions: lacunary trigonometric polynomials -/
noncomputable def fN (α : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, (((2 : ℝ) ^ (-((k : ℝ) * α)) : ℝ) : ℂ) * E ((2 : ℤ) ^ k) x

lemma fN_periodic (α : ℝ) (N : ℕ) : Function.Periodic (fN α N) 1 := by
  intro x
  unfold fN
  apply Finset.sum_congr rfl
  intro k _
  rw [E_add, E_one, mul_one]

lemma fN_continuous (α : ℝ) (N : ℕ) : Continuous (fN α N) := by
  unfold fN
  apply continuous_finsetSum
  intro k _
  exact continuous_const.mul (E_continuous _)

lemma fN_holder (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ (N : ℕ) (x y : ℝ), ‖fN α N x - fN α N y‖ ≤ K0 * |x - y| ^ α := by
  obtain ⟨K0, hK0, hK⟩ := S_le α hα0 hα1
  refine ⟨K0, hK0, ?_⟩
  intro N x y
  have e : fN α N x - fN α N y =
      ∑ k ∈ Finset.range N, (((2 : ℝ) ^ (-((k : ℝ) * α)) : ℝ) : ℂ) *
        (E ((2 : ℤ) ^ k) x - E ((2 : ℤ) ^ k) y) := by
    unfold fN
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [e]
  calc _ ≤ ∑ k ∈ Finset.range N, ‖(((2 : ℝ) ^ (-((k : ℝ) * α)) : ℝ) : ℂ) *
        (E ((2 : ℤ) ^ k) x - E ((2 : ℤ) ^ k) y)‖ := norm_sum_le _ _
    _ ≤ S α N |x - y| := by
        unfold S
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (E_sub_le _ x y).trans ?_
        have : |(((2 : ℤ) ^ k : ℤ) : ℝ)| = (2 : ℝ) ^ k := by
          push_cast
          exact abs_of_pos (by positivity)
        rw [this]
    _ ≤ _ := hK N _ (abs_nonneg _)

lemma E_zero (x : ℝ) : E 0 x = 1 := by
  unfold E
  simp

lemma integral_E (m : ℤ) (hm : m ≠ 0) : ∫ x in (0 : ℝ)..1, E m x = 0 := by
  have hE : E m = fun x : ℝ => Complex.exp ((Complex.I * (2 * Real.pi * m)) * (x : ℂ)) := by
    funext x
    unfold E
    congr 1
    push_cast
    ring
  have hc : Complex.I * (2 * Real.pi * m) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    simp [Complex.I_ne_zero, Real.pi_ne_zero, this]
  have h1 : Complex.exp ((Complex.I * (2 * Real.pi * m)) * ((1 : ℝ) : ℂ)) = 1 := by
    have := E_one m
    unfold E at this
    rw [← this]
    congr 1
    push_cast
    ring
  rw [hE, integral_exp_mul_complex hc, h1]
  simp

lemma norm_E_sub_one_sq (m : ℤ) (h : ℝ) (h1 : Real.pi / 2 ≤ 2 * Real.pi * m * h)
    (h2 : 2 * Real.pi * m * h ≤ Real.pi) : 2 ≤ ‖E m h - 1‖ ^ 2 := by
  unfold E
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs]
  set θ := 2 * Real.pi * m * h with hθ
  have hc : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Real.pi_pos])
  have h3 := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h3
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]


/-- Fourier coefficient on the unit interval. -/
noncomputable def cf (f : ℝ → ℂ) (m : ℤ) : ℂ := ∫ x in (0 : ℝ)..1, f x * E (-m) x

lemma E_neg_mul (m : ℤ) (a : ℝ) : E (-m) a * E m a = 1 := by
  rw [E_mul]
  simp [E_zero]

lemma E_periodic (m : ℤ) : Function.Periodic (E m) 1 := by
  intro x
  rw [E_add, E_one, mul_one]

lemma cf_shift (f : ℝ → ℂ) (hf : Function.Periodic f 1) (m : ℤ) (a : ℝ) :
    ∫ x in (0 : ℝ)..1, f (x + a) * E (-m) x = E m a * cf f m := by
  have hper : Function.Periodic (fun x => f x * E (-m) x) 1 := by
    intro x
    simp only
    rw [hf x, E_periodic]
  have e1 : ∀ x : ℝ, f (x + a) * E (-m) x = E m a * (fun y => f y * E (-m) y) (x + a) := by
    intro x
    simp only
    have : E (-m) (x + a) = E (-m) x * E (-m) a := E_add _ _ _
    rw [this]
    have h2 := E_neg_mul m a
    calc f (x + a) * E (-m) x = f (x + a) * E (-m) x * (E (-m) a * E m a) := by rw [h2, mul_one]
      _ = _ := by ring
  simp_rw [e1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right
    (fun y => f y * E (-m) y)]
  unfold cf
  congr 1
  have := hper.intervalIntegral_add_eq a 0
  rw [zero_add] at this
  rw [show (0 : ℝ) + a = a by ring, show (1 : ℝ) + a = a + 1 by ring, this]

lemma cf_second (f : ℝ → ℂ) (hf : Function.Periodic f 1) (hc : Continuous f) (m : ℤ) (h : ℝ) :
    ∫ x in (0 : ℝ)..1, secondDiff f h x * E (-m) x = (E m h - 1) ^ 2 * cf f m := by
  have e : ∀ x : ℝ, secondDiff f h x * E (-m) x =
      f (x + (h + h)) * E (-m) x - 2 * (f (x + h) * E (-m) x) + f x * E (-m) x := by
    intro x
    unfold secondDiff
    rw [show x + h + h = x + (h + h) by ring]
    ring
  simp_rw [e]
  have i1 : ∀ a : ℝ, IntervalIntegrable (fun x => f (x + a) * E (-m) x) volume 0 1 := by
    intro a
    apply Continuous.intervalIntegrable
    exact (hc.comp (continuous_id.add continuous_const)).mul (E_continuous _)
  have i2 : IntervalIntegrable (fun x => f x * E (-m) x) volume 0 1 :=
    (hc.mul (E_continuous _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · have h1 := cf_shift f hf m (h + h)
    have h2 := cf_shift f hf m h
    rw [h1, h2]
    have : E m (h + h) = E m h * E m h := E_add _ _ _
    rw [this]
    unfold cf
    ring
  · exact i1 _
  · exact (i1 h).const_mul 2
  · exact (i1 _).sub ((i1 h).const_mul 2)
  · exact i2

lemma two_pow_mul_u (j : ℕ) : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by
  rw [← mul_pow]
  norm_num

lemma jensen_Ioc (p : ℝ) (hp : 1 ≤ p) (g : ℝ → ℂ) (hg : Continuous g) :
    (∫⁻ x in Ioc (0 : ℝ) 1, ‖g x‖ₑ) ^ p ≤ ∫⁻ x in Ioc (0 : ℝ) 1, ‖g x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have hm : AEStronglyMeasurable g (volume.restrict (Ioc (0 : ℝ) 1)) :=
    hg.aestronglyMeasurable
  have := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (f := g) (p := 1) (q := p) one_pos hp hm
  simp only [measure_univ, ENNReal.one_rpow, mul_one] at this
  unfold eLpNorm' at this
  simp only [ENNReal.rpow_one, div_one] at this
  have h2 := ENNReal.rpow_le_rpow this hp0.le
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] at h2
  exact h2

lemma secondDiff_continuous (f : ℝ → ℂ) (hc : Continuous f) (h : ℝ) :
    Continuous (secondDiff f h) := by
  unfold secondDiff
  fun_prop

lemma inner_lower (p : ℝ) (hp : 1 ≤ p) (f : ℝ → ℂ) (hf : Function.Periodic f 1)
    (hc : Continuous f) (j : ℕ) (h : ℝ) (hh : h ∈ Set.Ico ((1 / 2 : ℝ) ^ j / 4) ((1 / 2 : ℝ) ^ j / 2)) :
    ENNReal.ofReal ((2 * ‖cf f ((2 : ℤ) ^ j)‖) ^ p) ≤
      ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖secondDiff f h x‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  set g := secondDiff f h with hg
  have hgc : Continuous g := secondDiff_continuous f hc h
  have hL := cf_second f hf hc ((2 : ℤ) ^ j) h
  have hnorm : 2 * ‖cf f ((2 : ℤ) ^ j)‖ ≤ ‖(E ((2 : ℤ) ^ j) h - 1) ^ 2 * cf f ((2 : ℤ) ^ j)‖ := by
    rw [norm_mul, norm_pow]
    have hsq : 2 ≤ ‖E ((2 : ℤ) ^ j) h - 1‖ ^ 2 := by
      apply norm_E_sub_one_sq
      · have h1 := hh.1
        have h2 := two_pow_mul_u j
        push_cast
        have : Real.pi / 2 = 2 * Real.pi * (2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j / 4) := by
          calc Real.pi / 2 = 2 * Real.pi * ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) / 4 := by rw [h2]; ring
            _ = _ := by ring
        rw [this]
        apply mul_le_mul_of_nonneg_left h1
        positivity
      · have h1 := hh.2
        have h2 := two_pow_mul_u j
        push_cast
        have : Real.pi = 2 * Real.pi * (2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j / 2) := by
          calc Real.pi = 2 * Real.pi * ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) / 2 := by rw [h2]; ring
            _ = _ := by ring
        conv_rhs => rw [this]
        apply mul_le_mul_of_nonneg_left h1.le
        positivity
    nlinarith [norm_nonneg (cf f ((2 : ℤ) ^ j))]
  have hle : ENNReal.ofReal (2 * ‖cf f ((2 : ℤ) ^ j)‖) ≤ ∫⁻ x in Ioc (0 : ℝ) 1, ‖g x‖ₑ := by
    calc ENNReal.ofReal (2 * ‖cf f ((2 : ℤ) ^ j)‖) ≤
          ENNReal.ofReal ‖(E ((2 : ℤ) ^ j) h - 1) ^ 2 * cf f ((2 : ℤ) ^ j)‖ :=
          ENNReal.ofReal_le_ofReal hnorm
      _ = ‖∫ x in (0 : ℝ)..1, g x * E (-((2 : ℤ) ^ j)) x‖ₑ := by
          rw [← hL, ofReal_norm]
      _ ≤ ∫⁻ x in Ioc (0 : ℝ) 1, ‖g x * E (-((2 : ℤ) ^ j)) x‖ₑ := by
          rw [intervalIntegral.integral_of_le zero_le_one]
          exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ x in Ioc (0 : ℝ) 1, ‖g x‖ₑ := by
          apply lintegral_congr
          intro x
          rw [enorm_mul]
          have : ‖E (-((2 : ℤ) ^ j)) x‖ₑ = 1 := by
            rw [← ofReal_norm, norm_E]; simp
          rw [this, mul_one]
  have h1 := ENNReal.rpow_le_rpow hle hp0.le
  have h2 := jensen_Ioc p hp g hgc
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
  refine h1.trans (h2.trans (le_of_eq ?_))
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]

lemma window_lower (p : ℝ) (hp : 1 ≤ p) (f : ℝ → ℂ) (hf : Function.Periodic f 1)
    (hc : Continuous f) (j : ℕ) :
    ENNReal.ofReal ((2 * ‖cf f ((2 : ℤ) ^ j)‖) ^ p * (2 : ℝ) ^ j) ≤
      ∫⁻ h in Set.Ico ((1 / 2 : ℝ) ^ j / 4) ((1 / 2 : ℝ) ^ j / 2),
        ENNReal.ofReal (h⁻¹ ^ 2) *
          ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖secondDiff f h x‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  set u : ℝ := (1 / 2 : ℝ) ^ j with hu
  have hu0 : 0 < u := by positivity
  have hu2 : (2 : ℝ) ^ j * u = 1 := two_pow_mul_u j
  set A : ℝ := 2 * ‖cf f ((2 : ℤ) ^ j)‖ with hA
  have hA0 : 0 ≤ A := by positivity
  set X : ℝ := A ^ p * (4 / u ^ 2) with hX
  have hX0 : 0 ≤ X := by positivity
  have pt : ∀ h ∈ Set.Ico (u / 4) (u / 2), ENNReal.ofReal X ≤
      ENNReal.ofReal (h⁻¹ ^ 2) *
        ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖secondDiff f h x‖ ^ p) := by
    intro h hh
    have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh.1
    have h1 := inner_lower p hp f hf hc j h hh
    have h2 : ENNReal.ofReal (4 / u ^ 2) ≤ ENNReal.ofReal (h⁻¹ ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      have : 4 / u ^ 2 = (u ^ 2 / 4)⁻¹ := by field_simp
      rw [this, inv_pow]
      apply inv_anti₀ (by positivity)
      have := hh.2
      nlinarith
    rw [hX, ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal (h⁻¹ ^ 2))]
    exact mul_le_mul' h1 h2
  have hvol : volume (Set.Ico (u / 4) (u / 2)) = ENNReal.ofReal (u / 2 - u / 4) := by
    rw [Real.volume_Ico]
  calc ENNReal.ofReal (A ^ p * (2 : ℝ) ^ j) = ENNReal.ofReal (X * (u / 2 - u / 4)) := by
        congr 1
        rw [hX]
        have : (2 : ℝ) ^ j = 1 / u := by
          field_simp
          linarith
        rw [this]
        field_simp
        ring
    _ = ENNReal.ofReal X * ENNReal.ofReal (u / 2 - u / 4) := ENNReal.ofReal_mul hX0
    _ = ∫⁻ h in Set.Ico (u / 4) (u / 2), ENNReal.ofReal X := by
        rw [setLIntegral_const, hvol]
    _ ≤ _ := setLIntegral_mono' measurableSet_Ico pt

lemma energy_lower (p : ℝ) (hp : 1 ≤ p) (f : ℝ → ℂ) (hf : Function.Periodic f 1)
    (hc : Continuous f) (N : ℕ) :
    ∑ j ∈ Finset.range N, ENNReal.ofReal ((2 * ‖cf f ((2 : ℤ) ^ j)‖) ^ p * (2 : ℝ) ^ j) ≤
      besovEnergy p f := by
  unfold besovEnergy
  refine le_trans ?_ le_add_self
  set F : ℝ → ENNReal := fun h => ENNReal.ofReal (h⁻¹ ^ 2) *
      ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖secondDiff f h x‖ ^ p) with hF
  have hsub : (⋃ j ∈ Finset.range N, Set.Ico ((1 / 2 : ℝ) ^ j / 4) ((1 / 2 : ℝ) ^ j / 2)) ⊆
      Ioo (0 : ℝ) 1 := by
    intro h hh
    simp only [Set.mem_iUnion] at hh
    obtain ⟨j, _, hj⟩ := hh
    have hu0 : 0 < (1 / 2 : ℝ) ^ j := by positivity
    have hu1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨lt_of_lt_of_le (by positivity) hj.1, by linarith [hj.2]⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
      (fun j : ℕ => Set.Ico ((1 / 2 : ℝ) ^ j / 4) ((1 / 2 : ℝ) ^ j / 2)) := by
    have key : ∀ i j : ℕ, i < j → Disjoint (Set.Ico ((1 / 2 : ℝ) ^ i / 4) ((1 / 2 : ℝ) ^ i / 2))
        (Set.Ico ((1 / 2 : ℝ) ^ j / 4) ((1 / 2 : ℝ) ^ j / 2)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro h hi hj
      have h1 : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (i + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
      have h2 : (1 / 2 : ℝ) ^ (i + 1) = (1 / 2 : ℝ) ^ i / 2 := by rw [pow_succ]; ring
      have := hi.1
      have := hj.2
      linarith
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  calc _ ≤ ∑ j ∈ Finset.range N, ∫⁻ h in Set.Ico ((1 / 2 : ℝ) ^ j / 4) ((1 / 2 : ℝ) ^ j / 2), F h := by
        apply Finset.sum_le_sum
        intro j _
        exact window_lower p hp f hf hc j
    _ = ∫⁻ h in (⋃ j ∈ Finset.range N, Set.Ico ((1 / 2 : ℝ) ^ j / 4) ((1 / 2 : ℝ) ^ j / 2)), F h := by
        rw [lintegral_biUnion_finset hdisj (fun j _ => measurableSet_Ico)]
    _ ≤ ∫⁻ h in Ioo (0 : ℝ) 1, F h := lintegral_mono_set hsub

lemma cf_fN (γ : ℝ) (N j : ℕ) (hj : j < N) :
    cf (fN γ N) ((2 : ℤ) ^ j) = (((2 : ℝ) ^ (-((j : ℝ) * γ)) : ℝ) : ℂ) := by
  unfold cf
  have e : ∀ x, fN γ N x * E (-((2 : ℤ) ^ j)) x =
      ∑ k ∈ Finset.range N, (((2 : ℝ) ^ (-((k : ℝ) * γ)) : ℝ) : ℂ) *
        E ((2 : ℤ) ^ k + -((2 : ℤ) ^ j)) x := by
    intro x
    unfold fN
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_assoc, E_mul]
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_eq_single j]
    · rw [intervalIntegral.integral_const_mul]
      simp [E_zero]
    · intro k _ hk
      rw [intervalIntegral.integral_const_mul, integral_E, mul_zero]
      intro hcon
      have : (2 : ℤ) ^ k = 2 ^ j := by linarith
      exact hk (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this))
    · intro hj'
      exact absurd (Finset.mem_range.mpr hj) hj'
  · intro k _
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (E_continuous _)

lemma term_ge_one (p γ : ℝ) (hp : 1 ≤ p) (hγ : γ * p ≤ 1) (j : ℕ) :
    1 ≤ (2 * (2 : ℝ) ^ (-((j : ℝ) * γ))) ^ p * (2 : ℝ) ^ j := by
  have hp0 : 0 < p := by linarith
  have ha0 : 0 < (2 : ℝ) ^ (-((j : ℝ) * γ)) := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.mul_rpow (by norm_num) ha0.le, ← Real.rpow_mul (by norm_num)]
  have e4 : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
  have e5 : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) hp0.le
  have e6 : (1 : ℝ) ≤ (2 : ℝ) ^ (-((j : ℝ) * γ) * p + (j : ℝ)) := by
    apply Real.one_le_rpow (by norm_num)
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have e7 : (2 : ℝ) ^ (-((j : ℝ) * γ) * p + (j : ℝ)) =
      (2 : ℝ) ^ (-((j : ℝ) * γ) * p) * (2 : ℝ) ^ (j : ℝ) :=
    Real.rpow_add (by norm_num) _ _
  rw [e4]
  have e8 : 0 < (2 : ℝ) ^ (-((j : ℝ) * γ) * p) * (2 : ℝ) ^ (j : ℝ) := by positivity
  nlinarith

lemma fN_sup (γ : ℝ) (hγ : 0 < γ) (N : ℕ) (x : ℝ) :
    ‖fN γ N x‖ ≤ 1 / (1 - (2 : ℝ) ^ (-γ)) := by
  have hq : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq0 : 0 < (2 : ℝ) ^ (-γ) := by positivity
  unfold fN
  calc _ ≤ ∑ k ∈ Finset.range N, ‖(((2 : ℝ) ^ (-((k : ℝ) * γ)) : ℝ) : ℂ) * E ((2 : ℤ) ^ k) x‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-γ)) ^ k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
    _ ≤ 1 / (1 - (2 : ℝ) ^ (-γ)) := by
        have h1 : 1 - (2 : ℝ) ^ (-γ) ≠ 0 := by linarith
        have h2 : (2 : ℝ) ^ (-γ) - 1 ≠ 0 := by linarith
        have e : (((2 : ℝ) ^ (-γ)) ^ N - 1) / ((2 : ℝ) ^ (-γ) - 1) =
            (1 - ((2 : ℝ) ^ (-γ)) ^ N) / (1 - (2 : ℝ) ^ (-γ)) := by
          field_simp
          ring
        rw [geom_sum_eq hq.ne, e]
        have : 0 ≤ ((2 : ℝ) ^ (-γ)) ^ N := by positivity
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)

lemma failAB (p α : ℝ) (hp : 1 ≤ p) (hα0 : 0 ≤ α) (hα1 : α < 1) (hαp : α * p ≤ 1) :
    ¬ ∃ C > (0 : ℝ), ∀ (f : ℝ → ℂ) (M : ℝ), 0 ≤ M → HolderBound α f M →
        besovEnergy p f ≤ ENNReal.ofReal ((C * M) ^ p) := by
  rintro ⟨C, hC0, hC⟩
  have hp0 : 0 < p := by linarith
  set γ : ℝ := max α (1 / (2 * p)) with hγ
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hγ1 : γ < 1 := by
    apply max_lt hα1
    rw [div_lt_one (by positivity)]
    linarith
  have hγp : γ * p ≤ 1 := by
    rcases le_total α (1 / (2 * p)) with h | h
    · rw [hγ, max_eq_right h]
      have : 1 / (2 * p) * p = 1 / 2 := by field_simp
      rw [this]; norm_num
    · rw [hγ, max_eq_left h]
      exact hαp
  have hαγ : α ≤ γ := le_max_left _ _
  obtain ⟨K0, hK0, hK⟩ := fN_holder γ hγ0 hγ1
  set B : ℝ := 1 / (1 - (2 : ℝ) ^ (-γ)) with hB
  have hq : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hB0 : 0 ≤ B := by
    rw [hB]; apply div_nonneg (by norm_num); linarith
  set M0 : ℝ := K0 + 2 * B with hM0
  have hM00 : 0 ≤ M0 := by positivity
  have hfl : ⌊α⌋₊ = 0 := Nat.floor_eq_zero.mpr hα1
  have HB : ∀ N : ℕ, HolderBound α (fN γ N) M0 := by
    intro N
    unfold HolderBound
    rw [hfl]
    refine ⟨fN_periodic γ N, ?_, ?_, ?_⟩
    · exact contDiff_zero.mpr (fN_continuous γ N)
    · intro k hk x
      have : k = 0 := by omega
      subst this
      rw [iteratedDeriv_zero]
      have := fN_sup γ hγ0 N x
      linarith
    · intro _ x y
      rw [iteratedDeriv_zero]
      simp only [Nat.cast_zero, sub_zero]
      rcases eq_or_ne x y with hxy | hxy
      · subst hxy
        simp only [sub_self, norm_zero]
        positivity
      · have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
        rcases le_or_gt |x - y| 1 with h1 | h1
        · calc ‖fN γ N x - fN γ N y‖ ≤ K0 * |x - y| ^ γ := hK N x y
            _ ≤ K0 * |x - y| ^ α := by
              apply mul_le_mul_of_nonneg_left _ hK0
              exact Real.rpow_le_rpow_of_exponent_ge hd h1 hαγ
            _ ≤ M0 * |x - y| ^ α := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [hM0]; linarith
        · calc ‖fN γ N x - fN γ N y‖ ≤ ‖fN γ N x‖ + ‖fN γ N y‖ := norm_sub_le _ _
            _ ≤ 2 * B := by
              have := fN_sup γ hγ0 N x
              have := fN_sup γ hγ0 N y
              linarith
            _ ≤ M0 := by rw [hM0]; linarith
            _ ≤ M0 * |x - y| ^ α := by
              have := Real.one_le_rpow h1.le hα0
              nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((C * M0) ^ p)
  have h1 := hC (fN γ n) M0 hM00 (HB n)
  have h2 := energy_lower p hp (fN γ n) (fN_periodic γ n) (fN_continuous γ n) n
  have h3 : (n : ENNReal) ≤ besovEnergy p (fN γ n) := by
    refine le_trans ?_ h2
    calc (n : ENNReal) = ∑ j ∈ Finset.range n, (1 : ENNReal) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [cf_fN γ n j (Finset.mem_range.mp hj), Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (term_ge_one p γ hp hγp j)
  have h4 := h3.trans h1
  rw [← ENNReal.ofReal_natCast] at h4
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4
  linarith

lemma D1 (f : ℝ → ℂ) (hf : Differentiable ℝ f) (B h x : ℝ) (hh : 0 ≤ h)
    (hB : ∀ s : ℝ, ‖deriv f (x + h + s) - deriv f (x + s)‖ ≤ B) :
    ‖secondDiff f h x‖ ≤ B * h := by
  set g : ℝ → ℂ := fun y => f (x + h + y) - f (x + y) with hg
  have hd : ∀ y : ℝ, HasDerivAt g (deriv f (x + h + y) - deriv f (x + y)) y := by
    intro y
    exact ((hf (x + h + y)).hasDerivAt.comp_const_add (x + h) y).sub
      ((hf (x + y)).hasDerivAt.comp_const_add x y)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (f' := fun y => deriv f (x + h + y) - deriv f (x + y)) (s := Set.univ) (C := B)
    (x := 0) (y := h) (fun y _ => (hd y).hasDerivWithinAt) (fun y _ => hB y) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  have e : secondDiff f h x = g h - g 0 := by
    simp [secondDiff, hg]
  rw [e]
  simpa [abs_of_nonneg hh] using this

lemma sd_bound (α : ℝ) (hα : 0 < α) (f : ℝ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hB : HolderBound α f M)
    (h x : ℝ) (hh : 0 < h) : ‖secondDiff f h x‖ ≤ 2 * M * h ^ (min α 2) := by
  obtain ⟨_, hcd, hbd, hhol⟩ := hB
  have hk : ∀ k ≤ ⌊α⌋₊, ∀ y : ℝ, ‖iteratedDeriv k f y‖ ≤ M := hbd
  rcases Nat.lt_or_ge ⌊α⌋₊ 1 with h0 | h1
  · -- n = 0
    have hn : ⌊α⌋₊ = 0 := by omega
    have hα1 : α < 1 := by
      have := (Nat.floor_eq_zero).mp hn
      exact this
    have hfr : 0 < α - (⌊α⌋₊ : ℕ) := by rw [hn]; simpa using hα
    have hH := hhol hfr
    rw [hn] at hH
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at hH
    have hmin : min α 2 = α := min_eq_left (by linarith)
    rw [hmin]
    have a1 := hH (x + h + h) (x + h)
    have a2 := hH (x + h) x
    rw [show x + h + h - (x + h) = h by ring, abs_of_pos hh] at a1
    rw [show x + h - x = h by ring, abs_of_pos hh] at a2
    unfold secondDiff
    calc _ ≤ ‖f (x + h + h) - f (x + h)‖ + ‖f (x + h) - f x‖ := norm_sub_le _ _
      _ ≤ 2 * M * h ^ α := by linarith
  · rcases Nat.lt_or_ge ⌊α⌋₊ 2 with h2 | h2
    · have hn : ⌊α⌋₊ = 1 := by omega
      have hf1 : ContDiff ℝ 1 f := by
        have := hcd
        rw [hn] at this
        exact_mod_cast this
      have hdf : Differentiable ℝ f := hf1.differentiable (by norm_num)
      have hbd1 : ∀ y : ℝ, ‖deriv f y‖ ≤ M := by
        intro y
        have := hk 1 (by omega) y
        rwa [iteratedDeriv_one] at this
      have hα1 : 1 ≤ α := by
        have := Nat.floor_le hα.le
        rw [hn] at this
        exact_mod_cast this
      have hα2 : α < 2 := by
        have := Nat.lt_floor_add_one α
        rw [hn] at this
        push_cast at this
        linarith
      have hmin : min α 2 = α := min_eq_left hα2.le
      rw [hmin]
      by_cases hfr : 0 < α - (⌊α⌋₊ : ℕ)
      · have hH := hhol hfr
        rw [hn] at hH
        simp only [iteratedDeriv_one, Nat.cast_one] at hH
        have := D1 f hdf (M * h ^ (α - 1)) h x hh.le (by
          intro s
          have := hH (x + h + s) (x + s)
          rwa [show x + h + s - (x + s) = h by ring, abs_of_pos hh] at this)
        have e : h ^ (α - 1) * h = h ^ α := by
          rw [← Real.rpow_add_one hh.ne']
          ring_nf
        calc _ ≤ M * h ^ (α - 1) * h := this
          _ = M * h ^ α := by rw [mul_assoc, e]
          _ ≤ 2 * M * h ^ α := by
            have : 0 ≤ M * h ^ α := by positivity
            nlinarith
      · have hα1' : α = 1 := by
          rw [hn] at hfr
          push Not at hfr
          simp at hfr
          linarith
        subst hα1'
        have mv : ∀ u v : ℝ, ‖f u - f v‖ ≤ M * |u - v| := by
          intro u v
          have := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Set.univ) (C := M)
            (x := v) (y := u) (fun y _ => hdf y) (fun y _ => hbd1 y) convex_univ
            (Set.mem_univ _) (Set.mem_univ _)
          simpa [Real.norm_eq_abs] using this
        have a1 := mv (x + h + h) (x + h)
        have a2 := mv (x + h) x
        rw [show x + h + h - (x + h) = h by ring, abs_of_pos hh] at a1
        rw [show x + h - x = h by ring, abs_of_pos hh] at a2
        unfold secondDiff
        rw [Real.rpow_one]
        calc _ ≤ ‖f (x + h + h) - f (x + h)‖ + ‖f (x + h) - f x‖ := norm_sub_le _ _
          _ ≤ 2 * M * h := by linarith
    · have hα2 : 2 ≤ α := by
        have := Nat.floor_le hα.le
        have h3 : (2 : ℝ) ≤ (⌊α⌋₊ : ℝ) := by exact_mod_cast h2
        linarith
      have hmin : min α 2 = 2 := min_eq_right hα2
      rw [hmin]
      have hf2 : ContDiff ℝ 2 f := by
        refine hcd.of_le ?_
        exact_mod_cast h2
      have hdf : Differentiable ℝ f := hf2.differentiable (by norm_num)
      have hdd : Differentiable ℝ (deriv f) := by
        have := hf2.differentiable_iteratedDeriv 1 (by norm_num)
        rwa [iteratedDeriv_one] at this
      have hb2 : ∀ y : ℝ, ‖deriv (deriv f) y‖ ≤ M := by
        intro y
        have := hk 2 h2 y
        rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
      have mv : ∀ u v : ℝ, ‖deriv f u - deriv f v‖ ≤ M * |u - v| := by
        intro u v
        have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv f) (s := Set.univ) (C := M)
          (x := v) (y := u) (fun y _ => hdd y) (fun y _ => hb2 y) convex_univ
          (Set.mem_univ _) (Set.mem_univ _)
        simpa [Real.norm_eq_abs] using this
      have := D1 f hdf (M * h) h x hh.le (by
        intro s
        have := mv (x + h + s) (x + s)
        rwa [show x + h + s - (x + s) = h by ring, abs_of_pos hh] at this)
      calc _ ≤ M * h * h := this
        _ = M * h ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
        _ ≤ 2 * M * h ^ (2 : ℝ) := by
          have : 0 ≤ M * h ^ (2 : ℝ) := by positivity
          nlinarith

lemma partA' (p α : ℝ) (hp : 1 ≤ p) (hα : 1 / p < α) :
    ∃ C > (0 : ℝ), ∀ (f : ℝ → ℂ) (M : ℝ), 0 ≤ M → HolderBound α f M →
        besovEnergy p f ≤ ENNReal.ofReal ((C * M) ^ p) := by
  have hp0 : 0 < p := by linarith
  have hα0 : 0 < α := lt_trans (by positivity) hα
  have hαp : 1 < α * p := by
    have := (div_lt_iff₀ hp0).mp hα
    linarith
  set β : ℝ := min α 2 with hβ
  have hβp : 1 < β * p := by
    rw [hβ]
    rcases min_choice α 2 with h | h
    · rw [h]; exact hαp
    · rw [h]; linarith
  have hβ0 : 0 < β := lt_min hα0 (by norm_num)
  have hint : IntegrableOn (fun h : ℝ => h ^ (β * p - 2)) (Ioo (0 : ℝ) 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (r := β * p - 2) (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp this
  set I : ENNReal := ∫⁻ h in Ioo (0 : ℝ) 1, ENNReal.ofReal (h ^ (β * p - 2)) with hI
  have hIfin : I ≠ ⊤ := by
    have := hint.hasFiniteIntegral
    unfold HasFiniteIntegral at this
    have e : ∫⁻ h in Ioo (0 : ℝ) 1, ‖h ^ (β * p - 2)‖ₑ = I := by
      rw [hI]
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro h hh
      beta_reduce
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg hh.1.le _)]
    rw [e] at this
    exact this.ne
  set Ir : ℝ := I.toReal with hIr
  have hIr0 : 0 ≤ Ir := ENNReal.toReal_nonneg
  have hIeq : I = ENNReal.ofReal Ir := (ENNReal.ofReal_toReal hIfin).symm
  set C : ℝ := 1 + 2 ^ p * Ir with hC
  have hC1 : 1 ≤ C := by
    have : 0 ≤ (2 : ℝ) ^ p * Ir := by positivity
    linarith
  refine ⟨C, by linarith, ?_⟩
  intro f M hM hB
  have hbd := hB.2.2.1
  have hCp : C ≤ C ^ p := Real.self_le_rpow_of_one_le hC1 hp
  have hCM : (C * M) ^ p = C ^ p * M ^ p := Real.mul_rpow (by linarith) hM
  unfold besovEnergy
  have t1 : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖f x‖ ^ p) ≤ ENNReal.ofReal (M ^ p) := by
    calc _ ≤ ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (M ^ p) := by
          apply lintegral_mono
          intro x
          apply ENNReal.ofReal_le_ofReal
          apply Real.rpow_le_rpow (norm_nonneg _) _ hp0.le
          have := hbd 0 (Nat.zero_le _) x
          rwa [iteratedDeriv_zero] at this
      _ = _ := by simp
  have key : ∀ h ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (h⁻¹ ^ 2) *
      ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖secondDiff f h x‖ ^ p) ≤
      ENNReal.ofReal (2 ^ p * M ^ p) * ENNReal.ofReal (h ^ (β * p - 2)) := by
    intro h hh
    have hh0 : 0 < h := hh.1
    have s1 : ∀ x, ENNReal.ofReal (‖secondDiff f h x‖ ^ p) ≤
        ENNReal.ofReal ((2 * M * h ^ β) ^ p) := by
      intro x
      apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_rpow (norm_nonneg _) (sd_bound α hα0 f M hM hB h x hh0) hp0.le
    have s2 : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖secondDiff f h x‖ ^ p) ≤
        ENNReal.ofReal ((2 * M * h ^ β) ^ p) := by
      calc _ ≤ ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal ((2 * M * h ^ β) ^ p) :=
            lintegral_mono s1
        _ = _ := by simp
    have s3 : ENNReal.ofReal (h⁻¹ ^ 2) * ENNReal.ofReal ((2 * M * h ^ β) ^ p) =
        ENNReal.ofReal (2 ^ p * M ^ p) * ENNReal.ofReal (h ^ (β * p - 2)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
        (by positivity), ← Real.rpow_mul hh0.le, Real.rpow_sub hh0, Real.rpow_two, inv_pow]
      field_simp
    calc _ ≤ ENNReal.ofReal (h⁻¹ ^ 2) * ENNReal.ofReal ((2 * M * h ^ β) ^ p) :=
          mul_le_mul_right s2 _
      _ = _ := s3
  have t2 : ∫⁻ h in Ioo (0 : ℝ) 1, ENNReal.ofReal (h⁻¹ ^ 2) *
      ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖secondDiff f h x‖ ^ p) ≤
      ENNReal.ofReal (2 ^ p * M ^ p * Ir) := by
    calc _ ≤ ∫⁻ h in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (2 ^ p * M ^ p) * ENNReal.ofReal (h ^ (β * p - 2)) :=
          setLIntegral_mono' measurableSet_Ioo key
      _ = ENNReal.ofReal (2 ^ p * M ^ p) * I := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = _ := by
          rw [hIeq, ← ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ ENNReal.ofReal (M ^ p) + ENNReal.ofReal (2 ^ p * M ^ p * Ir) := add_le_add t1 t2
    _ = ENNReal.ofReal (M ^ p + 2 ^ p * M ^ p * Ir) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ _ := by
        rw [hCM]
        apply ENNReal.ofReal_le_ofReal
        have hMp : 0 ≤ M ^ p := by positivity
        have : M ^ p + 2 ^ p * M ^ p * Ir = C * M ^ p := by rw [hC]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hCp hMp

lemma E_neg_conj (m : ℤ) (x : ℝ) : E (-m) x = (starRingEnd ℂ) (E m x) := by
  unfold E
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

lemma integral_E_gen (m : ℤ) : ∫ x in (0 : ℝ)..1, E m x = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [E_zero]
  · rw [if_neg hm]
    exact integral_E m hm

/-- the lacunary exponential sum -/
noncomputable def GG (N : ℕ) (x : ℝ) : ℂ := ∑ j ∈ Finset.range N, E ((2 : ℤ) ^ j) x

lemma GG_continuous (N : ℕ) : Continuous (GG N) := by
  unfold GG
  exact continuous_finsetSum _ (fun j _ => E_continuous _)

lemma cast_sq_norm (z : ℂ) : (((‖z‖ ^ 2 : ℝ)) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.sq_norm, Complex.mul_conj]

lemma GG_sq (N : ℕ) (x : ℝ) :
    (((‖GG N x‖ ^ 2 : ℝ)) : ℂ) = ∑ q ∈ Finset.range N ×ˢ Finset.range N,
      E ((2 : ℤ) ^ q.1 + -((2 : ℤ) ^ q.2)) x := by
  rw [cast_sq_norm]
  unfold GG
  rw [map_sum, Finset.sum_mul_sum, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← E_neg_conj, E_mul]

lemma GG_four (N : ℕ) (x : ℝ) :
    (((‖GG N x‖ ^ 4 : ℝ)) : ℂ) = ∑ s ∈ Finset.range N ×ˢ Finset.range N,
      ∑ t ∈ Finset.range N ×ˢ Finset.range N,
        E ((2 : ℤ) ^ s.1 + (2 : ℤ) ^ s.2 + -((2 : ℤ) ^ t.1 + (2 : ℤ) ^ t.2)) x := by
  have h4 : ((‖GG N x‖ ^ 4 : ℝ) : ℂ) =
      (GG N x * GG N x) * ((starRingEnd ℂ) (GG N x) * (starRingEnd ℂ) (GG N x)) := by
    have : ‖GG N x‖ ^ 4 = (‖GG N x‖ ^ 2) * (‖GG N x‖ ^ 2) := by ring
    rw [this, Complex.ofReal_mul, cast_sq_norm]
    ring
  rw [h4]
  have e1 : GG N x * GG N x = ∑ s ∈ Finset.range N ×ˢ Finset.range N,
      E ((2 : ℤ) ^ s.1 + (2 : ℤ) ^ s.2) x := by
    unfold GG
    rw [Finset.sum_mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [E_mul]
  have e2 : (starRingEnd ℂ) (GG N x) * (starRingEnd ℂ) (GG N x) =
      ∑ t ∈ Finset.range N ×ˢ Finset.range N, E (-((2 : ℤ) ^ t.1 + (2 : ℤ) ^ t.2)) x := by
    rw [← map_mul, e1, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← E_neg_conj]
  rw [e1, e2, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [E_mul]

lemma GG_L2 (N : ℕ) : ∫ x in (0 : ℝ)..1, ‖GG N x‖ ^ 2 = N := by
  have h : (((∫ x in (0 : ℝ)..1, ‖GG N x‖ ^ 2 : ℝ)) : ℂ) = (N : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [GG_sq]
    rw [intervalIntegral.integral_finsetSum]
    · have : ∀ q ∈ Finset.range N ×ˢ Finset.range N,
          ∫ x in (0 : ℝ)..1, E ((2 : ℤ) ^ q.1 + -((2 : ℤ) ^ q.2)) x =
            if q.1 = q.2 then 1 else 0 := by
        intro q _
        rw [integral_E_gen]
        by_cases hq : q.1 = q.2
        · simp [hq]
        · rw [if_neg hq, if_neg]
          intro hcon
          have : (2 : ℤ) ^ q.1 = 2 ^ q.2 := by linarith
          exact hq (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this))
      rw [Finset.sum_congr rfl this]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      have hd : (Finset.filter (fun x : ℕ × ℕ => x.1 = x.2)
          (Finset.range N ×ˢ Finset.range N)).card = N := by
        have := Finset.diag_card (Finset.range N)
        rw [Finset.card_range] at this
        convert this using 2
        ext ⟨a, b⟩
        simp
        omega
      rw [hd]
      simp
    · intro q _
      exact (E_continuous _).intervalIntegrable _ _
  exact_mod_cast h

lemma pow2_aux (a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d) (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) :
    a = c ∧ b = d := by
  have hbd : b = d := by
    rcases lt_trichotomy b d with h1 | h1 | h1
    · exfalso
      have e1 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
      have e2 : 2 * 2 ^ b ≤ 2 ^ d := by
        calc 2 * 2 ^ b = 2 ^ (b + 1) := by ring
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) h1
      have e3 : 0 < 2 ^ c := by positivity
      linarith
    · exact h1
    · exfalso
      have e1 : 2 ^ c ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hcd
      have e2 : 2 * 2 ^ d ≤ 2 ^ b := by
        calc 2 * 2 ^ d = 2 ^ (d + 1) := by ring
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h1
      have e3 : 0 < 2 ^ a := by positivity
      linarith
  subst hbd
  refine ⟨?_, rfl⟩
  have : 2 ^ a = 2 ^ c := by linarith
  exact Nat.pow_right_injective (le_refl 2) this

lemma pow2_sum (a b c d : ℕ) (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total c d with h2 | h2
  · left; exact pow2_aux a b c d h1 h2 h
  · right
    have := pow2_aux a b d c h1 h2 (by rw [h]; ring)
    exact this
  · right
    have := pow2_aux b a c d h1 h2 (by rw [← h]; ring)
    exact ⟨this.2, this.1⟩
  · left
    have := pow2_aux b a d c h1 h2 (by rw [add_comm, h, add_comm])
    exact ⟨this.2, this.1⟩

lemma GG_L4 (N : ℕ) : ∫ x in (0 : ℝ)..1, ‖GG N x‖ ^ 4 ≤ 2 * (N : ℝ) ^ 2 := by
  have h : (((∫ x in (0 : ℝ)..1, ‖GG N x‖ ^ 4 : ℝ)) : ℂ) =
      ((∑ s ∈ Finset.range N ×ˢ Finset.range N, ∑ t ∈ Finset.range N ×ˢ Finset.range N,
        (if (2 : ℕ) ^ s.1 + 2 ^ s.2 = 2 ^ t.1 + 2 ^ t.2 then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [GG_four]
    rw [intervalIntegral.integral_finsetSum]
    · push_cast
      apply Finset.sum_congr rfl
      intro s _
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro t _
        rw [integral_E_gen]
        have : ((2 : ℤ) ^ s.1 + (2 : ℤ) ^ s.2 + -((2 : ℤ) ^ t.1 + (2 : ℤ) ^ t.2) = 0) ↔
            (2 : ℕ) ^ s.1 + 2 ^ s.2 = 2 ^ t.1 + 2 ^ t.2 := by
          constructor
          · intro h
            have : ((2 : ℤ) ^ s.1 + (2 : ℤ) ^ s.2) = (2 : ℤ) ^ t.1 + (2 : ℤ) ^ t.2 := by linarith
            exact_mod_cast this
          · intro h
            have : ((2 : ℤ) ^ s.1 + (2 : ℤ) ^ s.2) = (2 : ℤ) ^ t.1 + (2 : ℤ) ^ t.2 := by
              exact_mod_cast h
            linarith
        by_cases hc : (2 : ℕ) ^ s.1 + 2 ^ s.2 = 2 ^ t.1 + 2 ^ t.2
        · rw [if_pos (this.mpr hc), if_pos hc]
          simp
        · rw [if_neg (fun h' => hc (this.mp h')), if_neg hc]
          simp
      · intro t _
        exact (E_continuous _).intervalIntegrable _ _
    · intro s _
      apply Continuous.intervalIntegrable
      exact continuous_finsetSum _ (fun t _ => E_continuous _)
  have h2 : ∫ x in (0 : ℝ)..1, ‖GG N x‖ ^ 4 = ∑ s ∈ Finset.range N ×ˢ Finset.range N,
      ∑ t ∈ Finset.range N ×ˢ Finset.range N,
        (if (2 : ℕ) ^ s.1 + 2 ^ s.2 = 2 ^ t.1 + 2 ^ t.2 then (1 : ℝ) else 0) := by
    exact_mod_cast h
  rw [h2]
  have hs : ∀ s ∈ Finset.range N ×ˢ Finset.range N,
      ∑ t ∈ Finset.range N ×ˢ Finset.range N,
        (if (2 : ℕ) ^ s.1 + 2 ^ s.2 = 2 ^ t.1 + 2 ^ t.2 then (1 : ℝ) else 0) ≤ 2 := by
    intro s _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : Finset.filter (fun t : ℕ × ℕ => (2 : ℕ) ^ s.1 + 2 ^ s.2 = 2 ^ t.1 + 2 ^ t.2)
        (Finset.range N ×ˢ Finset.range N) ⊆ {(s.1, s.2), (s.2, s.1)} := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rcases pow2_sum _ _ _ _ ht.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [Prod.ext_iff, h1.symm, h2.symm]
      · simp [Prod.ext_iff, h1.symm, h2.symm]
    have := Finset.card_le_card hsub
    have h3 : ({(s.1, s.2), (s.2, s.1)} : Finset (ℕ × ℕ)).card ≤ 2 := Finset.card_le_two
    exact_mod_cast this.trans h3
  calc _ ≤ ∑ s ∈ Finset.range N ×ˢ Finset.range N, (2 : ℝ) := Finset.sum_le_sum hs
    _ = 2 * (N : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

lemma GG_L1 (N : ℕ) : Real.sqrt N / 4 ≤ ∫ x in (0 : ℝ)..1, ‖GG N x‖ := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_div]
    apply intervalIntegral.integral_nonneg (by norm_num) (fun x _ => norm_nonneg _)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set s : ℝ := 2 * Real.sqrt N with hs
  have hs0 : 0 < s := by positivity
  have hss : s ^ 2 = 4 * N := by
    rw [hs, mul_pow, Real.sq_sqrt hNr.le]; ring
  have pt : ∀ x : ℝ, ‖GG N x‖ ^ 2 ≤ s * ‖GG N x‖ + ‖GG N x‖ ^ 4 / s ^ 2 := by
    intro x
    set t := ‖GG N x‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    rw [← sub_nonneg]
    have : s * t + t ^ 4 / s ^ 2 - t ^ 2 = (s ^ 3 * t + t ^ 4 - t ^ 2 * s ^ 2) / s ^ 2 := by
      field_simp
    rw [this]
    apply div_nonneg _ (by positivity)
    rcases le_total t s with h | h
    · nlinarith [mul_nonneg (mul_nonneg ht0 hs0.le) (mul_nonneg hs0.le (sub_nonneg.mpr h)),
        pow_nonneg ht0 4, mul_nonneg ht0 hs0.le]
    · nlinarith [mul_nonneg (pow_nonneg ht0 2) (mul_nonneg (sub_nonneg.mpr h) (add_nonneg ht0 hs0.le)),
        pow_nonneg hs0.le 3, mul_nonneg ht0 (pow_nonneg hs0.le 3)]
  have hc1 : Continuous fun x => ‖GG N x‖ := (GG_continuous N).norm
  have hI : ∀ k : ℕ, IntervalIntegrable (fun x => ‖GG N x‖ ^ k) volume 0 1 := fun k =>
    (hc1.pow k).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono (a := (0 : ℝ)) (b := 1) (by norm_num)
    (hI 2) (((hc1.intervalIntegrable 0 1).const_mul s).add ((hI 4).div_const (s ^ 2))) pt
  rw [intervalIntegral.integral_add ((hc1.intervalIntegrable 0 1).const_mul s)
    ((hI 4).div_const (s ^ 2)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, GG_L2] at hmono
  have h4 := GG_L4 N
  have h5 : (∫ x in (0 : ℝ)..1, ‖GG N x‖ ^ 4) / s ^ 2 ≤ N / 2 := by
    rw [div_le_iff₀ (by positivity), hss]
    nlinarith
  have h6 : (N : ℝ) / 2 ≤ s * ∫ x in (0 : ℝ)..1, ‖GG N x‖ := by linarith
  have h7 : Real.sqrt N / 4 ≤ ∫ x in (0 : ℝ)..1, ‖GG N x‖ := by
    have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
    have hN2 : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hNr.le).symm
    rw [hs] at h6
    by_contra hlt
    push Not at hlt
    nlinarith
  exact h7

lemma GG_periodic (N : ℕ) : Function.Periodic (GG N) 1 := by
  intro x
  unfold GG
  apply Finset.sum_congr rfl
  intro j _
  rw [E_add, E_one, mul_one]

/-- smooth bounded modification of the exponential sum -/
noncomputable def gF (N : ℕ) (x : ℝ) : ℂ :=
  ((1 / Real.sqrt (‖GG N x‖ ^ 2 + 1) : ℝ) : ℂ) * GG N x

lemma gF_continuous (N : ℕ) : Continuous (gF N) := by
  unfold gF
  have h1 : Continuous fun x => Real.sqrt (‖GG N x‖ ^ 2 + 1) :=
    ((GG_continuous N).norm.pow 2 |>.add continuous_const).sqrt
  have h2 : ∀ x, Real.sqrt (‖GG N x‖ ^ 2 + 1) ≠ 0 := fun x =>
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3 : Continuous fun x => (1 / Real.sqrt (‖GG N x‖ ^ 2 + 1) : ℝ) :=
    continuous_const.div h1 h2
  exact (Complex.continuous_ofReal.comp h3).mul (GG_continuous N)

lemma gF_periodic (N : ℕ) : Function.Periodic (gF N) 1 := by
  intro x
  unfold gF
  rw [GG_periodic N x]

lemma gF_norm (N : ℕ) (x : ℝ) : ‖gF N x‖ ≤ 1 := by
  unfold gF
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hr : 0 < Real.sqrt (‖GG N x‖ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_of_pos (by positivity)]
  have : ‖GG N x‖ ≤ Real.sqrt (‖GG N x‖ ^ 2 + 1) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  rw [one_div, inv_mul_le_iff₀ hr]
  linarith

lemma pt_bound (t : ℝ) (ht : 0 ≤ t) : t - 1 ≤ t ^ 2 / Real.sqrt (t ^ 2 + 1) := by
  have hr : 0 < Real.sqrt (t ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have h1 : Real.sqrt (t ^ 2 + 1) ≤ t + 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith
  rw [le_div_iff₀ hr]
  nlinarith

lemma gF_sum (N : ℕ) : Real.sqrt N / 4 - 1 ≤
    ‖∑ j ∈ Finset.range N, cf (gF N) ((2 : ℤ) ^ j)‖ := by
  have e : ∑ j ∈ Finset.range N, cf (gF N) ((2 : ℤ) ^ j) =
      (((∫ x in (0 : ℝ)..1, ‖GG N x‖ ^ 2 / Real.sqrt (‖GG N x‖ ^ 2 + 1)) : ℝ) : ℂ) := by
    unfold cf
    rw [← intervalIntegral.integral_finsetSum]
    · rw [← intervalIntegral.integral_ofReal]
      apply intervalIntegral.integral_congr
      intro x _
      simp only
      rw [← Finset.mul_sum]
      have : ∑ j ∈ Finset.range N, E (-((2 : ℤ) ^ j)) x = (starRingEnd ℂ) (GG N x) := by
        unfold GG
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [E_neg_conj]
      rw [this]
      unfold gF
      rw [mul_assoc, ← cast_sq_norm]
      push_cast
      ring
    · intro j _
      exact ((gF_continuous N).mul (E_continuous _)).intervalIntegrable _ _
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  have hL1 := GG_L1 N
  have hc : Continuous fun x => ‖GG N x‖ := (GG_continuous N).norm
  have hc2 : Continuous fun x => ‖GG N x‖ ^ 2 / Real.sqrt (‖GG N x‖ ^ 2 + 1) :=
    ((hc.pow 2).div (((hc.pow 2).add continuous_const).sqrt)
      (fun x => (Real.sqrt_pos.mpr (by positivity)).ne'))
  have hmono : ∫ x in (0 : ℝ)..1, (‖GG N x‖ - 1) ≤
      ∫ x in (0 : ℝ)..1, ‖GG N x‖ ^ 2 / Real.sqrt (‖GG N x‖ ^ 2 + 1) := by
    apply intervalIntegral.integral_mono (by norm_num) ((hc.sub continuous_const).intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _)
    intro x
    exact pt_bound _ (norm_nonneg _)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const] at hmono
  simp only [intervalIntegral.integral_const] at hmono
  simp at hmono
  have : 0 ≤ ∫ x in (0 : ℝ)..1, ‖GG N x‖ ^ 2 / Real.sqrt (‖GG N x‖ ^ 2 + 1) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x _
    positivity
  rw [abs_of_nonneg this]
  linarith

lemma E_hasDerivAt (m : ℤ) (x : ℝ) :
    HasDerivAt (E m) ((Complex.I * (2 * Real.pi * m : ℝ)) * E m x) x := by
  have h1 : HasDerivAt (fun y : ℝ => (2 * Real.pi * m * y : ℝ)) (2 * Real.pi * m * 1) x :=
    (hasDerivAt_id x).const_mul (2 * Real.pi * m)
  have h2 := h1.ofReal_comp
  have h3 := (h2.const_mul Complex.I).cexp
  unfold E
  convert h3 using 1
  push_cast
  ring

lemma construct (g : ℝ → ℂ) (hg : Continuous g) (hper : Function.Periodic g 1)
    (hb : ∀ x, ‖g x‖ ≤ 1) :
    ∃ f : ℝ → ℂ, HolderBound 1 f 2 ∧ Continuous f ∧ Function.Periodic f 1 ∧
      ∀ m : ℤ, m ≠ 0 → cf g m = (Complex.I * (2 * Real.pi * m : ℝ)) * cf f m := by
  set m0 : ℂ := ∫ t in (0 : ℝ)..1, g t with hm0
  have hm0b : ‖m0‖ ≤ 1 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
      (f := g) (fun x _ => hb x)
    simpa using this
  set F' : ℝ → ℂ := fun t => g t - m0 with hF'
  have hF'c : Continuous F' := hg.sub continuous_const
  have hF'b : ∀ t, ‖F' t‖ ≤ 2 := by
    intro t
    calc ‖F' t‖ ≤ ‖g t‖ + ‖m0‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith [hb t]
  set f : ℝ → ℂ := fun x => ∫ t in (0 : ℝ)..x, F' t with hf
  have hder : ∀ x, HasDerivAt f (F' x) x := fun x => (hF'c.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hderiv : deriv f = F' := funext fun x => (hder x).deriv
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
  have hF'per : Function.Periodic F' 1 := fun x => by simp only [hF']; rw [hper x]
  have hfper : Function.Periodic f 1 := by
    intro x
    have h1 : ∫ t in (0 : ℝ)..(x + 1), F' t = (∫ t in (0 : ℝ)..x, F' t) + ∫ t in x..(x + 1), F' t :=
      (intervalIntegral.integral_add_adjacent_intervals (hF'c.intervalIntegrable _ _)
        (hF'c.intervalIntegrable _ _)).symm
    have h2 : ∫ t in x..(x + 1), F' t = ∫ t in (0 : ℝ)..(0 + 1), F' t :=
      hF'per.intervalIntegral_add_eq x 0
    have h3 : ∫ t in (0 : ℝ)..(0 + 1), F' t = 0 := by
      rw [zero_add]
      simp only [hF']
      rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) intervalIntegrable_const]
      simp [hm0]
    show ∫ t in (0 : ℝ)..(x + 1), F' t = ∫ t in (0 : ℝ)..x, F' t
    rw [h1, h2, h3, add_zero]
  have hfb : ∀ x, ‖f x‖ ≤ 2 := by
    intro x
    have e : f x = f (Int.fract x) := by
      have := hfper.sub_int_mul_eq (x := x) ⌊x⌋
      rw [mul_one] at this
      rw [← this, Int.self_sub_floor]
    rw [e]
    have h0 := Int.fract_nonneg x
    have h1 := Int.fract_lt_one x
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Int.fract x)
      (C := 2) (f := F') (fun t _ => hF'b t)
    simp only [hf]
    rw [sub_zero, abs_of_nonneg h0] at this
    linarith
  have hC1 : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x => (hder x).differentiableAt, by rw [hderiv]; exact hF'c⟩
  refine ⟨f, ?_, hfc, hfper, ?_⟩
  · unfold HolderBound
    rw [Nat.floor_one]
    refine ⟨hfper, ?_, ?_, ?_⟩
    · exact_mod_cast hC1
    · intro k hk x
      interval_cases k
      · rw [iteratedDeriv_zero]; exact hfb x
      · rw [iteratedDeriv_one, hderiv]; exact hF'b x
    · intro h
      simp at h
  · intro m hm
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y => f y * E (-m) y)
        (F' x * E (-m) x + f x * ((Complex.I * (2 * Real.pi * ((-m : ℤ) : ℝ) : ℝ)) * E (-m) x)) x := by
      intro x _
      exact (hder x).mul (E_hasDerivAt (-m) x)
    have hi : IntervalIntegrable (fun x => F' x * E (-m) x + f x *
        ((Complex.I * (2 * Real.pi * ((-m : ℤ) : ℝ) : ℝ)) * E (-m) x)) volume 0 1 := by
      apply Continuous.intervalIntegrable
      exact (hF'c.mul (E_continuous _)).add (hfc.mul (continuous_const.mul (E_continuous _)))
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    have hf0 : f 0 = 0 := by simp [hf]
    have hf1 : f 1 = 0 := by rw [← zero_add 1, hfper 0, hf0]
    simp only [hf0, hf1, zero_mul, sub_zero] at this
    have hsplit : ∫ y in (0 : ℝ)..1, (F' y * E (-m) y +
        f y * ((Complex.I * (2 * Real.pi * ((-m : ℤ) : ℝ) : ℝ)) * E (-m) y)) =
        (∫ y in (0 : ℝ)..1, F' y * E (-m) y) + ∫ y in (0 : ℝ)..1,
        f y * ((Complex.I * (2 * Real.pi * ((-m : ℤ) : ℝ) : ℝ)) * E (-m) y) :=
      intervalIntegral.integral_add ((hF'c.mul (E_continuous _)).intervalIntegrable _ _)
        ((hfc.mul (continuous_const.mul (E_continuous _))).intervalIntegrable _ _)
    rw [hsplit] at this
    have e1 : ∫ x in (0 : ℝ)..1, f x * ((Complex.I * (2 * Real.pi * ((-m : ℤ) : ℝ) : ℝ)) * E (-m) x) =
        (Complex.I * (2 * Real.pi * ((-m : ℤ) : ℝ) : ℝ)) * cf f m := by
      unfold cf
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      simp only
      ring
    have e2 : ∫ x in (0 : ℝ)..1, F' x * E (-m) x = cf g m := by
      unfold cf
      simp only [hF', sub_mul]
      have hs : ∫ x in (0 : ℝ)..1, (g x * E (-m) x - m0 * E (-m) x) =
          (∫ x in (0 : ℝ)..1, g x * E (-m) x) - ∫ x in (0 : ℝ)..1, m0 * E (-m) x :=
        intervalIntegral.integral_sub ((hg.mul (E_continuous _)).intervalIntegrable _ _)
          ((continuous_const.mul (E_continuous _)).intervalIntegrable _ _)
      rw [hs, intervalIntegral.integral_const_mul, integral_E (-m) (by simpa using hm), mul_zero,
        sub_zero]
    rw [e1, e2] at this
    push_cast at this ⊢
    have h5 : cf g m + Complex.I * (2 * Real.pi * -(m : ℂ)) * cf f m = 0 := by
      simpa using this
    linear_combination h5

lemma failC : ¬ ∃ C > (0 : ℝ), ∀ (f : ℝ → ℂ) (M : ℝ), 0 ≤ M → HolderBound 1 f M →
    besovEnergy 1 f ≤ ENNReal.ofReal ((C * M) ^ (1 : ℝ)) := by
  rintro ⟨C, hC0, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((4 * (2 * C * Real.pi + 1)) ^ 2)
  obtain ⟨f, hHB, hfc, hfper, hrel⟩ := construct (gF n) (gF_continuous n) (gF_periodic n) (gF_norm n)
  have h1 := hC f 2 (by norm_num) hHB
  have h2 := energy_lower 1 le_rfl f hfper hfc n
  have hterm : ∀ j : ℕ, (2 * ‖cf f ((2 : ℤ) ^ j)‖) ^ (1 : ℝ) * (2 : ℝ) ^ j =
      ‖cf (gF n) ((2 : ℤ) ^ j)‖ / Real.pi := by
    intro j
    have hr := hrel ((2 : ℤ) ^ j) (by positivity)
    have hn' : ‖cf (gF n) ((2 : ℤ) ^ j)‖ = 2 * Real.pi * (2 : ℝ) ^ j * ‖cf f ((2 : ℤ) ^ j)‖ := by
      rw [hr, norm_mul, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      congr 1
      push_cast
      rw [abs_of_pos (by positivity)]
    rw [Real.rpow_one, hn']
    field_simp
  have h3 : ENNReal.ofReal (∑ j ∈ Finset.range n, ‖cf (gF n) ((2 : ℤ) ^ j)‖ / Real.pi) ≤
      ENNReal.ofReal ((C * 2) ^ (1 : ℝ)) := by
    refine le_trans ?_ (h2.trans h1)
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    rw [hterm]
  rw [Real.rpow_one] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
  rw [← Finset.sum_div] at h4
  have h5 := gF_sum n
  have h6 : ‖∑ j ∈ Finset.range n, cf (gF n) ((2 : ℤ) ^ j)‖ ≤
      ∑ j ∈ Finset.range n, ‖cf (gF n) ((2 : ℤ) ^ j)‖ := norm_sum_le _ _
  have h7 : Real.sqrt n / 4 - 1 ≤ C * 2 * Real.pi := by
    have := (div_le_iff₀ Real.pi_pos).mp h4
    linarith
  have h8 : 4 * (2 * C * Real.pi + 1) < Real.sqrt n := by
    apply Real.lt_sqrt_of_sq_lt hn
  linarith
theorem OMA.solution : type_of% @OMA.S_mo_254149.main := by
  intro p α hp hα0
  constructor
  · rintro ⟨C, hC0, hC⟩
    by_contra hne
    push Not at hne
    have hp0 : 0 < p := by linarith
    have hαp : α * p ≤ 1 := by
      have := (le_div_iff₀ hp0).mp hne
      linarith
    by_cases hα1 : α < 1
    · exact failAB p α hp hα0 hα1 hαp ⟨C, hC0, hC⟩
    · push Not at hα1
      have hp1 : p ≤ 1 := by nlinarith
      obtain rfl : p = 1 := le_antisymm hp1 hp
      obtain rfl : α = 1 := le_antisymm (by linarith) hα1
      exact failC ⟨C, hC0, hC⟩
  · intro h
    exact partA' p α hp h
