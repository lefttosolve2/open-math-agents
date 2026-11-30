import OMAStatements.S_mo_34529

-- Problem: Inequality concerning absolute value of a polynomial (mathoverflow.net/questions/34529)
-- Upstream: statements/mo-34529.lean (declaration OMA.S_mo_34529.main)
-- Proof: reduce |f(r e^(ix))|^2 >= |f(r)|^2 to a real trigonometric inequality
--   cos x + a cos(wx) - b cos((w-1)x) - (1 + a - b) <= 0,
-- then follow the MathOverflow answer: three cases on cos x and cos(wx), the last by monotonicity.

open Real

namespace OMA.P_mo_34529

lemma cs_bound (X Y M u v : ℝ) (hM : 0 ≤ M) (huv : u ^ 2 + v ^ 2 = 1)
    (h : X ^ 2 + Y ^ 2 ≤ M ^ 2) : X * u + Y * v ≤ M := by
  have h1 : (X * u + Y * v) ^ 2 ≤ M ^ 2 := by nlinarith [sq_nonneg (X * v - Y * u)]
  by_contra hc
  push Not at hc
  nlinarith

/-- Case 3: small `x`, by monotonicity. -/
lemma small_case (a b W y : ℝ) (hW : 2 ≤ W) (hb0 : 0 < b) (hab : b < a)
    (hy0 : 0 ≤ y) (hWy : W * y ≤ π / 2) :
    cos y + a * cos (W * y) - b * cos ((W - 1) * y) - (1 + a - b) ≤ 0 := by
  set F : ℝ → ℝ := fun z => cos z + a * cos (W * z) - b * cos ((W - 1) * z) - (1 + a - b)
    with hF
  have hd : ∀ z, HasDerivAt F (-sin z - a * (W * sin (W * z)) + b * ((W - 1) * sin ((W - 1) * z))) z := by
    intro z
    have h1 := (hasDerivAt_id' z).cos
    have h2 := (((hasDerivAt_id' z).const_mul W).cos).const_mul a
    have h3 := (((hasDerivAt_id' z).const_mul (W - 1)).cos).const_mul b
    have := ((h1.add h2).sub h3).sub_const (1 + a - b)
    exact this.congr_deriv (by ring)
  have hanti : AntitoneOn F (Set.Icc 0 y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 y)
    · exact (fun z _ => (hd z).continuousAt.continuousWithinAt)
    · exact (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    · intro z hz
      rw [interior_Icc] at hz
      obtain ⟨hz0, hzy⟩ := hz
      rw [(hd z).deriv]
      have hpi := Real.pi_pos
      have hWz : W * z ≤ π / 2 := le_trans (by nlinarith) hWy
      have hs0 : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi hz0.le (by nlinarith)
      have hsW : 0 ≤ sin (W * z) := sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by linarith)
      have hsle : sin ((W - 1) * z) ≤ sin (W * z) :=
        sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) hWz (by nlinarith)
      have h4 : b * (W - 1) * sin ((W - 1) * z) ≤ b * (W - 1) * sin (W * z) :=
        mul_le_mul_of_nonneg_left hsle (by nlinarith)
      have h5 : b * (W - 1) * sin (W * z) ≤ a * W * sin (W * z) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hsW
      nlinarith
  have h0 : F 0 = 0 := by simp [hF]
  have := hanti ⟨le_refl 0, hy0⟩ ⟨hy0, le_refl y⟩ hy0
  rw [h0] at this
  simpa [hF] using this

/-- The key real inequality on `[0, π]`. -/
lemma key_Icc (a b W y : ℝ) (hW : 2 ≤ W) (hab : b < a) (hb0 : 0 < b) (hb1 : b < 1)
    (ha1 : 1 ≤ a) (hK : cos (π / W) < 1 + 2 * a - 2 * b - 2 * a * b)
    (hy0 : 0 ≤ y) (hyπ : y ≤ π) :
    cos y + a * cos (W * y) - b * cos ((W - 1) * y) - (1 + a - b) ≤ 0 := by
  have hpi := Real.pi_pos
  have hcs : cos ((W - 1) * y) = cos (W * y) * cos y + sin (W * y) * sin y := by
    rw [show (W - 1) * y = W * y - y by ring, cos_sub]
  have hpy := sin_sq_add_cos_sq y
  have hpW := sin_sq_add_cos_sq (W * y)
  have hc1 := cos_le_one y
  have hcW1 := cos_le_one (W * y)
  have hπW0 : 0 ≤ π / W := by positivity
  have hπW : π / W ≤ π / 2 := div_le_div_of_nonneg_left hpi.le (by norm_num) hW
  have hcosπW : 0 ≤ cos (π / W) := cos_nonneg_of_mem_Icc ⟨by linarith, hπW⟩
  rw [hcs]
  by_cases h1 : cos y ≤ 1 + 2 * a - 2 * b - 2 * a * b
  · -- case 1
    have := cs_bound (a - b * cos y) (-(b * sin y)) (1 + a - b - cos y) (cos (W * y)) (sin (W * y))
      (by linarith) (by linarith)
      (by
        have e : (1 + a - b - cos y) ^ 2 - ((a - b * cos y) ^ 2 + (-(b * sin y)) ^ 2)
            = (1 - cos y) * ((1 + 2 * a - 2 * b - 2 * a * b) - cos y) := by
          linear_combination (-b ^ 2) * hpy
        nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 h1)])
    nlinarith
  · push Not at h1
    have hyl : y < π / W := by
      by_contra hc
      push Not at hc
      have := cos_le_cos_of_nonneg_of_le_pi hπW0 hyπ hc
      linarith
    have hWy : W * y < π := by
      have := (lt_div_iff₀ (by linarith : (0:ℝ) < W)).1 hyl
      linarith
    by_cases h2 : a ^ 2 * cos (W * y) ≤ a ^ 2 + 2 * a - 2 * b - 2 * a * b
    · -- case 2
      have := cs_bound (1 - b * cos (W * y)) (-(b * sin (W * y))) (1 + a - b - a * cos (W * y))
        (cos y) (sin y) (by nlinarith) (by linarith)
        (by
          have e : (1 + a - b - a * cos (W * y)) ^ 2 - ((1 - b * cos (W * y)) ^ 2 + (-(b * sin (W * y))) ^ 2)
              = (1 - cos (W * y)) * ((a ^ 2 + 2 * a - 2 * b - 2 * a * b) - a ^ 2 * cos (W * y)) := by
            linear_combination (-b ^ 2) * hpW
          nlinarith [mul_nonneg (sub_nonneg.2 hcW1) (sub_nonneg.2 h2)])
      nlinarith
    · -- case 3
      push Not at h2
      have hcpos : 0 < cos (W * y) := by
        by_contra hc
        push Not at hc
        nlinarith
      have hWy2 : W * y ≤ π / 2 := by
        by_contra hc
        push Not at hc
        have := cos_nonpos_of_pi_div_two_le_of_le hc.le (by linarith)
        linarith
      have := small_case a b W y hW hb0 hab hy0 hWy2
      rw [hcs] at this
      exact this

lemma cos_pi_div_le (W : ℝ) (hW : 2 ≤ W) : cos (π / W) ≤ 1 - 2 / W ^ 2 := by
  have hpi := Real.pi_pos
  have hW0 : 0 < W := by linarith
  have h0 : 0 ≤ π / (2 * W) := by positivity
  have h1 : π / (2 * W) ≤ π / 2 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
  have hs := mul_le_sin h0 h1
  have he : 2 / π * (π / (2 * W)) = 1 / W := by field_simp
  rw [he] at hs
  have hsq : (1 / W) ^ 2 ≤ sin (π / (2 * W)) ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
  have hc : cos (π / W) = 1 - 2 * sin (π / (2 * W)) ^ 2 := by
    rw [show π / W = 2 * (π / (2 * W)) by field_simp, cos_two_mul, cos_sq']
    ring
  rw [hc]
  have : 2 / W ^ 2 = 2 * (1 / W) ^ 2 := by ring
  linarith

/-- The polynomial core of fact (1). -/
lemma poly_core (T W : ℝ) (hT : 2 ≤ T) (hW : 2 ≤ W) :
    (T - 1) * (1 + 1 / (T * W ^ 2 - 1)) * (1 / (T * W ^ 3) + (T - 1) * (1 / (T * W ^ 2 - 1))) * W ^ 2
      < T := by
  obtain ⟨p, hp, rfl⟩ : ∃ p, 0 ≤ p ∧ T = p + 2 := ⟨T - 2, by linarith, by ring⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q, 0 ≤ q ∧ W = q + 2 := ⟨W - 2, by linarith, by ring⟩
  have hu : 0 < (p + 2) * (q + 2) ^ 2 - 1 := by nlinarith [mul_nonneg hp hq]
  rw [← sub_pos]
  have key : (p + 2) - (p + 2 - 1) * (1 + 1 / ((p + 2) * (q + 2) ^ 2 - 1)) *
      (1 / ((p + 2) * (q + 2) ^ 3) + (p + 2 - 1) * (1 / ((p + 2) * (q + 2) ^ 2 - 1))) * (q + 2) ^ 2
      = (2*p^2*q^4 + 15*p^2*q^3 + 40*p^2*q^2 + 44*p^2*q + 16*p^2 + 7*p*q^4 + 53*p*q^3
          + 142*p*q^2 + 157*p*q + 59*p + 6*q^4 + 46*q^3 + 124*q^2 + 137*q + 52)
        / (((p + 2) * (q + 2) ^ 2 - 1) ^ 2) := by
    field_simp
    ring
  rw [key]
  positivity

set_option maxHeartbeats 1000000 in
/-- All parameter facts. -/
lemma params (T W r R a b : ℝ) (w : ℕ) (hT : 2 ≤ T) (hWw : W = w) (hw : 2 ≤ w)
    (hr : r = 1 + 1 / (T * W ^ 3)) (hR : R = r ^ w) (ha : a = (T - 1) * R / r)
    (hb : b = (1 - 1 / T) * R) :
    b < a ∧ 0 < b ∧ b < 1 ∧ 1 ≤ a ∧ cos (π / W) < 1 + 2 * a - 2 * b - 2 * a * b := by
  have hW : (2 : ℝ) ≤ W := by rw [hWw]; exact_mod_cast hw
  have hT0 : 0 < T := by linarith
  have hW0 : 0 < W := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (T * W ^ 3) := ⟨_, rfl⟩
  rw [← hε] at hr
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεs : ε ≤ 1 / 16 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num) hW 3]
  have hr1 : 1 ≤ r := by rw [hr]; linarith
  have hr0 : 0 < r := by linarith
  have hrT : r < T := by rw [hr]; linarith
  have hR1 : r ≤ R := by rw [hR]; exact le_self_pow₀ hr1 (by omega)
  have hRpos : 0 < R := by linarith
  -- R * (1 - W ε) ≤ 1
  have hRδ : R * (1 - W * ε) ≤ 1 := by
    have hb' : 1 + (w : ℝ) * (-ε) ≤ (1 + -ε) ^ w := one_add_mul_le_pow (by linarith) w
    have hprod : (1 + ε) ^ w * (1 + -ε) ^ w ≤ 1 := by
      rw [← mul_pow]
      apply pow_le_one₀ (by nlinarith) (by nlinarith)
    have h3 : R * (1 - W * ε) ≤ R * (1 + -ε) ^ w :=
      mul_le_mul_of_nonneg_left (by rw [hWw]; linarith) hRpos.le
    rw [hR, hr] at h3 ⊢
    linarith
  have hδ : W * ε = 1 / (T * W ^ 2) := by rw [hε]; field_simp
  have hδ1 : W * ε < 1 / T := by
    rw [hδ, div_lt_div_iff₀ (by positivity) hT0]
    nlinarith [mul_pos hT0 (by nlinarith : (0:ℝ) < W ^ 2 - 1)]
  have ha_def : a * r = (T - 1) * R := by rw [ha]; field_simp
  have hb_def : b * T = (T - 1) * R := by rw [hb]; field_simp
  clear ha hb
  have hab : b < a := by
    have h1 : b * T * r < a * r * T := by
      rw [ha_def, hb_def]; nlinarith [mul_pos (by linarith : (0:ℝ) < T - 1) hRpos]
    have hrT0 := mul_pos hr0 hT0
    nlinarith
  have hb0 : 0 < b := by
    have : 0 < b * T := by rw [hb_def]; nlinarith
    nlinarith
  have hb1 : b < 1 := by
    have h2 : (T - 1) < T * (1 - W * ε) := by
      have := mul_lt_mul_of_pos_left hδ1 hT0
      rw [mul_one_div_cancel hT0.ne'] at this
      nlinarith
    nlinarith
  have ha1 : 1 ≤ a := by
    have : r ≤ a * r := by rw [ha_def]; nlinarith
    nlinarith
  refine ⟨hab, hb0, hb1, ha1, ?_⟩
  have hcos := cos_pi_div_le W hW
  suffices hs : b + a * b - a < 1 / W ^ 2 by
    have : 2 / W ^ 2 = 2 * (1 / W ^ 2) := by ring
    linarith
  have hid : (b + a * b - a) * r * T = (T - 1) * R * ((r - 1) + (T - 1) * (R - 1)) := by
    linear_combination (r + a * r) * hb_def + ((T - 1) * R - T) * ha_def
  have hu : 0 < T * W ^ 2 - 1 := by nlinarith
  have hRle : R ≤ 1 + 1 / (T * W ^ 2 - 1) := by
    have h4 : R * (T * W ^ 2 - 1) ≤ T * W ^ 2 := by
      have h := hRδ
      rw [hδ] at h
      have h5 : R * (1 - 1 / (T * W ^ 2)) * (T * W ^ 2) ≤ T * W ^ 2 := by
        nlinarith [show (0:ℝ) < T * W ^ 2 by positivity]
      have e : R * (1 - 1 / (T * W ^ 2)) * (T * W ^ 2) = R * (T * W ^ 2 - 1) := by
        field_simp
      linarith
    rw [show 1 + 1 / (T * W ^ 2 - 1) = T * W ^ 2 / (T * W ^ 2 - 1) by field_simp; ring]
    rw [le_div_iff₀ hu]; exact h4
  have hcore := poly_core T W hT hW
  have hrm1 : r - 1 = 1 / (T * W ^ 3) := by rw [hr, hε]; ring
  have hmono : (T - 1) * R * ((r - 1) + (T - 1) * (R - 1)) * W ^ 2 ≤
      (T - 1) * (1 + 1 / (T * W ^ 2 - 1)) * (1 / (T * W ^ 3) + (T - 1) * (1 / (T * W ^ 2 - 1))) * W ^ 2 := by
    rw [hrm1]
    have hT1 : 0 ≤ T - 1 := by linarith
    have hR1' : 0 ≤ R - 1 := by linarith
    have hE : R - 1 ≤ 1 / (T * W ^ 2 - 1) := by linarith
    gcongr
  have hpos : 0 < r * T := by positivity
  have h6 : (b + a * b - a) * W ^ 2 * (r * T) < T := by
    have h9 : (b + a * b - a) * r * T * W ^ 2 < T := by rw [hid]; linarith only [hmono, hcore]
    have e : (b + a * b - a) * W ^ 2 * (r * T) = (b + a * b - a) * r * T * W ^ 2 := by ring
    rw [e]; exact h9
  have h2 : (b + a * b - a) * W ^ 2 < 1 := by
    by_contra hc
    push Not at hc
    have h7 := mul_le_mul_of_nonneg_right hc hpos.le
    have h8 := mul_le_mul_of_nonneg_right hr1 hT0.le
    linarith only [h6, h7, h8]
  rw [lt_div_iff₀ (by positivity)]
  exact h2

/-- Reduction of the complex inequality to the real one. -/
lemma reduce (t w : ℕ) (ht : 2 ≤ t) (φ : ℝ)
    (hg : let T : ℝ := t; let W : ℝ := w; let r : ℝ := 1 + 1 / (T * W ^ 3); let R : ℝ := r ^ w;
      let a : ℝ := (T - 1) * R / r; let b : ℝ := (1 - 1 / T) * R;
      cos φ + a * cos (W * φ) - b * (cos (W * φ) * cos φ + sin (W * φ) * sin φ) - (1 + a - b) ≤ 0) :
    ‖OMA.S_mo_34529.f t w ((1 + 1 / ((t : ℝ) * (w : ℝ) ^ 3) : ℝ) * Complex.exp (φ * Complex.I))‖ ≥
      ‖OMA.S_mo_34529.f t w ((1 + 1 / ((t : ℝ) * (w : ℝ) ^ 3) : ℝ) : ℂ)‖ := by
  simp only at hg
  set T : ℝ := (t : ℝ) with hTdef
  set W : ℝ := (w : ℝ) with hWdef
  set r : ℝ := 1 + 1 / (T * W ^ 3) with hr
  set R : ℝ := r ^ w with hR
  have hT : (2 : ℝ) ≤ T := by rw [hTdef]; exact_mod_cast ht
  have hT0 : 0 < T := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hR0 : 0 < R := by rw [hR]; positivity
  set α : ℝ := 1 - 1 / T with hα
  set β : ℝ := 1 / T with hβ
  set A : ℝ := α * R * cos (W * φ) + β * r * cos φ - 1 with hA
  set B : ℝ := α * R * sin (W * φ) + β * r * sin φ with hB
  have hz : OMA.S_mo_34529.f t w ((r : ℂ) * Complex.exp (φ * Complex.I)) = (A : ℂ) + (B : ℂ) * Complex.I := by
    have hpow : ((r : ℂ) * Complex.exp (φ * Complex.I)) ^ w
        = (R : ℂ) * Complex.exp (((W * φ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_pow, ← Complex.exp_nat_mul, hR, hWdef]
      push_cast
      ring_nf
    simp only [OMA.S_mo_34529.f]
    rw [hpow, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [hA, hB, hα, hβ, hTdef]
    push_cast
    ring
  have hzr : OMA.S_mo_34529.f t w (r : ℂ) = ((α * R + β * r - 1 : ℝ) : ℂ) := by
    simp only [OMA.S_mo_34529.f, hα, hβ, hR, hTdef]
    push_cast
    ring
  rw [hz, hzr, Complex.norm_real, Real.norm_eq_abs]
  have hnorm : ‖(A : ℂ) + (B : ℂ) * Complex.I‖ ^ 2 = A ^ 2 + B ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have hβT : β * T = 1 := by rw [hβ]; field_simp
  have hab : (T - 1) * R / r * r = (T - 1) * R := by field_simp
  have hpy := sin_sq_add_cos_sq φ
  have hpW := sin_sq_add_cos_sq (W * φ)
  -- A² + B² - (αR + βr - 1)² = -2 β r g
  have hid : A ^ 2 + B ^ 2 - (α * R + β * r - 1) ^ 2 =
      -2 * β * r * (cos φ + (T - 1) * R / r * cos (W * φ)
        - (1 - 1 / T) * R * (cos (W * φ) * cos φ + sin (W * φ) * sin φ)
        - (1 + (T - 1) * R / r - (1 - 1 / T) * R)) := by
    simp only [hA, hB, hα]
    rw [← hβ]
    have hαβ : (1 : ℝ) - β = 1 - β := rfl
    linear_combination (α ^ 2 * R ^ 2) * hpW + (β ^ 2 * r ^ 2) * hpy
      + (cos (W * φ) - 1) * 2 * R * hβT + (cos (W * φ) - 1) * 2 * β * hab
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hge : (α * R + β * r - 1) ^ 2 ≤ A ^ 2 + B ^ 2 := by
    have : 0 ≤ -2 * β * r * (cos φ + (T - 1) * R / r * cos (W * φ)
        - (1 - 1 / T) * R * (cos (W * φ) * cos φ + sin (W * φ) * sin φ)
        - (1 + (T - 1) * R / r - (1 - 1 / T) * R)) := by
      have h2 : 0 ≤ 2 * β * r := by positivity
      nlinarith
    linarith
  have hn0 := norm_nonneg ((A : ℂ) + (B : ℂ) * Complex.I)
  rw [ge_iff_le]
  by_contra hc
  push Not at hc
  have h1 : ‖(A : ℂ) + (B : ℂ) * Complex.I‖ ^ 2 < |α * R + β * r - 1| ^ 2 := by
    exact pow_lt_pow_left₀ hc hn0 (by norm_num)
  rw [sq_abs, hnorm] at h1
  linarith

lemma cos_nat_mul_arccos (x : ℝ) (n : ℕ) : cos (n * arccos (cos x)) = cos (n * x) := by
  have h1 := Polynomial.Chebyshev.T_real_cos (arccos (cos x)) (n : ℤ)
  have h2 := Polynomial.Chebyshev.T_real_cos x (n : ℤ)
  rw [cos_arccos (neg_one_le_cos x) (cos_le_one x)] at h1
  push_cast at h1 h2
  rw [← h1, h2]

lemma key_all (a b : ℝ) (w : ℕ) (hw : 2 ≤ w) (hab : b < a) (hb0 : 0 < b) (hb1 : b < 1)
    (ha1 : 1 ≤ a) (hK : cos (π / (w : ℝ)) < 1 + 2 * a - 2 * b - 2 * a * b) (x : ℝ) :
    cos x + a * cos ((w : ℝ) * x) - b * (cos ((w : ℝ) * x) * cos x + sin ((w : ℝ) * x) * sin x)
      - (1 + a - b) ≤ 0 := by
  have hW : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hcs : cos ((w : ℝ) * x) * cos x + sin ((w : ℝ) * x) * sin x = cos (((w - 1 : ℕ) : ℝ) * x) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, show ((w : ℝ) - 1) * x = (w : ℝ) * x - x by ring,
      cos_sub]
  rw [hcs]
  set y := arccos (cos x) with hy
  have hcy : cos y = cos x := cos_arccos (neg_one_le_cos x) (cos_le_one x)
  have h := key_Icc a b (w : ℝ) y hW hab hb0 hb1 ha1 hK (arccos_nonneg _) (arccos_le_pi _)
  have e1 := cos_nat_mul_arccos x w
  have e2 := cos_nat_mul_arccos x (w - 1)
  rw [← hy] at e1 e2
  rw [Nat.cast_sub (by omega), Nat.cast_one] at e2
  rw [Nat.cast_sub (by omega), Nat.cast_one, ← e1, ← e2, ← hcy]
  exact h

end OMA.P_mo_34529

theorem OMA.solution : type_of% @OMA.S_mo_34529.main := by
  intro t w ht hw φ
  apply OMA.P_mo_34529.reduce t w ht φ
  intro T W r R a b
  have hT : (2 : ℝ) ≤ T := by show (2 : ℝ) ≤ (t : ℝ); exact_mod_cast ht
  obtain ⟨hab, hb0, hb1, ha1, hK⟩ :=
    OMA.P_mo_34529.params T W r R a b w hT rfl hw rfl rfl rfl rfl
  exact OMA.P_mo_34529.key_all a b w hw hab hb0 hb1 ha1 hK φ
