import OMAStatements.S_mo_103668

open OMA.S_mo_103668

private noncomputable def spike (n : ℕ) (a b : ℝ) (x : Cube n) : ℝ :=
  if x = 0 then a else b

private theorem cardR (n : ℕ) : (Fintype.card (Cube n) : ℝ) = 2 ^ n := by
  simp [Cube, ZMod.card]

private theorem sumSpike (n : ℕ) (a b : ℝ) :
    ∑ x : Cube n, spike n a b x = a + (2 ^ n - 1) * b := by
  classical
  have h (x : Cube n) : spike n a b x = (if (0 : Cube n) = x then a-b else 0) + b := by
    by_cases hx : x = 0 <;> simp [spike, hx, eq_comm]
  simp_rw [h]
  simp [Finset.sum_add_distrib, cardR]
  ring

private theorem sumFn (n : ℕ) (a b : ℝ) (F : ℝ → ℝ) :
    ∑ x : Cube n, F (spike n a b x) = F a + (2^n-1) * F b := by
  convert sumSpike n (F a) (F b) using 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x = 0 <;> simp [spike, h]

private theorem massSpike (n : ℕ) (a b : ℝ) :
    mass (spike n a b) = a^2 + (2^n-1)*b^2 := sumFn n a b (· ^ 2)

private noncomputable def H (k u v : ℝ) : ℝ :=
  (u / (u+k*v))*Real.log ((u+k*v)/u) + (k*v/(u+k*v))*Real.log ((u+k*v)/v)

private theorem entropySpike (n : ℕ) (a b : ℝ) :
    entropy (spike n a b) = H (2^n-1) (a^2) (b^2) := by
  unfold entropy
  rw [massSpike]
  rw [sumFn n a b (fun z => z ^ 2 / _ * Real.log (_ / z ^ 2))]
  unfold H
  ring

private theorem convSpike (n : ℕ) (a b : ℝ) :
    conv (spike n a b) =
      spike n (a^2+(2^n-1)*b^2) (2*a*b + (2^n-2)*b^2) := by
  classical
  funext x
  by_cases hx : x = 0
  · subst x
    rw [show spike n (a^2+(2^n-1)*b^2) (2*a*b+(2^n-2)*b^2) 0 = a^2+(2^n-1)*b^2 by simp [spike]]
    simpa only [conv, mass, zero_add, sq] using massSpike n a b
  · have hn : -x ≠ 0 := neg_ne_zero.mpr hx
    have hterm (y : Cube n) :
        spike n a b y * spike n a b (x+y) =
          (if (0 : Cube n) = y then a*b-b^2 else 0) +
          (if -x = y then a*b-b^2 else 0) + b^2 := by
      by_cases hy : y = 0
      · subst y; simp [spike, hx, hn]
      · by_cases h : -x = y
        · subst y; simp [spike, hn, hx]; ring
        · have hne : x+y ≠ 0 := fun hxy => h ((neg_eq_iff_add_eq_zero).mpr hxy)
          simp [spike, hy, Ne.symm hy, h, hne, pow_two]
    unfold conv
    simp_rw [hterm]
    simp [Finset.sum_add_distrib, cardR, spike, hx]
    ring

private theorem scaled (n : ℕ) (g : Cube n → ℝ) (r : ℝ) (hr : r ≠ 0) :
    entropy (fun x => r*g x) = entropy g := by
  have hm : mass (fun x => r*g x) = r^2 * mass g := by
    simp [mass, mul_pow, Finset.mul_sum]
  simp only [entropy, hm, mul_pow]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 hr), mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

private theorem transferNormalizedBound (C : ℝ)
    (h : ∀ n (f : Cube n → ℝ), mass f = 1 → entropy (conv f) ≤ C * entropy f)
    (n : ℕ) (g : Cube n → ℝ) (hg : 0 < mass g) : entropy (conv g) ≤ C * entropy g := by
  let r := (Real.sqrt (mass g))⁻¹
  have hr : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hg).ne'
  have hm : mass (fun x => r*g x) = 1 := by
    calc
      _ = r^2 * mass g := by simp [mass, mul_pow, Finset.mul_sum]
      _ = 1 := by simp [r, inv_pow, Real.sq_sqrt hg.le, hg.ne']
  have hv : conv (fun x => r*g x) = fun x => r^2 * conv g x := by
    ext x
    simp only [conv, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hh := h n _ hm
  rwa [hv, scaled _ _ _ (pow_ne_zero 2 hr), scaled _ _ _ hr] at hh

private theorem lowerH {k u v : ℝ} (hk : 1 ≤ k) (hu : 0 < u) (hv : 0 < v)
    (hd : u ≤ k*v) : Real.log k / 2 ≤ H k u v := by
  have hkv : 0 < k*v := by positivity
  have hs : 0 < u+k*v := by positivity
  have h1 : 0 ≤ u/(u+k*v)*Real.log ((u+k*v)/u) := by
    apply mul_nonneg (by positivity) (Real.log_nonneg _)
    exact (le_div_iff₀ hu).mpr (by linarith)
  have h2 : k ≤ (u+k*v)/v := (le_div_iff₀ hv).mpr (by linarith)
  have h3 : (1/2 : ℝ) ≤ k*v/(u+k*v) := (le_div_iff₀ hs).mpr (by linarith)
  have := mul_le_mul h3 (Real.log_le_log (by positivity) h2)
    (Real.log_nonneg hk) (by positivity)
  unfold H
  linarith

private theorem upperH {t : ℝ} (ht : 8 ≤ t) : H (t^3-1) (t^4) 1 ≤ 6 := by
  let d := t^4 + (t^3-1)
  have ht0 : 0 < t := by linarith
  have h3 : 1 ≤ t^3 := one_le_pow₀ (by linarith)
  have h4 : 1 ≤ t^4 := one_le_pow₀ (by linarith)
  have hd : 0 < d := by dsimp [d]; linarith
  have ha : t^4 ≤ d := by dsimp [d]; linarith
  have hb : d ≤ 2*t^4 := by
    dsimp [d]
    nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) (show 0 ≤ t^3 by positivity)]
  have hfirst : t^4/d * Real.log (d/t^4) ≤ 1 := by
    calc
      _ ≤ t^4/d * (d/t^4) := mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (show 0 < d/t^4 by positivity)]) (by positivity)
      _ = 1 := by field_simp
  have hl : Real.log d ≤ 5*t := by
    calc
      _ ≤ Real.log (2*t^4) := Real.log_le_log hd hb
      _ = Real.log 2 + 4*Real.log t := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos ht0, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hw : (t^3-1)/d ≤ 1/t := by
    rw [div_le_div_iff₀ hd ht0]
    dsimp [d]; nlinarith
  have hlast := mul_le_mul hw hl (Real.log_nonneg (le_trans h4 ha)) (by positivity : 0 ≤ 1/t)
  have he : (1/t)*(5*t) = 5 := by field_simp
  rw [he] at hlast
  unfold H
  simp only [mul_one, div_one]
  change t^4/d * Real.log (d/t^4) + (t^3-1)/d * Real.log d ≤ 6
  linarith

private theorem outputBound {t : ℝ} (ht : 8 ≤ t) :
    Real.log t / 2 ≤ H (t^3-1) ((t^4+(t^3-1))^2) ((2*t^2+(t^3-2))^2) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t^2 := one_le_pow₀ (by linarith)
  have h3 : 1 ≤ t^3 := one_le_pow₀ (by linarith)
  have hk : 4*t^2 ≤ t^3-1 := by nlinarith [mul_nonneg (show 0 ≤ t-8 by linarith) (sq_nonneg t)]
  have hkt : t ≤ t^3-1 := by nlinarith [sq_nonneg (t-1)]
  have hd : 0 < t^4+(t^3-1) := by positivity
  have hdu : t^4+(t^3-1) ≤ 2*t^4 := by nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) (show 0 ≤ t^3 by positivity)]
  have he : t^3 ≤ 2*t^2+(t^3-2) := by linarith
  have he0 : 0 < 2*t^2+(t^3-2) := lt_of_lt_of_le (by positivity) he
  have hdom : (t^4+(t^3-1))^2 ≤ (t^3-1)*(2*t^2+(t^3-2))^2 := by
    calc
      _ ≤ (2*t^4)^2 := pow_le_pow_left₀ hd.le hdu _
      _ = (4*t^2)*(t^3)^2 := by ring
      _ ≤ _ := mul_le_mul hk (pow_le_pow_left₀ (by positivity) he 2) (by positivity) (by linarith)
  have hl := lowerH (by linarith : 1 ≤ t^3-1) (sq_pos_of_pos hd) (sq_pos_of_pos he0) hdom
  linarith [Real.log_le_log ht0 hkt]

private theorem inputNonneg {t : ℝ} (ht : 8 ≤ t) : 0 ≤ H (t^3-1) (t^4) 1 := by
  unfold H
  simp only [mul_one, div_one]
  have ht3 : 1 ≤ t^3 := one_le_pow₀ (by linarith)
  have ht4 : 1 ≤ t^4 := one_le_pow₀ (by linarith)
  apply add_nonneg
  · apply mul_nonneg (by positivity) (Real.log_nonneg _)
    apply (le_div_iff₀ (by positivity : 0 < t^4)).mpr
    linarith
  · exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103668.main) := by
  rintro ⟨C, bound⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max 8 (Real.exp (12*|C|)))
    (by norm_num : (1:ℝ) < 2)
  let t : ℝ := 2^m
  have ht : 8 ≤ t := le_trans (le_max_left _ _) hm.le
  have hlog : 12*|C| < Real.log t := (Real.lt_log_iff_exp_lt (by positivity : 0 < t)).mpr
    (lt_of_le_of_lt (le_max_right _ _) hm)
  have hcard : (2:ℝ)^(m*3) = t^3 := pow_mul _ _ _
  have h3 : 1 ≤ t^3 := one_le_pow₀ (by linarith)
  have hmass : 0 < mass (spike (m*3) (t^2) 1) := by
    rw [massSpike, hcard]; positivity
  have h := transferNormalizedBound C bound (m*3) _ hmass
  rw [convSpike, entropySpike, entropySpike, hcard] at h
  have hsq : (t^2)^2 = t^4 := by ring
  simp only [hsq, one_pow, mul_one] at h
  have hupper := calc
    C * H (t^3-1) (t^4) 1 ≤ |C| * H (t^3-1) (t^4) 1 :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (inputNonneg ht)
    _ ≤ |C| * 6 := mul_le_mul_of_nonneg_left (upperH ht) (abs_nonneg C)
  linarith [outputBound ht]
