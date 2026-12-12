import OMAStatements.S_mo_422244
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- Crux: for every κ : ℝ with 0 < κ, every c : ℂ, and every r : ℝ with
   0 < r, let F = green2DFar (-κ) c r and
   D = F * (-(Complex.I * (κ : ℂ)) - ((1 / (2 * r) : ℝ) : ℂ)).
   Then 2 * κ * ‖c‖ ≤ ‖((Real.sqrt r : ℝ) : ℂ) *
     (D - Complex.I * (κ : ℂ) * F)‖. -/

open Filter Topology OMA.S_mo_422244

private noncomputable def frequency (κ : ℝ) : ℂ :=
  Complex.I * (κ : ℂ)

private noncomputable def wave (κ r : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ))

private noncomputable def radialRate (κ a r : ℝ) : ℂ :=
  frequency κ - ((a / r : ℝ) : ℂ)

private noncomputable def farDeriv (κ : ℝ) (c : ℂ) (r : ℝ) : ℂ :=
  green2DFar κ c r * radialRate κ (1 / 2) r

private theorem wave_norm (κ r : ℝ) : ‖wave κ r‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal (κ * r)

private theorem sqrt_cast_ne {r : ℝ} (hr : 0 < r) :
    ((Real.sqrt r : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hr).ne'

private theorem far_scaled (κ ν : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ((Real.sqrt r : ℝ) : ℂ) * (farDeriv κ c r - frequency ν * green2DFar κ c r) =
      (c * wave κ r) * (radialRate κ (1 / 2) r - frequency ν) := by
  unfold farDeriv
  calc
    _ = (((Real.sqrt r : ℝ) : ℂ) * green2DFar κ c r) *
        (radialRate κ (1 / 2) r - frequency ν) := by ring
    _ = _ := by
      change (_ * (c * wave κ r / _)) * _ = _
      rw [mul_comm ((Real.sqrt r : ℝ) : ℂ), div_mul_cancel₀ _ (sqrt_cast_ne hr)]

private theorem incoming_lower {κ r : ℝ} (hκ : 0 < κ) (c : ℂ) (hr : 0 < r) :
    2 * κ * ‖c‖ ≤ ‖((Real.sqrt r : ℝ) : ℂ) *
      (farDeriv (-κ) c r - frequency κ * green2DFar (-κ) c r)‖ := by
  rw [far_scaled (-κ) κ c hr, norm_mul, norm_mul, wave_norm, mul_one]
  have him : (radialRate (-κ) (1 / 2) r - frequency κ).im = -(2 * κ) := by
    simp [radialRate, frequency, Complex.mul_im]
    ring
  have h := Complex.abs_im_le_norm (radialRate (-κ) (1 / 2) r - frequency κ)
  rw [him, abs_neg, abs_of_pos (show 0 < 2 * κ by positivity)] at h
  rw [mul_comm (2 * κ)]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg c)

private noncomputable def threeScale : ℂ := 4 * (Real.pi : ℂ)

private theorem threeScale_ne : threeScale ≠ 0 :=
  mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private noncomputable def threeDeriv (κ r : ℝ) : ℂ :=
  green3D κ r * radialRate κ 1 r

private theorem hasDeriv_wave (κ r : ℝ) :
    HasDerivAt (wave κ) (wave κ r * frequency κ) r := by
  have h := ((hasDerivAt_id r).const_mul κ).ofReal_comp
  change HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ))) _ r
  simpa [wave, frequency] using (h.const_mul Complex.I).cexp

private theorem hasDeriv_rate (κ a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialRate κ a) ((a / r ^ 2 : ℝ) : ℂ) r := by
  have h := ((hasDerivAt_const r a).div (hasDerivAt_id r) hr).ofReal_comp
  change HasDerivAt ((fun _ => frequency κ) - fun x => ((a / x : ℝ) : ℂ)) _ r
  simpa [neg_div] using (hasDerivAt_const r (frequency κ)).sub h

private theorem hasDeriv_three (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (green3D κ) (threeDeriv κ r) r := by
  have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h := (hasDeriv_wave κ r).div (((hasDerivAt_id r).ofReal_comp).const_mul threeScale)
    (mul_ne_zero threeScale_ne hz)
  have heq : threeDeriv κ r =
      (wave κ r * frequency κ * (threeScale * (r : ℂ)) - wave κ r * (threeScale * 1)) /
        (threeScale * (r : ℂ)) ^ 2 := by
    change wave κ r / (threeScale * (r : ℂ)) * radialRate κ 1 r = _
    simp only [radialRate, Complex.ofReal_div, Complex.ofReal_one]
    field_simp [threeScale_ne, hz] <;> ring
  rw [heq]
  exact h

private theorem hasDeriv_far (κ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (green2DFar κ c) (farDeriv κ c r) r := by
  have hz := sqrt_cast_ne hr
  have hrz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsq : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by
    exact_mod_cast Real.sq_sqrt hr.le
  have h := ((hasDeriv_wave κ r).const_mul c).div
    ((Real.hasDerivAt_sqrt hr.ne').ofReal_comp) hz
  have heq : farDeriv κ c r =
      (c * (wave κ r * frequency κ) * ((Real.sqrt r : ℝ) : ℂ) -
        c * wave κ r * ((1 / (2 * Real.sqrt r) : ℝ) : ℂ)) /
        ((Real.sqrt r : ℝ) : ℂ) ^ 2 := by
    change c * wave κ r / ((Real.sqrt r : ℝ) : ℂ) * radialRate κ (1 / 2) r = _
    simp only [radialRate, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [hsq]
    field_simp [hz, hrz] <;> rw [← hsq] <;> ring
  rw [heq]
  exact h

private theorem hasDeriv_radial_product {f : ℝ → ℂ} {κ a r : ℝ} (hr : r ≠ 0)
    (hf : HasDerivAt f (f r * radialRate κ a r) r) :
    HasDerivAt (fun x => f x * radialRate κ a x)
      (f r * (radialRate κ a r ^ 2 + ((a / r ^ 2 : ℝ) : ℂ))) r := by
  have heq : f r * (radialRate κ a r ^ 2 + ((a / r ^ 2 : ℝ) : ℂ)) =
      f r * radialRate κ a r * radialRate κ a r + f r * ((a / r ^ 2 : ℝ) : ℂ) := by ring
  rw [heq]
  exact hf.mul (hasDeriv_rate κ a hr)

private theorem radial_residual (κ a : ℝ) {r : ℝ} (hr : r ≠ 0) (f : ℂ) :
    f * (radialRate κ a r ^ 2 + ((a / r ^ 2 : ℝ) : ℂ)) +
        (((2 * a : ℝ) : ℂ) / (r : ℂ)) * (f * radialRate κ a r) +
        ((κ ^ 2 : ℝ) : ℂ) * f =
      ((a * (1 - a) / r ^ 2 : ℝ) : ℂ) * f := by
  have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hf : frequency κ ^ 2 = -((κ ^ 2 : ℝ) : ℂ) := by
    simp [frequency, mul_pow, Complex.I_sq, Complex.ofReal_pow]
  simp only [radialRate, sub_sq, hf, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp [hz] <;> ring

private theorem three_flux (κ : ℝ) :
    Tendsto (fun r : ℝ => -(4 * (Real.pi : ℂ) * ((r ^ 2 : ℝ) : ℂ)) * threeDeriv κ r)
      (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
  have hcont : Continuous (fun r : ℝ => wave κ r * (1 - frequency κ * (r : ℂ))) := by
    unfold wave
    fun_prop
  have h0 : Tendsto (fun r : ℝ => wave κ r * (1 - frequency κ * (r : ℂ)))
      (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
    simpa [wave] using
      (hcont.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  apply h0.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with r hr
  have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < r from hr).ne'
  change wave κ r * (1 - frequency κ * (r : ℂ)) =
    -(threeScale * ((r ^ 2 : ℝ) : ℂ)) *
      (wave κ r / (threeScale * (r : ℂ)) * radialRate κ 1 r)
  simp only [radialRate, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
  field_simp [threeScale_ne, hz] <;> ring

private theorem three_outgoing (κ : ℝ) :
    Tendsto (fun r : ℝ => (r : ℂ) * (threeDeriv κ r - frequency κ * green3D κ r))
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h0 : Tendsto (fun r : ℝ => ‖threeScale‖⁻¹ * r⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul ‖threeScale‖⁻¹
  apply h0.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have heq : (r : ℂ) * (threeDeriv κ r - frequency κ * green3D κ r) = -green3D κ r := by
    unfold threeDeriv
    simp only [radialRate, Complex.ofReal_div, Complex.ofReal_one]
    field_simp [hz] <;> ring
  rw [heq, norm_neg]
  change _ = ‖wave κ r / (threeScale * (r : ℂ))‖
  rw [norm_div, wave_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  simp [div_eq_mul_inv, mul_inv_rev, mul_comm]

private theorem far_outgoing (κ : ℝ) (c : ℂ) :
    Tendsto (fun r : ℝ => ((Real.sqrt r : ℝ) : ℂ) *
      (farDeriv κ c r - frequency κ * green2DFar κ c r)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h0 : Tendsto (fun r : ℝ => (‖c‖ * (1 / 2)) * r⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (‖c‖ * (1 / 2))
  apply h0.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have heq : radialRate κ (1 / 2) r - frequency κ = -(((1 / 2) / r : ℝ) : ℂ) := by
    unfold radialRate
    ring
  rw [far_scaled κ κ c hr, heq, norm_mul, norm_mul, norm_neg, wave_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) / r)]
  simp only [div_eq_mul_inv, mul_assoc]

private theorem three_ode (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    green3D κ r * (radialRate κ 1 r ^ 2 + ((1 / r ^ 2 : ℝ) : ℂ)) +
      (2 / (r : ℂ)) * threeDeriv κ r + ((κ ^ 2 : ℝ) : ℂ) * green3D κ r = 0 := by
  simpa [threeDeriv] using radial_residual κ 1 hr.ne' (green3D κ r)

private theorem far_ode (κ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    green2DFar κ c r * (radialRate κ (1 / 2) r ^ 2 + (((1 / 2) / r ^ 2 : ℝ) : ℂ)) +
      (1 / (r : ℂ)) * farDeriv κ c r + ((κ ^ 2 : ℝ) : ℂ) * green2DFar κ c r =
      (1 / (4 * ((r ^ 2 : ℝ) : ℂ))) * green2DFar κ c r := by
  have heq : ((((1 / 2 : ℝ) * (1 - 1 / 2)) / r ^ 2 : ℝ) : ℂ) =
      (1 / (4 * ((r ^ 2 : ℝ) : ℂ))) := by
    have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    push_cast
    field_simp [hz] <;> ring
  have h := radial_residual κ (1 / 2) hr.ne' (green2DFar κ c r)
  rw [heq] at h
  simpa [farDeriv] using h

private theorem laplace_facts {r : ℝ} (hr : 0 < r) :
    HasDerivAt green2DLaplace (-(1 / (2 * Real.pi * r))) r ∧
    HasDerivAt (fun x => -(1 / (2 * Real.pi * x))) (1 / (2 * Real.pi * r ^ 2)) r ∧
    (1 / (2 * Real.pi * r ^ 2)) + (1 / r) * (-(1 / (2 * Real.pi * r))) = 0 ∧
    -(2 * Real.pi * r) * (-(1 / (2 * Real.pi * r))) = 1 := by
  have hp := Real.pi_ne_zero
  have hz := hr.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : -(1 / (2 * Real.pi * r)) = -r⁻¹ / (2 * Real.pi) := by
      field_simp [hp, hz]
    rw [heq]
    exact (Real.hasDerivAt_log hz).neg.div_const _
  · have hden := (hasDerivAt_id r).const_mul (2 * Real.pi)
    have h := ((hasDerivAt_const r (1 : ℝ)).div hden
      (show 2 * Real.pi * r ≠ 0 by positivity)).neg
    have heq : 1 / (2 * Real.pi * r ^ 2) =
        -((0 * (2 * Real.pi * r) - 1 * ((2 * Real.pi) * 1)) / (2 * Real.pi * r) ^ 2) := by
      field_simp [hp, hz] <;> ring
    rw [heq]
    exact h
  · field_simp [hp, hz] <;> ring
  · field_simp [hp, hz] <;> ring

private theorem hankel_flux (κ γ : ℝ) {r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    ∃ dH : ℂ, HasDerivAt (hankelLead2D κ γ) dH r ∧
      -(2 * (Real.pi : ℂ) * (r : ℂ)) * dH = 1 := by
  have harg := ((hasDerivAt_id r).const_mul κ).div_const 2
  have hlog' := (Real.hasDerivAt_log (show κ * r / 2 ≠ 0 by positivity)).comp r harg
  have hlog : HasDerivAt (fun x : ℝ => Real.log (κ * x / 2)) (1 / r) r := by
    have heq : 1 / r = (κ * r / 2)⁻¹ * (κ * 1 / 2) := by
      field_simp [hκ.ne', hr.ne']
    rw [heq]
    exact hlog'
  have hreal := ((hlog.add_const γ).const_mul (2 / Real.pi)).ofReal_comp
  refine ⟨_, (((hreal.const_mul Complex.I).const_add 1).const_mul (Complex.I / 4)), ?_⟩
  change -(2 * (Real.pi : ℂ) * (r : ℂ)) *
    (Complex.I / 4 * (Complex.I * (((2 / Real.pi) * (1 / r) : ℝ) : ℂ))) = 1
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  calc
    _ = -(Complex.I ^ 2) := by field_simp [hp, hz] <;> ring
    _ = _ := by simp [Complex.I_sq]

private theorem harmonic_bounds (m : ℕ) : 0 ≤ harmonicNum m ∧ harmonicNum m ≤ (m : ℝ) := by
  induction m with
  | zero => simp [harmonicNum]
  | succ m ih =>
    have hn : 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hp : 0 < ((m + 1 : ℕ) : ℝ) := by linarith
    have h : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
      exact (div_le_iff₀ hp).2 (by simpa using hn)
    change 0 ≤ harmonicNum (m + 1) ∧ harmonicNum (m + 1) ≤ ((m + 1 : ℕ) : ℝ)
    rw [harmonicNum, Nat.cast_add, Nat.cast_one]
    push_cast at h
    exact ⟨add_nonneg ih.1 (by positivity), add_le_add ih.2 h⟩

private theorem bessel_bound (m : ℕ) : |besselJ0Coeff m| ≤ 1 / (4 : ℝ) ^ m := by
  induction m with
  | zero => simp [besselJ0Coeff]
  | succ m ih =>
    have hn : 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hsq : 1 ≤ (((m + 1 : ℕ) : ℝ) ^ 2) := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hn 2
    have hd : 4 ≤ 4 * (((m + 1 : ℕ) : ℝ) ^ 2) := by linarith
    have hdp : 0 < 4 * (((m + 1 : ℕ) : ℝ) ^ 2) := by linarith
    change |besselJ0Coeff (m + 1)| ≤ 1 / (4 : ℝ) ^ (m + 1)
    rw [besselJ0Coeff, abs_div, abs_neg, abs_of_pos hdp, pow_succ (4 : ℝ) m]
    calc
      _ ≤ (1 / (4 : ℝ) ^ m) / (4 * (((m + 1 : ℕ) : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_right ih hdp.le
      _ ≤ (1 / (4 : ℝ) ^ m) / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
      _ = _ := by rw [div_div]

private theorem neumann_bound (m : ℕ) : |neumannS0Coeff m| ≤ (m : ℝ) / (4 : ℝ) ^ m := by
  have hh := harmonic_bounds m
  rw [neumannS0Coeff, abs_mul, abs_neg, abs_of_nonneg hh.1]
  calc
    _ ≤ (1 / (4 : ℝ) ^ m) * (m : ℝ) := mul_le_mul (bessel_bound m) hh.2 hh.1 (by positivity)
    _ = _ := by ring

private theorem coeff_recurrences (m : ℕ) :
    (((2 * m + 2 : ℕ) : ℝ) ^ 2 * besselJ0Coeff (m + 1) + besselJ0Coeff m = 0) ∧
    (((2 * m + 2 : ℕ) : ℝ) ^ 2 * neumannS0Coeff (m + 1) + neumannS0Coeff m +
      2 * ((2 * m + 2 : ℕ) : ℝ) * besselJ0Coeff (m + 1) = 0) := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  constructor
  · simp only [besselJ0Coeff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hm] <;> ring
  · simp only [neumannS0Coeff, besselJ0Coeff, harmonicNum, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    field_simp [hm] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_422244.main := by
  refine ⟨?_, ⟨⟨by norm_num, by norm_num⟩, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro κ
    refine ⟨threeDeriv κ, fun r => green3D κ r *
      (radialRate κ 1 r ^ 2 + ((1 / r ^ 2 : ℝ) : ℂ)), ?_, three_flux κ, three_outgoing κ⟩
    intro r hr
    have h := hasDeriv_three κ hr
    exact ⟨h, hasDeriv_radial_product hr.ne' h, three_ode κ hr⟩
  · intro κ c hc
    refine ⟨farDeriv κ c, fun r => green2DFar κ c r *
      (radialRate κ (1 / 2) r ^ 2 + (((1 / 2) / r ^ 2 : ℝ) : ℂ)), ?_⟩
    intro r hr
    have h := hasDeriv_far κ c hr
    have hode := far_ode κ c hr
    refine ⟨h, hasDeriv_radial_product hr.ne' h, hode, ?_⟩
    rw [hode]
    have hrz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hrsq : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_pow]
      exact pow_ne_zero 2 hrz
    exact mul_ne_zero (one_div_ne_zero (mul_ne_zero (by norm_num) hrsq))
      (div_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _)) (sqrt_cast_ne hr))
  · exact fun _ hr => laplace_facts hr
  · exact fun κ γ _ hκ hr => hankel_flux κ γ hκ hr
  · intro m
    exact ⟨(coeff_recurrences m).1, (coeff_recurrences m).2, bessel_bound m, neumann_bound m⟩
  · intro κ c hκ
    refine ⟨farDeriv κ c, farDeriv (-κ) c, ?_, far_outgoing κ c, ?_⟩
    · exact fun r hr => ⟨hasDeriv_far κ c hr, hasDeriv_far (-κ) c hr⟩
    · intro _
      refine ⟨1, by norm_num, ?_⟩
      intro r hr
      have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hr
      have hl : κ * ‖c‖ ≤ 2 * κ * ‖c‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c)
      exact hl.trans (incoming_lower hκ c hrp)
