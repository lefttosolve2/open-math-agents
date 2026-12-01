import OMAStatements.S_mo_432958

/- References:
Bobby Ocean, When does the sine transform result in a positive function?, MathOverflow, 2022. https://mathoverflow.net/questions/432958
NIST Digital Library of Mathematical Functions, modified Bessel equation, 2010. https://dlmf.nist.gov/10.25.E1
NIST Digital Library of Mathematical Functions, integral representation for K, 2010. https://dlmf.nist.gov/10.32.E9
-/

-- Problem: mo-432958 (statement written in this run, statements/mo-432958.lean)
-- Credit: @julianibarz

open MeasureTheory Real Set Filter Topology

namespace OMA.SineTransform

private theorem self_le_sinh {t : ℝ} (ht : 0 ≤ t) : t ≤ sinh t := by
  have hm : Monotone (fun u : ℝ => sinh u - u) :=
    monotone_of_deriv_nonneg
      (fun u => ((Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)).differentiableAt)
      (fun u => by
        have hd : HasDerivAt (fun t => sinh t - t) (cosh u - 1) u :=
          (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
        rw [hd.deriv]
        exact sub_nonneg.mpr (Real.one_le_cosh u))
  have hh := hm ht
  simp only [sinh_zero, sub_zero] at hh
  linarith

private theorem abs_sinh_le_cosh (t : ℝ) : |sinh t| ≤ cosh t := by
  have hi : cosh t ^ 2 - |sinh t| ^ 2 = 1 := by
    rw [sq_abs, Real.cosh_sq_sub_sinh_sq]
  by_contra! hh
  have h := mul_pos (sub_pos.mpr hh) (show 0 < |sinh t| + cosh t by positivity)
  nlinarith

/-- A continuous weight with at most polynomial growth in the hyperbolic cosine. -/
private def IsWeight (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ,
    ∀ t : ℝ, 0 ≤ t → |g t| ≤ C * cosh t ^ n

private theorem IsWeight.of_bound {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : 0 ≤ C)
    {n : ℕ} (h : ∀ t, 0 ≤ t → |g t| ≤ C * cosh t ^ n) : IsWeight g :=
  ⟨hg, C, hC, n, h⟩

private theorem IsWeight.const (c : ℝ) : IsWeight (fun _ => c) :=
  .of_bound continuous_const (abs_nonneg c) (n := 0) (by simp)

private theorem IsWeight.id : IsWeight (fun t => t) :=
  .of_bound continuous_id zero_le_one (n := 1) (by
    intro t ht
    simpa [abs_of_nonneg ht] using (self_le_sinh ht).trans
      ((le_abs_self _).trans (abs_sinh_le_cosh t)))

private theorem IsWeight.cosh : IsWeight cosh :=
  .of_bound continuous_cosh zero_le_one (n := 1)
    (fun t _ => by simp [abs_of_nonneg (Real.cosh_pos t).le])

private theorem IsWeight.sinh : IsWeight sinh :=
  .of_bound continuous_sinh zero_le_one (n := 1)
    (fun t _ => by simpa using abs_sinh_le_cosh t)

private theorem IsWeight.cos (x : ℝ) : IsWeight (fun t => cos (x * t)) :=
  .of_bound (by fun_prop) zero_le_one (n := 0) (fun t _ => by simpa using abs_cos_le_one (x * t))

private theorem IsWeight.sin (x : ℝ) : IsWeight (fun t => sin (x * t)) :=
  .of_bound (by fun_prop) zero_le_one (n := 0) (fun t _ => by simpa using abs_sin_le_one (x * t))

private theorem IsWeight.tanh : IsWeight tanh :=
  .of_bound (by
    change Continuous (fun t => Real.tanh t)
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact continuous_sinh.div continuous_cosh (fun t => (Real.cosh_pos t).ne'))
    zero_le_one (n := 0) (fun t _ => by simpa using (Real.abs_tanh_lt_one t).le)

private theorem IsWeight.abs {g : ℝ → ℝ} (hg : IsWeight g) : IsWeight (fun t => |g t|) := by
  obtain ⟨hc, C, hC, n, hn⟩ := hg
  exact .of_bound hc.abs hC (n := n) (fun t ht => by simpa using hn t ht)

private theorem IsWeight.mul {g h : ℝ → ℝ} (hg : IsWeight g) (hh : IsWeight h) :
    IsWeight (fun t => g t * h t) := by
  obtain ⟨hg, C, hC, n, hn⟩ := hg
  obtain ⟨hh, D, hD, m, hm⟩ := hh
  refine .of_bound (hg.mul hh) (mul_nonneg hC hD) (n := n + m) ?_
  intro t ht
  rw [abs_mul, pow_add]
  calc
    |g t| * |h t| ≤ (C * Real.cosh t ^ n) * (D * Real.cosh t ^ m) :=
      mul_le_mul (hn t ht) (hm t ht) (abs_nonneg _) (by positivity)
    _ = C * D * (Real.cosh t ^ n * Real.cosh t ^ m) := by ring

private theorem weight_add_bound {g h : ℝ → ℝ} (hg : IsWeight g) (hh : IsWeight h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ t, 0 ≤ t →
      |g t| + |h t| ≤ C * cosh t ^ n := by
  obtain ⟨_, C, hC, n, hn⟩ := hg
  obtain ⟨_, D, hD, m, hm⟩ := hh
  refine ⟨C + D, add_nonneg hC hD, max n m, ?_⟩
  intro t ht
  rw [add_mul]
  exact add_le_add ((hn t ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (Real.one_le_cosh t) (le_max_left _ _)) hC))
    ((hm t ht).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (Real.one_le_cosh t) (le_max_right _ _)) hD))

private theorem IsWeight.sub {g h : ℝ → ℝ} (hg : IsWeight g) (hh : IsWeight h) :
    IsWeight (fun t => g t - h t) := by
  obtain ⟨C, hC, n, h⟩ := weight_add_bound hg hh
  exact .of_bound (hg.1.sub hh.1) hC (n := n)
    (fun t ht => (abs_sub _ _).trans (h t ht))

private noncomputable def kernel (a t : ℝ) : ℝ := exp (-a * cosh t)

private noncomputable def transform (g : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ t in Ioi 0, g t * kernel a t

/-- On a positive parameter neighborhood, one exponential bounds all the weighted kernels. -/
private theorem kernel_bound {g : ℝ → ℝ} (hg : IsWeight g) {d : ℝ} (hd : 0 < d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a, d ≤ a → ∀ t, 0 ≤ t →
      ‖g t * kernel a t‖ ≤ B * exp (-(d / 2) * t) := by
  obtain ⟨_, C, hC, n, hn⟩ := hg
  let b := d / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let D : ℝ := (n.factorial : ℝ) / b ^ n
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  intro a ha t ht
  have hct : t ≤ cosh t :=
    (self_le_sinh ht).trans ((le_abs_self _).trans (abs_sinh_le_cosh t))
  have hpower : cosh t ^ n ≤ D * exp (b * cosh t) := by
    dsimp [D]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hb n)).2
    calc
      cosh t ^ n * b ^ n = (b * cosh t) ^ n := by rw [mul_pow, mul_comm]
      _ ≤ exp (b * cosh t) * (n.factorial : ℝ) :=
        (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ (by positivity) n)
      _ = _ := mul_comm _ _
  have hexp : b * cosh t + -a * cosh t ≤ -b * t := by
    have hba : b ≤ a - b := by dsimp [b]; linarith
    have h₁ := mul_le_mul_of_nonneg_right hba (Real.cosh_pos t).le
    have h₂ := mul_le_mul_of_nonneg_left hct hb.le
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < kernel a t from exp_pos _)]
  calc
    |g t| * kernel a t ≤ (C * (D * exp (b * cosh t))) * kernel a t :=
      mul_le_mul_of_nonneg_right
        ((hn t ht).trans (mul_le_mul_of_nonneg_left hpower hC)) (exp_pos _).le
    _ = C * D * exp (b * cosh t + -a * cosh t) := by rw [exp_add]; unfold kernel; ring
    _ ≤ C * D * exp (-(d / 2) * t) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) (mul_nonneg hC hD)

private theorem weight_integrable {g : ℝ → ℝ} (hg : IsWeight g) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => g t * kernel a t) (Ioi 0) := by
  obtain ⟨B, _, hB⟩ := kernel_bound hg ha
  refine ((integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul B).mono'
    ((hg.1.mul (by unfold kernel; fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  exact hB a le_rfl t (le_of_lt ht)

private theorem weight_tendsto {g : ℝ → ℝ} (hg : IsWeight g) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => g t * kernel a t) atTop (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := kernel_bound hg ha
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun t ht => hB a le_rfl t ht) ?_
  have harg : Tendsto (fun t : ℝ => -(a / 2) * t) atTop atBot := by
    simpa only [neg_mul, Function.comp_def, id_eq] using
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by linarith : 0 < a / 2))
  simpa using (tendsto_exp_atBot.comp harg).const_mul B

private theorem transform_ftc {g h : ℝ → ℝ} (hg : IsWeight g) (hh : IsWeight h)
    {a : ℝ} (ha : 0 < a)
    (hd : ∀ t, HasDerivAt (fun u => g u * kernel a u) (h t * kernel a t) t) :
    transform h a = -(g 0 * kernel a 0) := by
  simpa only [transform, zero_sub] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hd t)
      (weight_integrable hh ha) (weight_tendsto hg ha)

private theorem transform_sub {g h : ℝ → ℝ} (hg : IsWeight g) (hh : IsWeight h)
    {a : ℝ} (ha : 0 < a) :
    transform (fun t => g t - h t) a = transform g a - transform h a := by
  simpa only [transform, sub_mul] using integral_sub
    (weight_integrable hg ha) (weight_integrable hh ha)

private theorem transform_const_mul (c : ℝ) (g : ℝ → ℝ) (a : ℝ) :
    transform (fun t => c * g t) a = c * transform g a := by
  simp only [transform, mul_assoc, integral_const_mul]

private theorem transform_mono {g h : ℝ → ℝ} (hg : IsWeight g) (hh : IsWeight h)
    {a : ℝ} (ha : 0 < a) (hle : ∀ t, 0 < t → g t ≤ h t) :
    transform g a ≤ transform h a := by
  refine integral_mono_ae (weight_integrable hg ha) (weight_integrable hh ha) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  exact mul_le_mul_of_nonneg_right (hle t ht) (exp_pos _).le


private theorem kernel_hasDerivAt_parameter (a t : ℝ) :
    HasDerivAt (fun b => kernel b t) (-cosh t * kernel a t) a := by
  have hd : HasDerivAt (fun b : ℝ => -b * cosh t) (-cosh t) a := by
    simpa using (hasDerivAt_id a).neg.mul_const (cosh t)
  simpa only [kernel, mul_comm] using hd.exp

private theorem kernel_hasDerivAt_argument (a t : ℝ) :
    HasDerivAt (kernel a) (-a * sinh t * kernel a t) t := by
  unfold kernel
  convert (((Real.hasDerivAt_cosh t).const_mul (-a)).exp) using 1
  ring

private theorem transform_hasDerivAt {g : ℝ → ℝ} (hg : IsWeight g)
    {a : ℝ} (ha : 0 < a) :
    HasDerivAt (transform g) (-transform (fun t => g t * cosh t) a) a := by
  let g' : ℝ → ℝ := fun t => (-1 : ℝ) * (g t * cosh t)
  have hg' : IsWeight g' := (IsWeight.const (-1)).mul (hg.mul IsWeight.cosh)
  obtain ⟨B, _, hB⟩ := kernel_bound hg' (show 0 < a / 2 by positivity)
  have hcont (b : ℝ) : Continuous (kernel b) := by unfold kernel; fun_prop
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0)) (s := Ioi (a / 2))
    (F := fun b t => g t * kernel b t) (F' := fun b t => g' t * kernel b t)
    (bound := fun t => B * exp (-(a / 2 / 2) * t))
    (Ioi_mem_nhds (by linarith : a / 2 < a))
    (.of_forall fun b => (hg.1.mul (hcont b)).aestronglyMeasurable)
    (weight_integrable hg ha) ((hg'.1.mul (hcont a)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
        with t ht b hb
      exact hB b (le_of_lt hb) t (le_of_lt ht))
    ((integrableOn_exp_mul_Ioi (by linarith : -(a / 2 / 2) < 0) 0).const_mul B)
    (.of_forall fun t b _ => by
      convert (kernel_hasDerivAt_parameter b t).const_mul (g t) using 1 <;>
        first | rfl | (dsimp [g']; ring))).2
  change HasDerivAt (transform g) (transform g' a) a at h
  have hr : transform g' a = -transform (fun t => g t * cosh t) a := by
    dsimp only [g']
    rw [transform_const_mul, neg_one_mul]
  exact hr ▸ h

private theorem transform_exp_hasDerivAt {g : ℝ → ℝ} (hg : IsWeight g) (s : ℝ) :
    HasDerivAt (fun r => transform g (exp r))
      (-transform (fun t => g t * cosh t) (exp s) * exp s) s :=
  (transform_hasDerivAt hg (exp_pos s)).comp s (Real.hasDerivAt_exp s)

private theorem transform_decay {g : ℝ → ℝ} (hg : IsWeight g) (k : ℕ) :
    Tendsto (fun s => exp s ^ k * transform g (exp s)) atTop (𝓝 0) := by
  let C := transform (fun t => |g t|) 1
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (g := fun s => (exp s ^ k * exp (-(exp s / 2))) * C) ?_ ?_
  · have hlarge : ∀ᶠ s in atTop, 2 ≤ exp s :=
      (tendsto_atTop.1 Real.tendsto_exp_atTop) 2
    filter_upwards [hlarge] with s hs
    have hbound : ‖transform g (exp s)‖ ≤ exp (-(exp s / 2)) * C := by
      rw [← transform_const_mul]
      apply norm_integral_le_of_norm_le
        (weight_integrable ((IsWeight.const (exp (-(exp s / 2)))).mul hg.abs) zero_lt_one)
      refine .of_forall fun t => ?_
      have hm₁ := mul_le_mul_of_nonneg_left (Real.one_le_cosh t)
        (show 0 ≤ exp s / 2 by positivity)
      have hm₂ := mul_le_mul_of_nonneg_right (show 1 ≤ exp s / 2 by linarith)
        (Real.cosh_pos t).le
      have hk : kernel (exp s) t ≤ exp (-(exp s / 2)) * kernel 1 t := by
        unfold kernel
        rw [← exp_add]
        exact exp_le_exp.mpr (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < kernel (exp s) t from exp_pos _)]
      calc
        |g t| * kernel (exp s) t ≤ |g t| * (exp (-(exp s / 2)) * kernel 1 t) :=
          mul_le_mul_of_nonneg_left hk (abs_nonneg _)
        _ = _ := by ring
    rw [norm_mul, Real.norm_eq_abs (exp s ^ k), abs_of_nonneg (by positivity)]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hbound (show 0 ≤ exp s ^ k by positivity)
  · have htop : Tendsto (fun s : ℝ => exp s / 2) atTop atTop := by
      have hh : Tendsto (fun s : ℝ => (1 / 2 : ℝ) * exp s) atTop atTop :=
        Real.tendsto_exp_atTop.const_mul_atTop (by norm_num)
      convert hh using 1
      funext s
      ring
    have h := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp htop).const_mul
      ((2 : ℝ) ^ k)).mul_const C
    have heq (s : ℝ) : (2 : ℝ) ^ k * ((exp s / 2) ^ k * exp (-(exp s / 2))) * C =
        exp s ^ k * exp (-(exp s / 2)) * C := by
      rw [← mul_assoc ((2 : ℝ) ^ k), ← mul_pow]
      ring_nf
    simpa only [Function.comp_def, heq, mul_zero, zero_mul] using h


private theorem sine_cosine_identity (x : ℝ) {a : ℝ} (ha : 0 < a) :
    a * transform (fun t => sinh t * sin (x * t)) a =
      x * transform (fun t => cos (x * t)) a := by
  have hC := IsWeight.cos x
  have hS := IsWeight.sinh.mul (IsWeight.sin x)
  have h := transform_ftc (IsWeight.sin x)
    (((IsWeight.const x).mul hC).sub ((IsWeight.const a).mul hS)) ha (fun t => by
      have hd : HasDerivAt (fun u : ℝ => x * u) x t := by
        simpa using (hasDerivAt_id t).const_mul x
      convert hd.sin.mul (kernel_hasDerivAt_argument a t) using 1 <;> first | rfl | ring)
  rw [transform_sub ((IsWeight.const x).mul hC) ((IsWeight.const a).mul hS) ha,
    transform_const_mul, transform_const_mul] at h
  simp only [mul_zero, sin_zero, zero_mul, neg_zero] at h
  exact (sub_eq_zero.mp h).symm

/-- The modified Bessel equation for an imaginary order in logarithmic coordinates. -/
private theorem cosine_ode_identity (x : ℝ) {a : ℝ} (ha : 0 < a) :
    a * transform (fun t => cos (x * t) * cosh t) a -
      a ^ 2 * transform (fun t => (cos (x * t) * cosh t) * cosh t) a =
      (x ^ 2 - a ^ 2) * transform (fun t => cos (x * t)) a := by
  have hC := IsWeight.cos x
  have hS := IsWeight.sinh.mul (IsWeight.sin x)
  have hC₁ := hC.mul IsWeight.cosh
  have hC₂ := hC₁.mul IsWeight.cosh
  have hleft := hC₁.sub ((IsWeight.const x).mul hS)
  have hright := ((IsWeight.const a).mul hC₂).sub ((IsWeight.const a).mul hC)
  have h := transform_ftc (hC.mul IsWeight.sinh) (hleft.sub hright) ha (fun t => by
    have hd : HasDerivAt (fun u : ℝ => x * u) x t := by
      simpa using (hasDerivAt_id t).const_mul x
    convert (hd.cos.mul (Real.hasDerivAt_sinh t)).mul
      (kernel_hasDerivAt_argument a t) using 1 <;>
      first | rfl |
        (dsimp only [Pi.mul_apply];
         linear_combination (-a * cos (x * t) * kernel a t) * Real.cosh_sq_sub_sinh_sq t))
  rw [transform_sub hleft hright ha,
    transform_sub hC₁ ((IsWeight.const x).mul hS) ha,
    transform_sub ((IsWeight.const a).mul hC₂) ((IsWeight.const a).mul hC) ha,
    transform_const_mul, transform_const_mul, transform_const_mul] at h
  simp only [mul_zero, cos_zero, sinh_zero, zero_mul, neg_zero] at h
  linear_combination a * h + x * sine_cosine_identity x ha

/-- Integrating the derivative of the argument times the kernel bounds the second moment. -/
private theorem transform_second_moment {a : ℝ} (ha : 0 < a) :
    a * transform (fun t => t * t) a ≤ transform (fun _ => 1) a := by
  have hs := IsWeight.id.mul IsWeight.sinh
  have hc := (IsWeight.const a).mul hs
  have h := transform_ftc IsWeight.id ((IsWeight.const 1).sub hc) ha (fun t => by
    convert (hasDerivAt_id t).mul (kernel_hasDerivAt_argument a t) using 1 <;>
      first | rfl | (simp only [id_eq]; ring))
  rw [transform_sub (IsWeight.const 1) hc ha, transform_const_mul] at h
  simp only [zero_mul, neg_zero] at h
  have hm := transform_mono (IsWeight.id.mul IsWeight.id) hs ha (fun t ht =>
    mul_le_mul_of_nonneg_left (self_le_sinh ht.le) ht.le)
  exact (mul_le_mul_of_nonneg_left hm ha.le).trans (sub_eq_zero.mp h).ge

private theorem transform_mass_pos {a : ℝ} (ha : 0 < a) :
    0 < transform (fun _ => 1) a := by
  unfold transform
  apply (integral_pos_iff_support_of_nonneg (fun t => show 0 ≤ 1 * kernel a t by
    change 0 ≤ 1 * exp (-a * cosh t)
    positivity)
    (weight_integrable (IsWeight.const 1) ha)).2
  have hsupport : Function.support (fun t : ℝ => 1 * kernel a t) = univ := by
    ext t
    simp only [Function.mem_support, one_mul, mem_univ, iff_true]
    exact (exp_pos _).ne'
  rw [hsupport, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioi]
  simp

private theorem transform_cos_pos (x : ℝ) {a : ℝ} (ha : x ^ 2 / 2 < a) :
    0 < transform (fun t => cos (x * t)) a := by
  have ha' : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hm := transform_second_moment ha'
  have hC := IsWeight.cos x
  have h₁ := IsWeight.const 1
  have h₂ := (IsWeight.const (x ^ 2 / 2)).mul (IsWeight.id.mul IsWeight.id)
  have hl := transform_mono (h₁.sub h₂) hC ha' (fun t _ => by
    have h := Real.one_sub_sq_div_two_le_cos (x := x * t)
    nlinarith only [h])
  rw [transform_sub h₁ h₂ ha', transform_const_mul] at hl
  have hp := transform_mass_pos ha'
  have hh : 0 < (a - x ^ 2 / 2) * transform (fun _ => 1) a :=
    mul_pos (sub_pos.mpr ha) hp
  have hbound : (a - x ^ 2 / 2) * transform (fun _ => 1) a ≤
      a * transform (fun t => cos (x * t)) a := by
    nlinarith only [mul_le_mul_of_nonneg_left hl ha'.le,
      mul_le_mul_of_nonneg_left hm (show 0 ≤ x ^ 2 / 2 by positivity)]
  exact pos_of_mul_pos_right (hh.trans_le hbound) ha'.le

/-- A decreasing energy that tends to zero precludes a zero of the solution. -/
private theorem positive_of_energy
    {x : ℝ} {w v z : ℝ → ℝ}
    (hw : ∀ s, HasDerivAt w (v s) s)
    (hv : ∀ s, HasDerivAt v (z s) s)
    (hz : ∀ s, HasDerivAt z ((exp s ^ 2 - x ^ 2) * v s) s)
    (hw0 : Tendsto w atTop (𝓝 0))
    (hv0 : Tendsto v atTop (𝓝 0))
    (hz0 : Tendsto z atTop (𝓝 0))
    (haw0 : Tendsto (fun s => exp s * w s) atTop (𝓝 0))
    (hvneg : ∀ᶠ s in atTop, v s < 0) (s : ℝ) : 0 < w s := by
  let energy : ℝ → ℝ := fun t =>
    w t * z t - v t ^ 2 / 2 + (x ^ 2 * w t ^ 2 - (exp t * w t) ^ 2) / 2
  have hderiv (t : ℝ) : HasDerivAt energy (-(exp t ^ 2 * w t ^ 2)) t := by
    convert (((hw t).mul (hz t)).sub
      (((hv t).fun_pow 2).div_const 2)).add
      ((((hw t).fun_pow 2).const_mul (x ^ 2)).sub
        (((Real.hasDerivAt_exp t).mul (hw t)).fun_pow 2) |>.div_const 2) using 1 <;> first | rfl | (simp only [Pi.mul_apply]; ring)
  have hE0 : Tendsto energy atTop (𝓝 0) := by
    have h := (hw0.mul hz0).sub ((hv0.pow 2).div_const 2) |>.add
      (((tendsto_const_nhds (x := x ^ 2)).mul (hw0.pow 2)).sub (haw0.pow 2) |>.div_const 2)
    have hz : (0 * 0 - (0 : ℝ) ^ 2 / 2) + (x ^ 2 * 0 ^ 2 - 0 ^ 2) / 2 = 0 := by norm_num
    rw [hz] at h
    exact h
  have hanti : Antitone energy :=
    antitone_of_deriv_nonpos (fun t => (hderiv t).differentiableAt)
      (fun t => by rw [(hderiv t).deriv]; exact neg_nonpos.mpr (by positivity))
  have hE (t : ℝ) : 0 ≤ energy t :=
    le_of_tendsto hE0 ((eventually_ge_atTop t).mono fun u hu => hanti hu)
  obtain ⟨b, hb⟩ := eventually_atTop.1 hvneg
  have htail : StrictAntiOn w (Ici b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici b)
      (fun t _ => (hw t).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hw t).deriv]
    exact hb t (interior_subset ht)
  have hpos (t : ℝ) (ht : b ≤ t) : 0 < w t := by
    have hn : 0 ≤ w (t + 1) := le_of_tendsto hw0
      ((eventually_ge_atTop (t + 1)).mono fun u hu =>
        htail.antitoneOn (by show b ≤ t + 1; linarith)
          (show b ≤ u from le_trans (by linarith) hu) hu)
    exact hn.trans_lt (htail ht (show b ≤ t + 1 by linarith) (by linarith))
  have hne (r : ℝ) : w r ≠ 0 := by
    intro hr
    have hEr : energy r = 0 := by
      apply le_antisymm _ (hE r)
      have hcalc : energy r = -(v r ^ 2 / 2) := by simp [energy, hr]
      rw [hcalc]
      exact neg_nonpos.mpr (by positivity)
    let t := max b r + 1
    have hrt : r < t := lt_of_le_of_lt (le_max_right b r) (lt_add_one _)
    have hbt : b ≤ t := (le_max_left b r).trans (le_add_of_nonneg_right zero_le_one)
    have heq : energy =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hrt] with u hu
      exact le_antisymm (hEr ▸ hanti (le_of_lt hu)) (hE u)
    have hzero : -(exp t ^ 2 * w t ^ 2) = 0 :=
      (hderiv t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq)
    have hwt := hpos t hbt
    have hn : 0 < exp t ^ 2 * w t ^ 2 := by positivity
    linarith
  by_contra! hs
  let t := max s b
  have hst : s ≤ t := le_max_left s b
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc hst
    (fun u _ => (hw u).continuousAt.continuousWithinAt)
    (show 0 ∈ Icc (w s) (w t) from ⟨hs, (hpos t (le_max_right s b)).le⟩)
  exact hne r hr


private theorem sine_transform_positive (x : ℝ) (hx : 0 < x) :
    0 < ∫ t : ℝ in Ioi 0, tanh t * exp (-cosh t) * sin (x * t) := by
  let g : ℝ → ℝ := fun t => tanh t * sin (x * t)
  let c : ℝ → ℝ := fun t => cos (x * t)
  let c₁ : ℝ → ℝ := fun t => c t * cosh t
  let w : ℝ → ℝ := fun s => transform g (exp s)
  let v : ℝ → ℝ := fun s => -x * transform c (exp s)
  let z : ℝ → ℝ := fun s => x * (exp s * transform c₁ (exp s))
  have hg : IsWeight g := IsWeight.tanh.mul (IsWeight.sin x)
  have hc : IsWeight c := IsWeight.cos x
  have hc₁ : IsWeight c₁ := hc.mul IsWeight.cosh
  have hg_eq : (fun t => g t * cosh t) = fun t => sinh t * sin (x * t) := by
    funext t
    dsimp only [g]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos t).ne']
  have hw (s : ℝ) : HasDerivAt w (v s) s := by
    have hd := transform_exp_hasDerivAt hg s
    rw [hg_eq] at hd
    convert hd using 1
    dsimp only [v, c]
    linear_combination sine_cosine_identity x (exp_pos s)
  have hv (s : ℝ) : HasDerivAt v (z s) s := by
    convert (transform_exp_hasDerivAt hc s).const_mul (-x) using 1 <;>
      first | rfl | (dsimp only [z, c₁]; ring)
  have hz (s : ℝ) : HasDerivAt z ((exp s ^ 2 - x ^ 2) * v s) s := by
    convert ((Real.hasDerivAt_exp s).mul (transform_exp_hasDerivAt hc₁ s)).const_mul x
      using 1 <;> first | rfl |
        (dsimp only [v, c, c₁]; linear_combination (-x) * cosine_ode_identity x (exp_pos s))
  have hw0 : Tendsto w atTop (𝓝 0) := by
    simpa only [w, pow_zero, one_mul] using transform_decay hg 0
  have hv0 : Tendsto v atTop (𝓝 0) := by
    simpa only [v, pow_zero, one_mul, mul_zero] using (transform_decay hc 0).const_mul (-x)
  have hz0 : Tendsto z atTop (𝓝 0) := by
    simpa only [z, pow_one, mul_zero] using (transform_decay hc₁ 1).const_mul x
  have haw0 : Tendsto (fun s => exp s * w s) atTop (𝓝 0) := by
    simpa only [w, pow_one] using transform_decay hg 1
  have hvneg : ∀ᶠ s in atTop, v s < 0 :=
    (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (x ^ 2 / 2))).mono fun s hs =>
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hx) (transform_cos_pos x hs)
  have h := positive_of_energy hw hv hz hw0 hv0 hz0 haw0 hvneg 0
  have he : w 0 = ∫ t : ℝ in Ioi 0, tanh t * exp (-cosh t) * sin (x * t) := by
    apply integral_congr_ae
    exact .of_forall fun t => by
      dsimp only [g, kernel]
      rw [exp_zero, neg_one_mul]
      ring
  exact he ▸ h

end OMA.SineTransform

theorem OMA.solution : type_of% @OMA.S_mo_432958.main := by
  exact OMA.SineTransform.sine_transform_positive
