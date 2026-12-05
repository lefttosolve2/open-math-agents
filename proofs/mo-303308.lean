import OMAStatements.S_mo_303308
import Mathlib

open MeasureTheory Set Filter
open scoped Topology
open OMA.S_mo_303308

noncomputable def phi303 (u : ℝ) : ℝ := Real.exp (-u^2) / Real.sqrt Real.pi

noncomputable def G303 (s z : ℝ) : ℝ := Real.exp (-z^2/(4*s)) / Real.sqrt (4*Real.pi*s)

noncomputable def hker303 (t x y : ℝ) : ℝ := if 0 < x*y then free t x y else 0

noncomputable def gcut303 (f : ℝ → ℝ) (y x : ℝ) : ℝ := if 0 < x*y then f x else 0

theorem phi303_nonneg (u : ℝ) : 0 ≤ phi303 u := by
  unfold phi303; positivity

theorem phi303_integral : ∫ u : ℝ, phi303 u = 1 := by
  unfold phi303
  have h : (fun u : ℝ => Real.exp (-u^2)) = fun u => Real.exp (-1 * u^2) := by
    funext u; congr 1; ring
  rw [integral_div, h, integral_gaussian, div_one,
    div_self (Real.sqrt_ne_zero'.mpr Real.pi_pos)]

theorem phi303_decay :
    Tendsto (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * phi303 x) (Bornology.cobounded ℝ) (𝓝 0) := by
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hb : ∀ x : ℝ, ‖x‖ ^ Module.finrank ℝ ℝ * phi303 x ≤ 1 / Real.sqrt Real.pi * ‖x‖⁻¹ := by
    intro x
    rw [Module.finrank_self, pow_one, Real.norm_eq_abs]
    by_cases hx : x = 0
    · subst hx; simp
    · have hx' : 0 < |x| := abs_pos.mpr hx
      have hne : |x| ≠ 0 := hx'.ne'
      have h3 : 0 < x^2 := by positivity
      have h1 : Real.exp (-x^2) ≤ 1 / x^2 := by
        have h2 : x^2 + 1 ≤ Real.exp (x^2) := Real.add_one_le_exp _
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le h3 (by linarith)
      have h4 : |x| * Real.exp (-x^2) ≤ |x|⁻¹ := by
        have h5 : |x| * (1 / x^2) = |x|⁻¹ := by
          rw [← sq_abs x]; field_simp
        rw [← h5]
        exact mul_le_mul_of_nonneg_left h1 hx'.le
      unfold phi303
      calc |x| * (Real.exp (-x^2) / Real.sqrt Real.pi)
          = (|x| * Real.exp (-x^2)) / Real.sqrt Real.pi := by ring
        _ ≤ |x|⁻¹ / Real.sqrt Real.pi := by gcongr
        _ = 1 / Real.sqrt Real.pi * |x|⁻¹ := by ring
  have hg : Tendsto (fun x : ℝ => 1 / Real.sqrt Real.pi * ‖x‖⁻¹) (Bornology.cobounded ℝ) (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℝ))).const_mul
      (1 / Real.sqrt Real.pi)
    simpa using h
  exact squeeze_zero (fun x => mul_nonneg (by positivity) (phi303_nonneg x)) hb hg

theorem G303_hasDerivAt_z (t z : ℝ) :
    HasDerivAt (fun w => G303 t w) (G303 t z * (-z/(2*t))) z := by
  have h0 : HasDerivAt (fun w : ℝ => w^2) (2*z) z := by
    simpa using hasDerivAt_pow 2 z
  have h1 : HasDerivAt (fun w : ℝ => -w^2/(4*t)) (-(2*z)/(4*t)) z := h0.neg.div_const (4*t)
  have h3 := h1.exp.div_const (Real.sqrt (4*Real.pi*t))
  unfold G303
  exact h3.congr_deriv (by ring)

theorem G303_hasDerivAt_zz (t z : ℝ) :
    HasDerivAt (fun w => G303 t w * (-w/(2*t))) (G303 t z * (z^2/(4*t^2) - 1/(2*t))) z := by
  have h4 : HasDerivAt (fun w : ℝ => -w/(2*t)) (-1/(2*t)) z :=
    (hasDerivAt_id' z).neg.div_const (2*t)
  have h5 := (G303_hasDerivAt_z t z).mul h4
  exact h5.congr_deriv (by ring)

theorem alg303 (E S t z p : ℝ) (hS : 0 < S) (ht : 0 < t) (hS2 : S^2 = 4*p*t) :
    E / S * (z^2/(4*t^2) - 1/(2*t)) = (E * (z^2/(4*t^2)) * S - E * (4*p/(2*S))) / S^2 := by
  have hp : p = S^2/(4*t) := by field_simp; linarith
  subst hp
  field_simp

theorem G303_hasDerivAt_s (t z : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => G303 s z) (G303 t z * (z^2/(4*t^2) - 1/(2*t))) t := by
  have hS : 0 < Real.sqrt (4*Real.pi*t) := Real.sqrt_pos.mpr (by positivity)
  have hS2 : Real.sqrt (4*Real.pi*t) ^ 2 = 4*Real.pi*t := Real.sq_sqrt (by positivity)
  have h4s : HasDerivAt (fun s : ℝ => 4*s) 4 t := by
    simpa using (hasDerivAt_id' t).const_mul (4:ℝ)
  have ha : HasDerivAt (fun s : ℝ => -z^2/(4*s)) (z^2/(4*t^2)) t := by
    have h := (hasDerivAt_const t (-z^2)).div h4s (by positivity : (4:ℝ)*t ≠ 0)
    exact h.congr_deriv (by ring)
  have hb := ha.exp
  have h4p : HasDerivAt (fun s : ℝ => 4*Real.pi*s) (4*Real.pi) t := by
    simpa using (hasDerivAt_id' t).const_mul (4*Real.pi)
  have hc := h4p.sqrt (by positivity : 4*Real.pi*t ≠ 0)
  have hd := hb.div hc hS.ne'
  unfold G303
  exact hd.congr_deriv (alg303 _ _ t z Real.pi hS ht hS2).symm

theorem hker303_hasDerivAt_pos (t y z : ℝ) (hz : 0 < z*y) :
    HasDerivAt (fun w => hker303 t w y) (G303 t (z-y) * (-(z-y)/(2*t))) z := by
  have h1 : HasDerivAt (fun w => G303 t (w - y)) (G303 t (z-y) * (-(z-y)/(2*t))) z :=
    HasDerivAt.comp_sub_const z y (G303_hasDerivAt_z t (z-y))
  refine h1.congr_of_eventuallyEq ?_
  have hopen : ∀ᶠ w in 𝓝 z, 0 < w*y :=
    (isOpen_lt continuous_const (continuous_id.mul continuous_const)).mem_nhds hz
  filter_upwards [hopen] with w hw
  simp [hker303, hw, free, G303]

theorem hker303_hasDerivAt_neg (t y z : ℝ) (hz : z*y < 0) :
    HasDerivAt (fun w => hker303 t w y) 0 z := by
  refine (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq ?_
  have hopen : ∀ᶠ w in 𝓝 z, w*y < 0 :=
    (isOpen_lt (continuous_id.mul continuous_const) continuous_const).mem_nhds hz
  filter_upwards [hopen] with w hw
  simp [hker303, not_lt.mpr hw.le]

theorem hker303_derivs (t x y : ℝ) (ht : 0 < t) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a b : ℝ, HasDerivAt (fun s => hker303 s x y) b t ∧
      HasDerivAt (fun z => hker303 t z y) a x ∧
      HasDerivAt (deriv (fun z => hker303 t z y)) b x := by
  rcases lt_or_gt_of_ne (mul_ne_zero hx hy) with hxy | hxy
  · refine ⟨0, 0, ?_, hker303_hasDerivAt_neg t y x hxy, ?_⟩
    · have e : (fun s => hker303 s x y) = fun _ => (0:ℝ) := by
        funext s; simp [hker303, not_lt.mpr hxy.le]
      rw [e]; exact hasDerivAt_const t 0
    · refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
      have hopen : ∀ᶠ w in 𝓝 x, w*y < 0 :=
        (isOpen_lt (continuous_id.mul continuous_const) continuous_const).mem_nhds hxy
      filter_upwards [hopen] with w hw
      exact (hker303_hasDerivAt_neg t y w hw).deriv
  · have hxy' : 0 < x*y := hxy
    refine ⟨G303 t (x-y) * (-(x-y)/(2*t)), G303 t (x-y) * ((x-y)^2/(4*t^2) - 1/(2*t)), ?_,
      hker303_hasDerivAt_pos t y x hxy', ?_⟩
    · have e : (fun s => hker303 s x y) = fun s => G303 s (x-y) := by
        funext s; simp [hker303, hxy', free, G303]
      rw [e]; exact G303_hasDerivAt_s t (x-y) ht
    · have h1 : HasDerivAt (fun w => G303 t (w-y) * (-(w-y)/(2*t)))
          (G303 t (x-y) * ((x-y)^2/(4*t^2) - 1/(2*t))) x :=
        HasDerivAt.comp_sub_const x y (G303_hasDerivAt_zz t (x-y))
      refine h1.congr_of_eventuallyEq ?_
      have hopen : ∀ᶠ w in 𝓝 x, 0 < w*y :=
        (isOpen_lt continuous_const (continuous_id.mul continuous_const)).mem_nhds hxy'
      filter_upwards [hopen] with w hw
      exact (hker303_hasDerivAt_pos t y w hw).deriv

theorem free303_eq_phi (t x y : ℝ) (ht : 0 < t) :
    (2*Real.sqrt t)⁻¹ ^ Module.finrank ℝ ℝ * phi303 ((2*Real.sqrt t)⁻¹ • (y - x))
      = free t x y := by
  have e1 : -((2*Real.sqrt t)⁻¹ * (y - x))^2 = -(x-y)^2/(4*t) := by
    rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt ht.le]; ring
  have e2 : Real.sqrt (4*Real.pi*t) = 2 * (Real.sqrt t * Real.sqrt Real.pi) := by
    rw [show 4*Real.pi*t = 2^2 * (t * Real.pi) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num), Real.sqrt_mul ht.le]
  rw [Module.finrank_self, pow_one, smul_eq_mul]
  unfold phi303 free
  rw [e1, e2]
  ring

theorem hker303_delta (f : ℝ → ℝ) (hf : Continuous f) (hfs : HasCompactSupport f) (y : ℝ)
    (hy : y ≠ 0) :
    Tendsto (fun t => ∫ x in U, hker303 t x y * f x) (𝓝[>] 0) (𝓝 (f y)) := by
  have hyy : 0 < y*y := mul_self_pos.mpr hy
  have hgi : Integrable (gcut303 f y) := by
    have e : gcut303 f y = Set.indicator {x : ℝ | 0 < x*y} f := by
      funext x; simp [gcut303, Set.indicator_apply]
    rw [e]
    exact (hf.integrable_of_hasCompactSupport hfs).indicator
      (measurableSet_lt measurable_const (measurable_id.mul measurable_const))
  have hgc : ContinuousAt (gcut303 f y) y := by
    refine hf.continuousAt.congr ?_
    have hopen : ∀ᶠ w in 𝓝 y, 0 < w*y :=
      (isOpen_lt continuous_const (continuous_id.mul continuous_const)).mem_nhds hyy
    filter_upwards [hopen] with w hw
    simp [gcut303, hw]
  have hgy : gcut303 f y y = f y := by simp [gcut303, hyy]
  have P := tendsto_integral_comp_smul_smul_of_integrable' (μ := volume) phi303_nonneg
    phi303_integral phi303_decay hgi hgc
  rw [hgy] at P
  have hc : Tendsto (fun t : ℝ => (2*Real.sqrt t)⁻¹) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun t : ℝ => 2*Real.sqrt t) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h2 : Tendsto (fun t : ℝ => 2*Real.sqrt t) (𝓝 0) (𝓝 (2*Real.sqrt 0)) :=
          (by fun_prop : Continuous fun t : ℝ => 2*Real.sqrt t).tendsto 0
        rw [Real.sqrt_zero, mul_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos two_pos (Real.sqrt_pos.mpr ht)
    exact h1.inv_tendsto_nhdsGT_zero
  refine (P.comp hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  show ∫ x, ((2*Real.sqrt t)⁻¹ ^ Module.finrank ℝ ℝ * phi303 ((2*Real.sqrt t)⁻¹ • (y - x)))
      • gcut303 f y x = ∫ x in U, hker303 t x y * f x
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show ((2*Real.sqrt t)⁻¹ ^ Module.finrank ℝ ℝ * phi303 ((2*Real.sqrt t)⁻¹ • (y - x)))
      • gcut303 f y x = hker303 t x y * f x
    rw [free303_eq_phi t x y ht']
    by_cases hx : 0 < x*y <;> simp [hker303, gcut303, hx]
  · intro x hx
    have hx0 : x = 0 := by simpa [U] using hx
    simp [hker303, hx0]

theorem hker303_fundamental : Fundamental hker303 := by
  unfold OMA.S_mo_303308.Fundamental
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht x _ y _
    unfold hker303
    split_ifs
    · exact (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))).le
    · exact le_rfl
  · intro t ht x hx y hy
    exact hker303_derivs t x y ht hx hy
  · intro f hf hfs _ y hy
    exact hker303_delta f hf hfs y hy
  · intro t ht x hx y hy
    obtain ⟨a, b, h1, h2, h3⟩ := hker303_derivs t x y ht hx hy
    rw [h1.deriv, h3.deriv]

theorem OMA.solution : type_of% @OMA.S_mo_303308.main := by
  refine ⟨by simp [U], ?_⟩
  intro k hk t ht x hx
  obtain ⟨hF, hmin⟩ := hk
  obtain ⟨hnn, -, -, -⟩ := hF
  have hxU : x ∈ U := fun h0 => by
    have h0' : x = 0 := h0
    linarith
  have hE : EqOn (fun y => k t x y) (fun _ => (0:ℝ)) (Icc (1:ℝ) 2) := by
    intro y hy
    have hy0 : (0:ℝ) < y := by linarith [hy.1]
    have hyU : y ∈ U := fun h0 => by
      have h0' : y = 0 := h0
      linarith
    have h1 := hmin hker303 hker303_fundamental t ht x hxU y hyU
    have h2 := hnn t ht x hxU y hyU
    have h3 : hker303 t x y = 0 := by
      have h4 : ¬ (0 < x*y) := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hx.le hy0.le)
      simp [hker303, h4]
    show k t x y = 0
    linarith
  have hint : ∫ y in Icc (1:ℝ) 2, k t x y = 0 := by
    have h5 := setIntegral_congr_fun (μ := volume) measurableSet_Icc hE
    simpa using h5
  rw [hint, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (by unfold free; fun_prop : Continuous fun y => free t x y).intervalIntegrable _ _
  · intro y _
    exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  · norm_num
