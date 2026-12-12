import OMAStatements.S_mo_463618

open Filter Set Topology Asymptotics
open scoped ContDiff
namespace OMA.S_mo_463618

section
open Polynomial
private noncomputable def kernel (p q : ℝ[X]) (y : ℝ) : ℝ :=
  Real.exp (-y) * (p.eval y * Real.cos (Real.pi * y^2) + q.eval y * Real.sin (Real.pi * y^2))

private noncomputable def arg (x : ℝ) : ℝ := Real.sqrt x⁻¹

private noncomputable def glue (p q : ℝ[X]) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else kernel p q (arg x)

private theorem kernel_tendsto (p q : ℝ[X]) :
    Tendsto (kernel p q) atTop (𝓝 0) := by
  have hp : Tendsto (fun y => Real.exp (-y) * p.eval y) atTop (𝓝 0) := by
    simpa only [Real.exp_neg, div_eq_mul_inv, mul_comm] using p.tendsto_div_exp_atTop
  have hq : Tendsto (fun y => Real.exp (-y) * q.eval y) atTop (𝓝 0) := by
    simpa only [Real.exp_neg, div_eq_mul_inv, mul_comm] using q.tendsto_div_exp_atTop
  have hc : Tendsto (fun y : ℝ => (Real.exp (-y) * p.eval y) * Real.cos (Real.pi * y^2))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun y => ‖Real.exp (-y) * p.eval y‖)
    · intro y
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · simpa only [norm_zero] using hp.norm
  have hs : Tendsto (fun y : ℝ => (Real.exp (-y) * q.eval y) * Real.sin (Real.pi * y^2))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun y => ‖Real.exp (-y) * q.eval y‖)
    · intro y
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    · simpa only [norm_zero] using hq.norm
  have heq : kernel p q = fun y => (Real.exp (-y) * p.eval y) * Real.cos (Real.pi * y^2) +
      (Real.exp (-y) * q.eval y) * Real.sin (Real.pi * y^2) := by
    funext y
    simp only [kernel, mul_add, mul_assoc]
  rw [heq]
  simpa only [add_zero] using hc.add hs

private theorem arg_tendsto : Tendsto arg (𝓝[>] 0) atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_inv_nhdsGT_zero

private theorem arg_sq {x : ℝ} (hx : 0 < x) : arg x ^ 2 = x⁻¹ :=
  Real.sq_sqrt (inv_nonneg.mpr hx.le)

private theorem hasDerivAt_arg {x : ℝ} (hx : 0 < x) :
    HasDerivAt arg (-(arg x)^3 / 2) x := by
  have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have hArg : arg = fun y : ℝ => (Real.sqrt y)⁻¹ := funext Real.sqrt_inv
  have hd : -((Real.sqrt x)⁻¹)^3 / 2 = -(1 / (2 * Real.sqrt x)) / (Real.sqrt x)^2 := by
    field_simp
  rw [hArg, hd]
  exact (Real.hasDerivAt_sqrt hx.ne').inv hsq

private theorem hasDerivAt_kernel (p q : ℝ[X]) (y : ℝ) :
    HasDerivAt (kernel p q)
      (kernel (derivative p - p + C (2 * Real.pi) * X * q)
        (derivative q - q - C (2 * Real.pi) * X * p) y) y := by
  have hd : HasDerivAt (fun t : ℝ => Real.pi * t^2) (Real.pi * (2 * y)) y := by
    simpa only [Nat.cast_ofNat, show 2 - 1 = (1 : ℕ) by decide, pow_one] using
      (hasDerivAt_pow 2 y).const_mul Real.pi
  have hc := (Real.hasDerivAt_cos (Real.pi * y^2)).comp y hd
  have hs := (Real.hasDerivAt_sin (Real.pi * y^2)).comp y hd
  have hp := (p.hasDerivAt y).fun_mul hc
  have hq := (q.hasDerivAt y).fun_mul hs
  have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-(Real.exp (-y))) y := by
    simpa only [Pi.neg_apply, id_eq, mul_neg, mul_one] using ((hasDerivAt_id y).neg).exp
  let θ := Real.pi * y^2
  have hdv :
      kernel (derivative p - p + C (2 * Real.pi) * X * q)
        (derivative q - q - C (2 * Real.pi) * X * p) y =
      -(Real.exp (-y)) * (p.eval y * Real.cos θ + q.eval y * Real.sin θ) +
      Real.exp (-y) * (((derivative p).eval y * Real.cos θ +
        p.eval y * (-Real.sin θ * (Real.pi * (2 * y)))) +
        ((derivative q).eval y * Real.sin θ + q.eval y * (Real.cos θ * (Real.pi * (2 * y))))) := by
    simp only [kernel, θ, eval_add, eval_sub, eval_mul, eval_C, eval_X]
    ring
  rw [hdv]
  exact he.fun_mul (hp.add hq)

private theorem hasDerivAt_glue_zero (p q : ℝ[X]) : HasDerivAt (glue p q) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    simp [slope_def_field, glue, hx.le]
  · have h := (kernel_tendsto (p * X^2) (q * X^2)).comp arg_tendsto
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Function.comp_apply, slope_def_field, glue, if_pos le_rfl, if_neg hx.not_ge,
      sub_zero, kernel, eval_mul, eval_pow, eval_X, arg_sq hx, div_eq_mul_inv]
    ring

private theorem hasDerivAt_glue (p q : ℝ[X]) (x : ℝ) :
    HasDerivAt (glue p q)
      (glue (C (-1/2) * X^3 * (derivative p - p + C (2 * Real.pi) * X * q))
        (C (-1/2) * X^3 * (derivative q - q - C (2 * Real.pi) * X * p)) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [glue, if_pos hx.le]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    exact if_pos hy.le
  · simpa only [glue, if_pos le_rfl] using hasDerivAt_glue_zero p q
  · have h := (hasDerivAt_kernel p q (arg x)).comp x (hasDerivAt_arg hx)
    have heq :
        glue (C (-1/2) * X^3 * (derivative p - p + C (2 * Real.pi) * X * q))
          (C (-1/2) * X^3 * (derivative q - q - C (2 * Real.pi) * X * p)) x =
        kernel (derivative p - p + C (2 * Real.pi) * X * q)
          (derivative q - q - C (2 * Real.pi) * X * p) (arg x) * (-(arg x)^3 / 2) := by
      simp only [glue, if_neg hx.not_ge, kernel, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      ring
    rw [heq]
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    exact if_neg hy.not_ge

private theorem glue_contDiff (p q : ℝ[X]) : ContDiff ℝ ∞ (glue p q) := by
  apply contDiff_all_iff_nat.mpr (fun m => ?_) ⊤
  induction m generalizing p q with
  | zero =>
    have hd : Differentiable ℝ (glue p q) := fun x => (hasDerivAt_glue p q x).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ m ih =>
    rw [show ((m+1 : ℕ) : ℕ∞ω) = m + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_glue p q x).differentiableAt, by simp, ?_⟩
    rw [funext fun x => (hasDerivAt_glue p q x).deriv]
    exact ih _ _

theorem smooth_example : ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧
    ∀ n : ℕ, 0 < n → f (1 / (n : ℝ)) = ((-1 : ℂ) ^ n) * (Real.exp (-Real.sqrt n) : ℂ) := by
  refine ⟨Complex.ofRealCLM ∘ glue 1 0, Complex.ofRealCLM.contDiff.comp (glue_contDiff 1 0), ?_⟩
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 < (1 / (n : ℝ)) := one_div_pos.mpr hn'
  have ha : arg (1 / (n : ℝ)) = Real.sqrt n := by simp [arg]
  have hc : Real.cos (Real.pi * (Real.sqrt n)^2) = (-1 : ℝ)^n := by
    rw [Real.sq_sqrt hn'.le, mul_comm, Real.cos_nat_mul_pi]
  change (↑(glue 1 0 (1 / (n : ℝ))) : ℂ) = _
  simp only [glue, if_neg hx.not_ge, kernel, ha, eval_one, eval_zero, one_mul, zero_mul,
    add_zero, hc, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  ring

end

private abbrev PositiveReal := {x : ℝ // 0 < x}

private noncomputable def expCharacter (x : PositiveReal) : Multiplicative ℝ →* ℂ where
  toFun t := Complex.exp (-(t.toAdd : ℂ) / (x.val : ℂ))
  map_one' := by simp
  map_mul' s t := by
    change Complex.exp (-((s.toAdd + t.toAdd : ℝ) : ℂ) / (x.val : ℂ)) = _
    rw [Complex.ofReal_add, neg_add, add_div, Complex.exp_add]

private theorem expCharacter_injective : Function.Injective expCharacter := by
  intro x y h
  have he := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℝ))
  change Complex.exp (-(1 : ℂ) / (x.val : ℂ)) = Complex.exp (-(1 : ℂ) / (y.val : ℂ)) at he
  have hr : Real.exp (-1 / x.val) = Real.exp (-1 / y.val) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one] using he
  have hi := Real.exp_injective hr
  simp only [neg_div, neg_inj, one_div, inv_inj] at hi
  exact Subtype.ext hi

private theorem restricted_exp_independent :
    LinearIndependent ℂ (fun x : PositiveReal =>
      fun s : Set.Icc (0 : ℝ) 1 => Complex.exp (-(s.val : ℂ) / (x.val : ℂ))) := by
  classical
  have hfull := (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp
    expCharacter expCharacter_injective
  apply linearIndependent_iff'.mpr
  intro S c hS
  let H : ℝ → ℂ := fun s => ∑ x ∈ S, c x * Complex.exp (-(s : ℂ) / (x.val : ℂ))
  have hH : AnalyticOnNhd ℝ H Set.univ := by
    have hterm (x : PositiveReal) : AnalyticOnNhd ℝ
        (fun s : ℝ => c x * Complex.exp (-(s : ℂ) / (x.val : ℂ))) Set.univ := by
      intro s _
      have hr : AnalyticAt ℝ (fun z : ℝ => Real.exp (-z / x.val)) s := by fun_prop
      have ho : AnalyticAt ℝ (fun z : ℝ => (z : ℂ)) (Real.exp (-s / x.val)) :=
        Complex.ofRealCLM.analyticAt _
      have hc : AnalyticAt ℝ (fun z : ℝ => Complex.exp (-(z : ℂ) / (x.val : ℂ))) s := by
        simpa only [Function.comp_def, Complex.ofReal_exp,
          Complex.ofReal_div, Complex.ofReal_neg] using (AnalyticAt.comp (f := fun z : ℝ => Real.exp (-z / x.val)) ho hr)
      exact analyticAt_const.mul hc
    have hsum := Finset.analyticOnNhd_sum S (fun x _ => hterm x)
    convert hsum using 1
    funext s
    simp only [H, Finset.sum_apply]
  have hz : H =ᶠ[𝓝 (1 / 2 : ℝ)] (0 : ℝ → ℂ) := by
    filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs
    have he := congr_fun hS (⟨s, hs⟩ : Set.Icc (0 : ℝ) 1)
    simpa only [H, Finset.sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] using he
  have hz' : H = 0 := hH.eq_of_eventuallyEq analyticOnNhd_const hz
  apply (linearIndependent_iff'.mp hfull) S c
  funext s
  simp only [Finset.sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  change H s.toAdd = 0
  exact congr_fun hz' s.toAdd

theorem algebraic (f : ℝ → ℂ) : ∃ T : (Set.Icc (0 : ℝ) 1 → ℂ) →ₗ[ℂ] ℂ,
    ∀ x : ℝ, 0 < x → (x : ℂ)⁻¹ * T (fun s => Complex.exp (-(s.val : ℂ) / (x : ℂ))) = f x := by
  let v : PositiveReal → (Set.Icc (0 : ℝ) 1 → ℂ) := fun x s =>
    Complex.exp (-(s.val : ℂ) / (x.val : ℂ))
  let C := Finsupp.linearCombination ℂ v
  have hC : Function.Injective C := restricted_exp_independent
  obtain ⟨L, hL⟩ := C.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hC)
  let values := Finsupp.linearCombination ℂ (fun u : PositiveReal => (u.val : ℂ) * f u.val)
  refine ⟨values.comp L, ?_⟩
  intro x hx
  let u : PositiveReal := ⟨x, hx⟩
  have hu : L (v u) = Finsupp.single u (1 : ℂ) := by
    have he := LinearMap.congr_fun hL (Finsupp.single u (1 : ℂ))
    simpa [C] using he
  change (x : ℂ)⁻¹ * values (L (v u)) = f x
  rw [hu, Finsupp.linearCombination_single]
  simp only [one_smul, u]
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hx', one_mul]


private theorem decay (a C : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * C * Real.exp (-a * n) < Real.exp (-Real.sqrt n) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop (4 / a ^ 2)),
    ht.eventually (eventually_gt_atTop (16 * C / a ^ 2))] with n hn hc
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity : 0 < 4 / a ^ 2) hn
  have h₁ := (div_lt_iff₀ (sq_pos_of_pos ha)).mp hn
  have h₂ := (div_lt_iff₀ (sq_pos_of_pos ha)).mp hc
  have hs : Real.sqrt n ≤ a * n / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [mul_lt_mul_of_pos_right h₁ hn']
  have hp : (n : ℝ) * C < (a * n / 4) ^ 2 := by
    nlinarith only [mul_lt_mul_of_pos_right h₂ hn']
  have he : (n : ℝ) * C < Real.exp (a * n / 2) := by
    rw [show a * n / 2 = a * n / 4 + a * n / 4 by ring, Real.exp_add, ← sq]
    apply hp.trans_le
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (a * n / 4)]) _
  apply (mul_lt_mul_of_pos_right he (Real.exp_pos (-a * n))).trans_le
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

private noncomputable def e (z : ℂ) := -Complex.exp (-z)

private noncomputable def test (n m : ℕ) (z : ℂ) := e z ^ n * (1 + e z) ^ m

private theorem test_bound {T : (ℂ → ℂ) →ₗ[ℂ] ℂ} (hT : Carried T) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ‖T (test n n)‖ ≤ B * Real.exp (-(1/2) * n) := by
  let U := {z : ℂ | ‖e z * (1 + e z)‖ < Real.exp (-(1 / 2))}
  have ho : IsOpen U := isOpen_lt (by unfold e; fun_prop) continuous_const
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) ∈ U := by
    intro s hs
    have ht : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)
    have hp : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
    have he : e (s : ℂ) * (1 + e (s : ℂ)) =
        (((-Real.exp (-s) * (1 - Real.exp (-s)) : ℝ)) : ℂ) := by
      simp [e, sub_eq_add_neg]
    change ‖e (s : ℂ) * (1 + e (s : ℂ))‖ < _
    rw [he, Complex.norm_real, Real.norm_eq_abs, neg_mul, abs_neg,
      abs_of_nonneg (mul_nonneg hp (sub_nonneg.mpr ht))]
    nlinarith [sq_nonneg (Real.exp (-s) - 1 / 2), Real.add_one_le_exp (-(1/2))]
  obtain ⟨B, hB, h⟩ := hT U ho hI
  refine ⟨B, hB, fun n => h (test n n) ?_ _ (Real.exp_pos _).le ?_⟩
  · unfold test e
    fun_prop
  intro z hz
  rw [test, ← mul_pow, norm_pow, mul_comm (-(1/2) : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hz) n

/-- Every step sums two neighboring real parts. Thus on a positive tail
the diagonal of the difference table dominates the first column. -/
private theorem dominates (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) {N : ℕ}
    (h : ∀ n ≥ N, 0 ≤ (T (test n 0)).re) (m n : ℕ) (hn : N ≤ n) :
    (T (test n 0)).re ≤ (T (test n m)).re := by
  induction m generalizing n with
  | zero => exact le_rfl
  | succ m ih =>
    have eq : test n (m + 1) = test n m + test (n + 1) m := by
      ext z : 1
      simp only [test, pow_succ, Pi.add_apply]
      ring
    rw [eq, map_add, Complex.add_re]
    exact (ih n hn).trans (le_add_of_nonneg_right
      ((h (n + 1) (by omega)).trans (ih (n + 1) (by omega))))

private theorem samples (f : ℝ → ℂ) (T : (ℂ → ℂ) →ₗ[ℂ] ℂ)
    (n : ℕ) (hf : f (1 / (n : ℝ)) = (-1 : ℂ) ^ n * (Real.exp (-Real.sqrt n) : ℂ)) :
    Real.exp (-Real.sqrt n) - (n : ℝ) * (T (test n 0)).re ≤
      ‖f (1 / (n : ℝ)) - transform T (1 / (n : ℝ))‖ := by
  let K := fun z : ℂ => Complex.exp (-z / ((1 / (n : ℝ) : ℝ) : ℂ))
  have hK : test n 0 = ((-1 : ℂ) ^ n) • K := by
    funext z
    rw [test, pow_zero, mul_one, e, neg_pow]
    simp only [Pi.smul_apply, smul_eq_mul,
      K, Complex.ofReal_inv, Complex.ofReal_natCast,
      one_div, div_inv_eq_mul, ← Complex.exp_nat_mul, mul_comm (-z)]
  have he : ((-1 : ℂ) ^ n) * (f (1 / (n : ℝ)) - transform T (1 / (n : ℝ))) =
      (Real.exp (-Real.sqrt n) : ℂ) - (n : ℂ) * T (test n 0) := by
    rw [hf, mul_sub, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
      hK, map_smul, smul_eq_mul]
    have hi : transform T (1 / (n : ℝ)) = (n : ℂ) * T K := by
      unfold transform
      congr 1
      simp
    rw [hi, mul_left_comm]
  have h := Complex.re_le_norm (((-1 : ℂ) ^ n) *
    (f (1 / (n : ℝ)) - transform T (1 / (n : ℝ))))
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, he] at h
  simpa only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] using h

private theorem obstruction (f : ℝ → ℂ)
    (hf : ∀ n : ℕ, 0 < n → f (1 / (n : ℝ)) = (-1 : ℂ) ^ n * (Real.exp (-Real.sqrt n) : ℂ))
    (T : (ℂ → ℂ) →ₗ[ℂ] ℂ) (hT : Carried T) (ε : ℝ) (hε : 0 < ε) :
    ¬ ((fun x : ℝ => f x - transform T x) =O[𝓝[>] (0 : ℝ)]
      (fun x => Real.exp (-ε / x))) := by
  intro happrox
  obtain ⟨C, hC⟩ := happrox.bound
  have seq : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hpos : ∀ᶠ n : ℕ in atTop, Real.exp (-Real.sqrt n) <
      2 * (n : ℝ) * (T (test n 0)).re := by
    filter_upwards [seq.eventually hC, decay ε (2 * |C|) hε,
      eventually_ge_atTop (1 : ℕ)] with n he hd hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [one_div, div_inv_eq_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at he
    have hs := samples f T n (hf n hn)
    rw [one_div] at hs
    have hm : 2 * C * Real.exp (-ε * n) ≤ (n : ℝ) * (2 * |C|) * Real.exp (-ε * n) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith [le_abs_self C, abs_nonneg C]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  have htail (n : ℕ) (hn : N ≤ n) : 0 ≤ (T (test n 0)).re := by
    have hprod := (Real.exp_pos _).trans (hN n hn)
    by_contra! hneg
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le).not_gt hprod
  obtain ⟨B, _, hB⟩ := test_bound hT
  obtain ⟨n, hn, hd⟩ := ((eventually_ge_atTop N).and
    (decay (1/2) (2*B) (by norm_num))).exists
  have hle := (dominates T htail n n hn).trans ((Complex.re_le_norm _).trans (hB n))
  have hle' := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
  linarith [hN n hn]

end OMA.S_mo_463618

open OMA.S_mo_463618

theorem OMA.solution : type_of% @OMA.S_mo_463618.main := by
  obtain ⟨f, hf, hv⟩ := smooth_example
  exact ⟨⟨f, hf, obstruction f hv⟩, algebraic⟩
