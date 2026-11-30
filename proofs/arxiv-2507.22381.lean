import OMAStatements.S_arxiv_2507_22381

/-!
Choose the quotient of the first excited state and the ground state to
be the identity plus a small bump supported in [2, 3]. The quotient
satisfies the eigenfunction equation at energy 2 if the superpotential
is chosen as (f'' + 2f) / (2f'). This equals the oscillator
superpotential on the classically allowed interval. The perturbation
creates no additional turning points, and the integral remains π.
The ground state is positive and square integrable. Its logarithmic
derivative agrees with that of the oscillator on an open interval and
differs elsewhere, which rules out analyticity by the identity theorem.
-/

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

private def q (x : ℝ) := (x - 2) * (3 - x)
private def b (x : ℝ) := q x ^ (7 / 2 : ℝ)
private def b₁ (x : ℝ) := (7 / 2 : ℝ) * q x ^ (5 / 2 : ℝ) * (5 - 2*x)
private def b₂ (x : ℝ) :=
  (35 / 4 : ℝ) * q x ^ (3 / 2 : ℝ) * (5 - 2*x)^2 - 7 * q x ^ (5 / 2 : ℝ)

private theorem dq (x : ℝ) : HasDerivAt q (5 - 2*x) x := by
  have h := ((hasDerivAt_id x).sub_const 2).mul ((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id x))
  change HasDerivAt q (1 * (3 - x) + (x - 2) * (0 - 1)) x at h
  convert h using 1
  ring

private theorem db (x : ℝ) : HasDerivAt b (b₁ x) x := by
  have h := (Real.hasDerivAt_rpow_const (x := q x) (p := 7/2) (Or.inr (by norm_num))).comp x (dq x)
  have hn : ((7 / 2 : ℝ) - 1) = 5 / 2 := by norm_num
  rw [hn] at h
  change HasDerivAt b (b₁ x) x at h
  exact h

private theorem db₁ (x : ℝ) : HasDerivAt b₁ (b₂ x) x := by
  unfold b₁ b₂
  have h := (Real.hasDerivAt_rpow_const (x := q x) (p := 5/2) (Or.inr (by norm_num))).comp x (dq x)
  have hn : ((5 / 2 : ℝ) - 1) = 3 / 2 := by norm_num
  rw [hn] at h
  have hl : HasDerivAt (fun y : ℝ => 5 - 2*y) (-2) x := by simpa using (hasDerivAt_id x).const_mul 2 |>.const_sub 5
  have hd := (h.const_mul (7/2)).mul hl
  change HasDerivAt (fun y => 7 / 2 * q y ^ (5/2 : ℝ) * (5 - 2*y)) _ x at hd
  convert hd using 1
  simp only [Function.comp_apply]
  ring

private theorem half_rpow_zero {a p : ℝ} (ha : a ≤ 0) (hp : 0 < p)
    (hc : Real.cos (p * Real.pi) = 0) : a ^ p = 0 := by
  rcases ha.lt_or_eq with h | rfl
  · rw [Real.rpow_def_of_neg h, hc, mul_zero]
  · exact Real.zero_rpow hp.ne'

private theorem cos₃ : Real.cos (3 / 2 * Real.pi) = 0 := by
  have he : (3 : ℝ) / 2 * Real.pi = -(Real.pi / 2) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [he, Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_pi_div_two]

private theorem cos₅ : Real.cos (5 / 2 * Real.pi) = 0 := by
  have he : (5 : ℝ) / 2 * Real.pi = Real.pi / 2 + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [he, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two]

private theorem cos₇ : Real.cos (7 / 2 * Real.pi) = 0 := by
  have he : (7 : ℝ) / 2 * Real.pi = -(Real.pi / 2) + (2 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [he, Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_pi_div_two]

private theorem bump_zero {x : ℝ} (hx : x ≤ 2 ∨ 3 ≤ x) :
    b x = 0 ∧ b₁ x = 0 ∧ b₂ x = 0 := by
  have hq : q x ≤ 0 := by
    unfold q
    rcases hx with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h₃ := half_rpow_zero hq (by norm_num) cos₃
  have h₅ := half_rpow_zero hq (by norm_num) cos₅
  have h₇ := half_rpow_zero hq (by norm_num) cos₇
  simp [b, b₁, b₂, h₃, h₅, h₇]

private theorem bump_bounds (x : ℝ) :
    0 ≤ b x ∧ b x ≤ 1 ∧ |b₁ x| ≤ 7/2 ∧ -7 ≤ b₂ x := by
  by_cases hx : 2 ≤ x ∧ x ≤ 3
  · obtain ⟨h₂,h₃⟩ := hx
    have hq : 0 ≤ q x := mul_nonneg (by linarith) (by linarith)
    have hq' : q x ≤ 1 := by unfold q; nlinarith [sq_nonneg (x - 5/2)]
    have hp (r : ℝ) (hr : 0 ≤ r) : 0 ≤ q x ^ r ∧ q x ^ r ≤ 1 :=
      ⟨Real.rpow_nonneg hq _, Real.rpow_le_one hq hq' hr⟩
    have hlin : |5-2*x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨h₅l, h₅u⟩ := hp (5/2) (by norm_num)
    refine ⟨(hp (7/2) (by norm_num)).1, (hp (7/2) (by norm_num)).2, ?_, ?_⟩
    · rw [b₁, abs_mul, abs_mul, abs_of_nonneg h₅l, abs_of_pos (by norm_num : (0:ℝ) < 7/2)]
      nlinarith [mul_le_mul h₅u hlin (abs_nonneg (5-2*x)) (by norm_num : (0:ℝ) ≤ 1)]
    · unfold b₂
      have h := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 35/4) (hp (3/2) (by norm_num)).1)
        (sq_nonneg (5-2*x))
      linarith
  · obtain ⟨h₀,h₁,h₂⟩ := bump_zero (x := x) (by
      by_cases h : x ≤ 2
      · exact Or.inl h
      · exact Or.inr (le_of_not_ge fun h' => hx ⟨le_of_not_ge h, h'⟩))
    norm_num [h₀,h₁,h₂]

private def f (x : ℝ) := x + b x / 100
private def f₁ (x : ℝ) := 1 + b₁ x / 100
private def f₂ (x : ℝ) := b₂ x / 100
private def w (x : ℝ) := (f₂ x + 2 * f x) / (2 * f₁ x)

private theorem df (x : ℝ) : HasDerivAt f (f₁ x) x :=
  (hasDerivAt_id x).add ((db x).div_const 100)

private theorem df₁ (x : ℝ) : HasDerivAt f₁ (f₂ x) x := by
  exact ((db₁ x).div_const 100).const_add 1

private theorem f₁pos (x : ℝ) : 0 < f₁ x := by
  have h := (abs_le.mp (bump_bounds x).2.2.1).1
  unfold f₁
  linarith

private theorem hw_out {x : ℝ} (hx : x ≤ 2 ∨ 3 ≤ x) : w x = x := by
  obtain ⟨h₀,h₁,h₂⟩ := bump_zero hx
  simp [w, f, f₁, f₂, h₀,h₁,h₂]

private theorem hw_in {x : ℝ} (hx : 2 ≤ x) (_hx' : x ≤ 3) : 3/2 < w x := by
  obtain ⟨h₀, _, h₁, h₂⟩ := bump_bounds x
  unfold w
  rw [lt_div_iff₀ (mul_pos (by norm_num) (f₁pos x))]
  unfold f f₁ f₂
  linarith [(abs_le.mp h₁).2]

private theorem diff_w : Differentiable ℝ w := by
  intro x
  have hd (p : ℝ) (hp : 1 ≤ p) : DifferentiableAt ℝ (fun y => q y ^ p) x :=
    ((Real.hasDerivAt_rpow_const (x := q x) (p := p) (Or.inr hp)).comp x (dq x)).differentiableAt
  have hl : DifferentiableAt ℝ (fun y : ℝ => (5 - 2*y)^2) x := by fun_prop
  have hd₂ : DifferentiableAt ℝ f₂ x := by
    unfold f₂ b₂
    exact (((hd (3/2) (by norm_num)).const_mul (35/4)).mul hl |>.sub
      ((hd (5/2) (by norm_num)).const_mul 7)).div_const 100
  exact (hd₂.add ((df x).differentiableAt.const_mul 2)).div
    ((df₁ x).differentiableAt.const_mul 2) (mul_ne_zero (by norm_num) (f₁pos x).ne')

private def ψ₀ (x : ℝ) := Real.exp (-(∫ y in (0:ℝ)..x, w y))
private def ψ₁ (x : ℝ) := f x * ψ₀ x

private theorem dψ₀ (x : ℝ) : HasDerivAt ψ₀ (-w x * ψ₀ x) x := by
  have hw := diff_w.continuous
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hw.intervalIntegrable 0 x) hw.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
  have h := hd.neg.exp
  change HasDerivAt ψ₀ (ψ₀ x * -w x) x at h
  simpa only [mul_comm] using h

private theorem dψ₁ (x : ℝ) : HasDerivAt ψ₁ ((f₁ x - f x * w x) * ψ₀ x) x := by
  have h := (df x).mul (dψ₀ x)
  change HasDerivAt ψ₁ _ x at h
  convert h using 1
  ring

private theorem ddψ₀ (x : ℝ) :
    HasDerivAt (deriv ψ₀) ((w x ^ 2 - deriv w x) * ψ₀ x) x := by
  have hd := (diff_w x).hasDerivAt.neg.mul (dψ₀ x)
  have hfun : deriv ψ₀ = fun y => -w y * ψ₀ y := funext fun y => (dψ₀ y).deriv
  change HasDerivAt (fun y => -w y * ψ₀ y) _ x at hd
  rw [hfun]
  convert hd using 1
  simp only [Pi.neg_apply]
  ring

private theorem ddψ₁ (x : ℝ) : HasDerivAt (deriv ψ₁)
    ((f₂ x - 2 * f₁ x * w x + f x * (w x ^ 2 - deriv w x)) * ψ₀ x) x := by
  have hd := ((df₁ x).sub ((df x).mul (diff_w x).hasDerivAt)).mul (dψ₀ x)
  have hfun : deriv ψ₁ = fun y => (f₁ y - f y * w y) * ψ₀ y := funext fun y => (dψ₁ y).deriv
  change HasDerivAt (fun y => (f₁ y - f y * w y) * ψ₀ y) _ x at hd
  rw [hfun]
  convert hd using 1
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

private theorem swkb_int :
    (∫ x in (-Real.sqrt 2)..Real.sqrt 2, Real.sqrt (2 - w x ^ 2)) = Real.pi := by
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hr₂ : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hrlt : Real.sqrt 2 < 2 := by nlinarith
  have h_eq : (∫ x in (-Real.sqrt 2)..Real.sqrt 2, Real.sqrt (2 - w x ^ 2)) =
      ∫ x in (-Real.sqrt 2)..Real.sqrt 2, Real.sqrt (2 - x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    change Real.sqrt (2 - w x ^ 2) = Real.sqrt (2 - x ^ 2)
    rw [hw_out (Or.inl (hx.2.trans hrlt.le))]
  rw [h_eq]
  have h := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1)
    (fun x => Real.sqrt (2 - x ^ 2)) hr.ne'
  simp only [mul_neg, mul_one, smul_eq_mul] at h
  have harg (x : ℝ) : 2 - (Real.sqrt 2 * x)^2 = 2 * (1-x^2) := by
    rw [mul_pow, hr₂]
    ring
  simp_rw [harg, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq] at h
  apply (eq_inv_mul_iff_mul_eq₀ hr.ne').mp at h
  nlinarith [congrArg (fun t : ℝ => t * (Real.pi/2)) hr₂]

private theorem ψ₀pos (x : ℝ) : 0 < ψ₀ x := Real.exp_pos _

private theorem ψ₀sq_bound (x : ℝ) : ψ₀ x ^ 2 ≤ Real.exp (-(1/2) * x^2) := by
  have hw := diff_w.continuous
  have h : x^2 / 4 ≤ ∫ t in (0:ℝ)..x, w t := by
    by_cases hx : 0 ≤ x
    · have hle : ∀ t ∈ Icc 0 x, t / 2 ≤ w t := by
        intro t ht
        by_cases h : t ≤ 2 ∨ 3 ≤ t
        · rw [hw_out h]
          linarith [ht.1]
        · have h₂ : 2 ≤ t := le_of_not_ge fun h₂ => h (.inl h₂)
          have h₃ : t ≤ 3 := le_of_not_ge fun h₃ => h (.inr h₃)
          linarith [hw_in h₂ h₃]
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hx
        ((continuous_id.div_const (2:ℝ)).intervalIntegrable 0 x) (hw.intervalIntegrable 0 x) hle
      norm_num [intervalIntegral.integral_div, integral_id, div_div] at hmono
      exact hmono
    · have hEq : (∫ t in (0:ℝ)..x, w t) = ∫ t in (0:ℝ)..x, t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_comm, uIcc_of_le (le_of_not_ge hx)] at ht
        exact hw_out (Or.inl (by linarith [ht.2]))
      rw [hEq, integral_id]
      nlinarith [sq_nonneg x]
  rw [ψ₀, ← Real.exp_nat_mul]
  push_cast
  exact Real.exp_le_exp.mpr (by linarith)

private theorem ψ₀L2 : MemLp ψ₀ 2 volume := by
  have hme : AEStronglyMeasurable ψ₀ volume :=
    (continuous_iff_continuousAt.2 fun x => (dψ₀ x).continuousAt).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hme).2
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).mono' (hme.pow 2) ?_)
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ψ₀ x))]
  exact ψ₀sq_bound x

private theorem ψ₁L2 : MemLp ψ₁ 2 volume := by
  have hme : AEStronglyMeasurable ψ₁ volume :=
    (continuous_iff_continuousAt.2 fun x => (dψ₁ x).continuousAt).aestronglyMeasurable
  have h₀ := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
  have h₁ : Integrable (fun x : ℝ => x^2 * Real.exp (-(1/2)*x^2)) := by
    simpa only [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2) (by norm_num : (-1:ℝ) < 2)
  have hmajor : Integrable (fun x : ℝ => (2*x^2+2) * Real.exp (-(1/2)*x^2)) := by
    apply ((h₁.const_mul 2).add (h₀.const_mul 2)).congr
    filter_upwards with x
    change 2 * (x^2 * Real.exp (-(1/2)*x^2)) + 2 * Real.exp (-(1/2)*x^2) = _
    ring
  refine (memLp_two_iff_integrable_sq hme).2 (hmajor.mono' (hme.pow 2) ?_)
  filter_upwards with x
  obtain ⟨hb₀,hb₁,_,_⟩ := bump_bounds x
  have hf : f x ^ 2 ≤ 2*x^2+2 := by
    unfold f
    nlinarith [sq_nonneg (x - b x / 100), mul_nonneg hb₀ (sub_nonneg.mpr hb₁)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ψ₁, mul_pow]
  exact mul_le_mul hf (ψ₀sq_bound x) (sq_nonneg _) (by positivity)

private theorem ψ₀_not_analytic : ¬ AnalyticOnNhd ℝ ψ₀ univ := by
  intro hψ
  have hw : AnalyticOnNhd ℝ w univ := by
    have hratio := hψ.deriv.neg.div hψ (fun x _ => (ψ₀pos x).ne')
    have heq : (fun x => -(deriv ψ₀ x) / ψ₀ x) = w := by
      funext x
      rw [(dψ₀ x).deriv]
      rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ (ψ₀pos x).ne']
    change AnalyticOnNhd ℝ (fun x => -(deriv ψ₀ x) / ψ₀ x) univ at hratio
    rwa [heq] at hratio
  have hid : w =ᶠ[𝓝 (0:ℝ)] id := by
    filter_upwards [Iio_mem_nhds (show (0:ℝ) < 2 by norm_num)] with x hx
    exact hw_out (.inl hx.le)
  have he := congrFun (hw.eq_of_eventuallyEq analyticOnNhd_id hid) (5/2)
  change w (5/2) = (5/2:ℝ) at he
  have hq : q (5/2) = (1/4:ℝ) := by norm_num [q]
  have hb : b (5/2) = (1/4:ℝ) ^ (5/2:ℝ) * (1/4) := by
    rw [b,hq, show (7/2:ℝ) = 5/2 + 1 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have hpos : 0 < (1/4:ℝ) ^ (5/2:ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  norm_num [w, f₁, f₂, f, b₁, b₂, hq, hb] at he

private theorem ψ₁_single_node : {x : ℝ | ψ₁ x = 0} = {0} := by
  ext x
  simp only [mem_ofPred_eq, mem_singleton_iff, ψ₁, mul_eq_zero, (ψ₀pos x).ne', or_false]
  by_cases hx : x ≤ 2
  · simp [f, (bump_zero (.inl hx)).1]
  · have hb := (bump_bounds x).1
    have hp : 0 < f x := by unfold f; linarith
    exact iff_of_false hp.ne' (by linarith)

private theorem turning (x : ℝ) : w x ^ 2 = 2 ↔ x = -Real.sqrt 2 ∨ x = Real.sqrt 2 := by
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hr₂ : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hr' : Real.sqrt 2 < 3/2 := by nlinarith
  by_cases hx : x ≤ 2 ∨ 3 ≤ x
  · rw [hw_out hx]
    conv_lhs => rw [← hr₂, sq_eq_sq_iff_eq_or_eq_neg, or_comm]
  · have h₂ : 2 ≤ x := le_of_not_ge fun h₂ => hx (.inl h₂)
    have h₃ : x ≤ 3 := le_of_not_ge fun h₃ => hx (.inr h₃)
    have hw := hw_in h₂ h₃
    constructor
    · intro h
      nlinarith [sq_nonneg (w x - 3/2)]
    · rintro (h | h) <;> linarith

private theorem eigen₀ (x : ℝ) :
    -deriv (deriv ψ₀) x + (w x ^ 2 - deriv w x) * ψ₀ x = 0 := by rw [(ddψ₀ x).deriv]; ring

private theorem eigen₁ (x : ℝ) :
    -deriv (deriv ψ₁) x + (w x ^ 2 - deriv w x) * ψ₁ x = 2 * ψ₁ x := by
  have hw : f₂ x + 2 * f x = w x * (2*f₁ x) := by
    rw [w, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (f₁pos x).ne')]
  rw [(ddψ₁ x).deriv, ψ₁]
  linear_combination -ψ₀ x * hw

open OMA.S_arxiv_2507_22381

private theorem w_eq_in_allowed (x : ℝ) (hx : x ∈ Ioo (-Real.sqrt 2) (Real.sqrt 2)) :
    w x ^ 2 < 2 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by nlinarith
  rw [hw_out (.inl (hx.2.le.trans hlt.le))]
  nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < Real.sqrt 2 + x by linarith [hx.1])]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_22381.main) := by
  intro h
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hz : {x ∈ (univ : Set ℝ) | ψ₁ x = 0} = {0} := by
    simpa using ψ₁_single_node
  have hdom : Level univ w ψ₀ ψ₁ 2 1 := by
    refine ⟨isOpen_univ, inferInstance, diff_w.differentiableOn, by norm_num, by decide,
      fun x _ => ⟨ψ₀pos x, (dψ₀ x).deriv⟩, ?_, ?_, ?_, ?_⟩
    · exact ⟨by simpa using ψ₀L2,
        fun x _ => ⟨(dψ₀ x).differentiableAt, (ddψ₀ x).differentiableAt⟩,
        fun x _ => by simpa using eigen₀ x⟩
    · exact ⟨by simpa using ψ₁L2,
        fun x _ => ⟨(dψ₁ x).differentiableAt, (ddψ₁ x).differentiableAt⟩,
        fun x _ => eigen₁ x⟩
    · rw [hz]
      exact finite_singleton _
    · rw [hz, Set.ncard_singleton]
  have he : ExactSWKB univ w 2 1 := by
    exact ⟨-Real.sqrt 2, mem_univ _, Real.sqrt 2, mem_univ _, by linarith,
      fun x _ => turning x, w_eq_in_allowed, by simpa using swkb_int⟩
  obtain ⟨family, k₀, _, _, ⟨p, weight, coord, _, ha, hb, heq⟩, _⟩ :=
    (h univ w ψ₀ ψ₁ 2 1 hdom).1 he
  have hfun : ψ₀ = fun x => weight x * p.eval (coord x) := funext fun x => (heq x (mem_univ x)).2
  apply ψ₀_not_analytic
  rw [hfun]
  have hp := (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p).comp hb (mapsTo_univ _ _)
  exact ha.mul hp
