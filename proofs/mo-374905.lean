import OMAStatements.S_mo_374905
import Mathlib

-- Problem: mo-374905
-- Upstream: https://mathoverflow.net/questions/374905
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory Set Filter
open scoped Topology ContDiff


namespace OMA.Aux_mo_374905

open OMA.S_mo_374905

private noncomputable def fstL : State →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
private noncomputable def sndL : State →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem linear_smooth : ContDiff ℝ ∞ linearFlux := by
  unfold linearFlux
  fun_prop

private theorem linear_hyperbolic (p : State) : StrictHyperbolic (fderiv ℝ linearFlux p) := by
  have h : HasFDerivAt linearFlux ((0 : State →L[ℝ] ℝ).prod sndL) p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk sndL.hasFDerivAt
  rw [h.fderiv]
  refine ⟨0, 1, zero_lt_one, ⟨(1, 0), by simp, ?_⟩, ⟨(0, 1), by simp, ?_⟩⟩
  · simp [sndL]
  · simp [sndL]

private theorem flux_smooth : ContDiff ℝ ∞ flux := by
  unfold flux
  fun_prop

private noncomputable def fluxL (a b : ℝ) : State →L[ℝ] State :=
  (a • fstL + b • sndL).prod 0

private theorem fluxL_apply (a b : ℝ) (q : State) : fluxL a b q = (a * q.1 + b * q.2, 0) := by
  simp [fluxL, fstL, sndL]

private theorem flux_derivative (p : State) :
    fderiv ℝ flux p = fluxL (p.1 ^ 2 + p.2 ^ 2) (2 * p.1 * p.2 + 1) := by
  have h₁ : HasFDerivAt (fun q : State => q.1) fstL p := fstL.hasFDerivAt
  have h₂ : HasFDerivAt (fun q : State => q.2) sndL p := sndL.hasFDerivAt
  have h := ((((h₁.pow 3).mul_const (3 : ℝ)⁻¹).add (h₁.mul (h₂.pow 2))).add h₂).prodMk
    (hasFDerivAt_const (0 : ℝ) p)
  have heq : flux = fun q : State => (q.1^3 * (3 : ℝ)⁻¹ + q.1*q.2^2 + q.2, 0) := by
    funext q
    simp [flux, div_eq_mul_inv]
  change HasFDerivAt (fun q : State => (q.1^3 * (3 : ℝ)⁻¹ + q.1*q.2^2 + q.2, (0 : ℝ))) _ p at h
  rw [← heq] at h
  rw [h.fderiv]
  apply ContinuousLinearMap.ext
  intro q
  apply Prod.ext
  · simp [fluxL, fstL, sndL]
    ring
  · simp [fluxL]

private theorem flux_hyperbolic (p : State) :
    StrictHyperbolic (fderiv ℝ flux p) ↔ p ≠ 0 := by
  rw [flux_derivative]
  by_cases hp : p = 0
  · subst p
    simp only [ne_eq, not_true_eq_false, iff_false]
    rintro ⟨a, b, hab, ⟨u, hu, he⟩, ⟨v, hv, hf⟩⟩
    have hz (c : ℝ) (q : State) (hq : q ≠ 0)
        (h : fluxL ((0 : State).1 ^ 2 + (0 : State).2 ^ 2)
          (2 * (0 : State).1 * (0 : State).2 + 1) q = c • q) : c = 0 := by
      rw [fluxL_apply] at h
      have hs := congrArg Prod.snd h
      have ht := congrArg Prod.fst h
      simp at hs ht
      by_contra hc
      have hq₂ : q.2 = 0 := hs.resolve_left hc
      have hq₁ : q.1 = 0 := (mul_eq_zero.mp (by simpa [hq₂] using ht.symm)).resolve_left hc
      exact hq (Prod.ext hq₁ hq₂)
    rw [hz a u hu he, hz b v hv hf] at hab
    exact (lt_irrefl (0 : ℝ)) hab
  · refine ⟨fun _ => hp, fun _ => ?_⟩
    let a := p.1 ^ 2 + p.2 ^ 2
    let b := 2 * p.1 * p.2 + 1
    have ha : 0 < a := by
      rcases eq_or_ne p.1 0 with h | h
      · have : p.2 ≠ 0 := fun h₂ => hp (Prod.ext h h₂)
        dsimp [a]
        nlinarith [sq_pos_of_ne_zero this]
      · dsimp [a]
        nlinarith [sq_pos_of_ne_zero h, sq_nonneg p.2]
    change StrictHyperbolic (fluxL a b)
    refine ⟨0, a, ha, ⟨(-b, a), ?_, ?_⟩, ⟨(1, 0), by simp, ?_⟩⟩
    · intro h
      exact ha.ne' (congrArg Prod.snd h)
    · rw [fluxL_apply]
      simp
      ring
    · rw [fluxL_apply]
      simp

private theorem initial_support {d : ℝ} (hd : 0 < d) :
    tsupport (initial d) = Icc (-1 : ℝ) 1 := by
  have hs : Function.support (initial d) = Ioc (-1 : ℝ) 1 := by
    ext x
    by_cases h : x ∈ Ioc (-1 : ℝ) 1 <;> simp [Function.mem_support, initial, h, hd.ne']
  rw [tsupport, hs, closure_Ioc (by norm_num : (-1 : ℝ) ≠ 1)]

-- The interval indicator is the difference of two increasing steps.
private noncomputable def step (a d x : ℝ) : ℝ := if a < x then d else 0

private theorem step_mono {a d : ℝ} (hd : 0 ≤ d) : Monotone (step a d) := by
  intro x y h
  by_cases hx : a < x
  · simp [step, hx, hx.trans_le h]
  · by_cases hy : a < y <;> simp [step, hx, hy, hd]

private theorem step_range {a d x : ℝ} (hd : 0 ≤ d) : step a d x ∈ Icc 0 d := by
  by_cases h : a < x <;> simp [step, h, hd]

private theorem initial_step (d x : ℝ) : (initial d x).2 = step (-1) d x - step 1 d x := by
  by_cases h₁ : -1 < x
  · by_cases h₂ : 1 < x
    · have h : x ∉ Ioc (-1 : ℝ) 1 := fun hx => h₂.not_ge hx.2
      simp [initial, h, step, h₁, h₂]
    · have h : x ∈ Ioc (-1 : ℝ) 1 := ⟨h₁, le_of_not_gt h₂⟩
      simp [initial, h, step, h₁, h₂]
  · have h : x ∉ Ioc (-1 : ℝ) 1 := fun hx => h₁ hx.1
    have h₂ : ¬ (1 : ℝ) < x := fun h₂ => h₁ (by linarith)
    simp [initial, h, step, h₁, h₂]

private theorem initial_variation {d : ℝ} (hd : 0 < d) :
    eVariationOn (initial d) univ ≤ ENNReal.ofReal (2 * d) := by
  unfold eVariationOn
  refine iSup_le ?_
  rintro ⟨n, u, hu, _⟩
  let g : ℝ → ℝ := fun x => step (-1) d x + step 1 d x
  have hg (x y : ℝ) (hxy : x ≤ y) :
      edist (initial d y) (initial d x) ≤ ENNReal.ofReal (g y - g x) := by
    have h₁ := step_mono (a := -1) hd.le hxy
    have h₂ := step_mono (a := 1) hd.le hxy
    rw [edist_dist, dist_eq_norm, Prod.norm_def]
    change ENNReal.ofReal (max ‖(0 : ℝ) - 0‖ ‖(initial d y).2 - (initial d x).2‖) ≤ _
    rw [sub_self, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs, initial_step, initial_step]
    apply ENNReal.ofReal_le_ofReal
    dsimp [g]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (g (u (i + 1)) - g (u i)) := by
      apply Finset.sum_le_sum
      intro i _
      exact hg _ _ (hu (Nat.le_succ i))
    _ = ENNReal.ofReal (g (u n) - g (u 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg, Finset.sum_range_sub (fun k => g (u k)) n]
      intro i _
      exact sub_nonneg.mpr (add_le_add (step_mono hd.le (hu (Nat.le_succ i)))
        (step_mono hd.le (hu (Nat.le_succ i))))
    _ ≤ ENNReal.ofReal (2 * d) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp [g]
      linarith [(step_range (a := -1) (x := u n) hd.le).2,
        (step_range (a := 1) (x := u n) hd.le).2,
        (step_range (a := -1) (x := u 0) hd.le).1,
        (step_range (a := 1) (x := u 0) hd.le).1]

-- Center the heat kernel outside the interval so its initial trace vanishes there.
private noncomputable def heat (t x : ℝ) : ℝ :=
  Real.exp (-(x - 2) ^ 2 / (4 * t)) / Real.sqrt t

private theorem heat_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heat s x) (((x - 2)^2 / (4*t^2) - 1/(2*t)) * heat t x) t := by
  have h₀ : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hs := Real.sq_sqrt ht.le
  have h₁ := (hasDerivAt_const t (-(x - 2)^2 : ℝ)).div
    ((hasDerivAt_id t).const_mul 4) (by positivity)
  have h₂ := h₁.exp.div (Real.hasDerivAt_sqrt ht.ne') h₀.ne'
  change HasDerivAt (fun s => heat s x) _ t at h₂
  convert h₂ using 1
  simp only [heat, Pi.div_apply, id_eq, zero_mul, mul_one, zero_sub, neg_mul, neg_neg]
  field_simp [ht.ne', h₀.ne']
  rw [hs]
  ring

private theorem heat_space (t x : ℝ) :
    HasDerivAt (heat t) (-(x - 2) / (2*t) * heat t x) x := by
  have h₁ := (((hasDerivAt_id x).sub_const 2).pow 2).neg.div_const (4*t)
  have h₂ := h₁.exp.div_const (Real.sqrt t)
  change HasDerivAt (heat t) _ x at h₂
  convert h₂ using 1
  simp only [heat, Pi.neg_apply, Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
  ring

private theorem heat_space₂ {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (deriv (heat t)) (((x - 2)^2/(4*t^2) - 1/(2*t)) * heat t x) x := by
  have h₁ := (((hasDerivAt_id x).sub_const 2).neg.div_const (2*t)).mul (heat_space t x)
  have hfun : deriv (heat t) = fun y => -(y - 2)/(2*t) * heat t y :=
    funext fun y => (heat_space t y).deriv
  rw [hfun]
  change HasDerivAt (fun y => -(y - 2)/(2*t) * heat t y) _ x at h₁
  convert h₁ using 1
  change _ = -1/(2*t) * heat t x + (-(x-2)/(2*t)) * (-(x-2)/(2*t) * heat t x)
  field_simp [ht.ne']
  ring

private theorem heat_trace {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun t => heat t x) (𝓝[>] 0) (𝓝 0) := by
  have hx₂ : 0 < (x - 2)^2 := sq_pos_of_ne_zero (by linarith [hx.2])
  have htend : Tendsto (fun t : ℝ => 4 * Real.sqrt t / (x - 2)^2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => 4 * Real.sqrt t / (x - 2)^2) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousAt.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
  · exact Eventually.of_forall fun _ => div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht₀ := Real.sqrt_pos.2 ht
    have ht₂ := Real.sq_sqrt ht.le
    have hpos : 0 < (x - 2)^2 / (4*t) := by positivity
    have he : (x - 2)^2 / (4*t) ≤ Real.exp ((x - 2)^2/(4*t)) := by
      linarith [Real.add_one_le_exp ((x - 2)^2/(4*t))]
    have hb : Real.exp (-(x - 2)^2 / (4*t)) ≤ 4*t / (x - 2)^2 := by
      simpa only [neg_div, Real.exp_neg, inv_div] using inv_anti₀ hpos he
    calc
      heat t x ≤ (4*t / (x - 2)^2) / Real.sqrt t :=
        div_le_div_of_nonneg_right hb ht₀.le
      _ = 4 * Real.sqrt t / (x - 2)^2 := by
        field_simp [ht₀.ne', hx₂.ne']
        rw [ht₂]

private theorem interval_pair :
    ∃ U V : ℝ → ℝ → State, IntervalSolution U ∧ IntervalSolution V ∧ U 1 0 ≠ V 1 0 := by
  let U : ℝ → ℝ → State := fun t x => (heat t x, 0)
  let V : ℝ → ℝ → State := fun _ _ => 0
  refine ⟨U, V, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t x ht _
    change (deriv (fun s => heat s x) t = deriv (deriv (heat t)) x) ∧ _
    exact ⟨(heat_time ht x).deriv.trans (heat_space₂ ht x).deriv.symm, by simp [U]⟩
  · intro t x ht _
    exact ⟨(heat_time ht x).differentiableAt, differentiableAt_const _,
      (heat_space₂ ht x).differentiableAt, by simp [U], (heat_space t x).differentiableAt,
      differentiableAt_const _⟩
  · intro x hx
    refine ⟨by simp [U, heat], ?_⟩
    have hzero : (0 : State) = ((0 : ℝ), (0 : ℝ)) := rfl
    rw [hzero]
    exact (heat_trace hx).prodMk_nhds tendsto_const_nhds
  · intro t x ht hx
    simp [V]
  · intro t x ht hx
    simp [V]
  · intro x hx
    simp [V]
  · intro h
    have hc : heat 1 0 = 0 := congrArg Prod.fst h
    have hp : 0 < heat 1 0 := by unfold heat; positivity
    exact hp.ne' hc

-- An integrable function of bounded variation has zero limit at infinity.
private theorem norm_le_of_variation {f : ℝ → State} {B : ℝ} (hB : 0 ≤ B)
    (hi : Integrable f) (hv : eVariationOn f univ ≤ ENNReal.ofReal B) (x : ℝ) :
    ‖f x‖ ≤ B := by
  have hbv : BoundedVariationOn f univ := ne_of_lt (hv.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨l, hl⟩ := hbv.exists_tendsto_atTop
  have ht : Tendsto f atTop (𝓝 l) := by simpa using hl
  have hz : l = 0 := by
    apply IntegrableAtFilter.eq_zero_of_tendsto ⟨univ, univ_mem, hi.integrableOn⟩ _ ht
    intro s hs
    obtain ⟨b, hb⟩ := mem_atTop_sets.1 hs
    rw [← top_le_iff, ← Real.volume_Ici (a := b)]
    exact measure_mono hb
  rw [hz] at ht
  have hlim : Tendsto (fun y => dist (f x) (f y)) atTop (𝓝 (dist (f x) 0)) :=
    tendsto_const_nhds.dist ht
  rw [dist_zero_right] at hlim
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun y => by
    rw [← ENNReal.ofReal_le_ofReal_iff hB, ← edist_dist]
    exact (eVariationOn.edist_le f (mem_univ x) (mem_univ y)).trans hv

private theorem pairing_norm_le {f ψ : ℝ → ℝ} {B : ℝ}
    (hψ : Integrable ψ) (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖pairing f ψ‖ ≤ B * (∫ x, ‖ψ x‖) := by
  calc
    _ ≤ ∫ x, B * ‖ψ x‖ := by
      apply MeasureTheory.norm_integral_le_of_norm_le (hψ.norm.const_mul B)
      exact Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

private theorem paired_integrable {f ψ : ℝ → ℝ} {B : ℝ} (hm : Measurable f)
    (hψm : Measurable ψ) (hψ : Integrable ψ) (hf : ∀ x, ‖f x‖ ≤ B) :
    Integrable (fun x => f x * ψ x) := by
  apply (hψ.norm.const_mul B).mono' (hm.mul hψm).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    change ‖f x * ψ x‖ ≤ B * ‖ψ x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)

private noncomputable def nonlinear (p : State) : ℝ := p.1 ^ 3 / 3 + p.1 * p.2 ^ 2

private theorem nonlinear_cont : Continuous nonlinear := by
  unfold nonlinear
  fun_prop

private theorem nonlinear_bound {p : State} {B : ℝ} (hB : 0 ≤ B) (hp : ‖p‖ ≤ B) :
    ‖nonlinear p‖ ≤ 2 * B^3 := by
  rw [Prod.norm_def, max_le_iff] at hp
  have h₁ := pow_le_pow_left₀ (norm_nonneg p.1) hp.1 3
  have h₂ := pow_le_pow_left₀ (norm_nonneg p.2) hp.2 2
  have h₃ := mul_le_mul hp.1 h₂ (pow_nonneg (norm_nonneg p.2) _) hB
  calc
    _ ≤ ‖p.1 ^ 3 / 3‖ + ‖p.1 * p.2 ^ 2‖ := norm_add_le _ _
    _ = ‖p.1‖^3 / 3 + ‖p.1‖ * ‖p.2‖^2 := by simp [norm_div, norm_mul, norm_pow]
    _ ≤ _ := by nlinarith [pow_nonneg hB 3]

private theorem bump_mass {r : ℝ} (φ : ContDiffBump (1 : ℝ)) (hr : φ.rOut = r)
    (hφ : Integrable (φ : ℝ → ℝ)) : (∫ x, ‖φ x‖) ≤ 2*r := by
  have hm : Integrable ((Icc (1-r) (1+r)).indicator (fun _ : ℝ => (1 : ℝ))) :=
    (integrableOn_const (isCompact_Icc.measure_lt_top (μ := volume)).ne).integrable_indicator
      measurableSet_Icc
  have hr' : 0 < r := hr ▸ φ.rOut_pos
  calc
    _ ≤ ∫ x, (Icc (1-r) (1+r)).indicator (fun _ => (1 : ℝ)) x := by
      apply integral_mono hφ.norm hm
      intro x
      by_cases hx : x ∈ Icc (1-r) (1+r)
      · simpa [hx, Real.norm_eq_abs, abs_of_nonneg φ.nonneg] using φ.le_one (x := x)
      · have hx' : r ≤ dist x 1 := by
          rw [Real.dist_eq, le_abs]
          simp only [mem_Icc, not_and_or, not_le] at hx
          rcases hx with h | h
          · right; linarith
          · left; linarith
        have hz : φ x = 0 := φ.zero_of_le_dist (by rwa [hr])
        change ‖φ x‖ ≤ _
        rw [hz, norm_zero, indicator_of_notMem hx]
    _ = 2*r := by
      rw [integral_indicator_const 1 measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
        smul_eq_mul, mul_one]
      ring

private theorem initial_pairing {d : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hleft : φ (-1) = 0) (hright : φ 1 = 1) :
    pairing (fun x => (initial d x).2) (deriv φ) = d := by
  have heq : (fun x => (initial d x).2 * deriv φ x) =
      (Ioc (-1 : ℝ) 1).indicator (fun x => d * deriv φ x) := by
    funext x
    by_cases h : x ∈ Ioc (-1 : ℝ) 1 <;> simp [initial, h]
  have hc : ContDiff ℝ ∞ (deriv φ) := hφ.deriv' (n := ∞)
  rw [pairing, heq, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hφ.differentiable (by simp) x) (hc.continuous.intervalIntegrable (-1) 1),
    hleft, hright, sub_zero, mul_one]

private theorem small_variation_obstruction (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ d ∈ Ioo (0 : ℝ) ε, ¬ ∃ U : ℝ → ℝ → State, WeakSolution d U ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Integrable (U t) ∧
        eVariationOn (U t) univ ≤ ENNReal.ofReal (C * (2 * d)) := by
  let M := 2*C
  have hM : 0 < M := by dsimp [M]; positivity
  let r := 1 / (8*(M+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hMr : 8*(M+1)*r = 1 := by
    dsimp [r]
    field_simp
  have hrBound : 2*M*r ≤ 1/4 := by nlinarith
  have hrSmall : r ≤ 1 := by nlinarith [mul_pos hM hr]
  -- Localize at the right endpoint of the initial jump.
  let φ : ContDiffBump (1 : ℝ) := ⟨r/2, r, by linarith, by linarith⟩
  let ψ := deriv (φ : ℝ → ℝ)
  have hφ : ContDiff ℝ ∞ (φ : ℝ → ℝ) := φ.contDiff
  have hψ : ContDiff ℝ ∞ ψ := hφ.deriv' (n := ∞)
  have hiφ : Integrable (φ : ℝ → ℝ) := hφ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hcψ : HasCompactSupport ψ := φ.hasCompactSupport.deriv
  have hiψ : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hcψ
  have hmφ : (∫ x, ‖φ x‖) ≤ 2*r := bump_mass φ rfl hiφ
  have hleft : φ (-1) = 0 := by
    apply φ.zero_of_le_dist
    change r ≤ dist (-1 : ℝ) 1
    rw [Real.dist_eq]
    norm_num
    linarith
  have hright : φ 1 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  let K := ∫ x, ‖ψ x‖
  have hK : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  let A := 8 * M^3 * (K + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  let d := min (ε/2) (min 1 (1/A))
  have hd : 0 < d := by dsimp [d]; positivity
  have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
  have hd₁ : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hdA : d * A ≤ 1 := (le_div_iff₀ hA).mp ((min_le_right _ _).trans (min_le_right _ _))
  let B := M*d
  have hB : 0 < B := by dsimp [B]; positivity
  have hd₂ : d^2 ≤ d := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
  have herror : 2*B^3*K ≤ d/4 := by
    have hb : 8*M^3*K*d ≤ 1 := by
      calc
        _ ≤ A*d := by apply mul_le_mul_of_nonneg_right _ hd.le; dsimp [A]; nlinarith [pow_nonneg hM.le 3]
        _ ≤ 1 := by rwa [mul_comm]
    have hb' := mul_le_mul_of_nonneg_left hd₂ (show 0 ≤ 8*M^3*K by positivity)
    have hb'' := mul_le_mul_of_nonneg_right (hb'.trans hb) hd.le
    dsimp [B]
    nlinarith
  refine ⟨d, ⟨hd, hdε⟩, ?_⟩
  rintro ⟨U, hU, hvar⟩
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : ‖U t x‖ ≤ B := by
    apply norm_le_of_variation hB.le (hvar t ht).1
    convert (hvar t ht).2 using 2
    dsimp [B, M]
    ring
  have hn₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : ‖(U t x).1‖ ≤ B :=
    (le_max_left _ _).trans (hnorm t ht x)
  have hn₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : ‖(U t x).2‖ ≤ B :=
    (le_max_right _ _).trans (hnorm t ht x)
  let N := fun t => pairing (fun x => nonlinear (U t x)) ψ
  let F := fun t => pairing (fun x => (flux (U t x)).1) ψ
  have hN (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖N t‖ ≤ d/4 :=
    (pairing_norm_le hiψ fun x => nonlinear_bound hB.le (hnorm t ht x)).trans herror
  -- Testing the second component against the derivative of the bump gives exactly d.
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F t = N t + d := by
    have hu : Measurable (U t) := hU.1.comp (measurable_const.prodMk measurable_id)
    have hiN : Integrable (fun x => nonlinear (U t x) * ψ x) :=
      paired_integrable (nonlinear_cont.measurable.comp hu) hψ.continuous.measurable hiψ
        (fun x => nonlinear_bound hB.le (hnorm t ht x))
    have hiV := paired_integrable hu.snd hψ.continuous.measurable hiψ (hn₂ t ht)
    have hv := (hU.2 t ht ψ hψ hcψ).2
    rw [initial_pairing hφ hleft hright] at hv
    change (∫ x, (nonlinear (U t x) + (U t x).2) * ψ x) = N t + d
    simp_rw [add_mul]
    rw [integral_add hiN hiV]
    exact congrArg (N t + ·) hv
  have hFm : StronglyMeasurable F := by
    have hm : Measurable (fun z : ℝ × ℝ => (flux (U z.1 z.2)).1 * ψ z.2) :=
      (flux_smooth.continuous.measurable.comp hU.1).fst.mul
        (hψ.continuous.measurable.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'
  have hFi : IntervalIntegrable F volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hfin : volume (Ioc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Ioc]
    apply Measure.integrableOn_of_bounded hfin hFm.aestronglyMeasurable
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [hF t ht']
    exact (norm_add_le _ _).trans (add_le_add (hN t ht') (le_of_eq (abs_of_pos hd)))
  have hlower : 3*d/4 ≤ ∫ t in (0 : ℝ)..1, F t := by
    have h := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (c := 3*d/4)) hFi (fun t ht => show 3*d/4 ≤ F t from by
        have he : |N t| ≤ d/4 := hN t ht
        rw [hF t ht]
        linarith [(abs_le.mp he).1])
    simpa using h
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have heq := (hU.2 1 h1 φ hφ φ.hasCompactSupport).1
  change pairing (fun x => (U 1 x).1) φ = ∫ t in (0 : ℝ)..1, F t at heq
  have hupper : ‖pairing (fun x => (U 1 x).1) φ‖ ≤ d/4 := by
    calc
      _ ≤ B * (∫ x, ‖φ x‖) := pairing_norm_le hiφ (hn₁ 1 h1)
      _ ≤ B * (2*r) := mul_le_mul_of_nonneg_left hmφ hB.le
      _ ≤ d/4 := by
        have hr' := mul_le_mul_of_nonneg_right hrBound hd.le
        dsimp [B]
        linarith only [show M*d*(2*r) = (2*M*r)*d by ring, hr']
  rw [← heq] at hlower
  have hu : |pairing (fun x => (U 1 x).1) φ| ≤ d/4 := hupper
  linarith [(abs_le.mp hu).2]

end OMA.Aux_mo_374905

theorem OMA.solution : type_of% @OMA.S_mo_374905.main := by
  open OMA.Aux_mo_374905 in
  exact ⟨⟨linear_smooth, linear_hyperbolic, interval_pair⟩,
    ⟨flux_smooth, flux_hyperbolic, fun _ hd => ⟨initial_support hd, initial_variation hd⟩,
      small_variation_obstruction⟩⟩
