import OMAStatements.S_mo_86873
import Mathlib

open OMA.S_mo_86873 Set Filter Topology NNReal
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_86873.main := by
  set E : ℝ → ℝ → ℝ := fun t x => Real.exp (2 * t) + Real.exp (-2 * x) * (Real.exp (2 * t) - 1)
    with hE
  have hE1 : ∀ t x : ℝ, 0 ≤ t → Real.exp (2 * t) ≤ E t x := by
    intro t x ht
    have : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have : 0 ≤ Real.exp (-2 * x) * (Real.exp (2 * t) - 1) :=
      mul_nonneg (Real.exp_pos _).le (by linarith)
    simp only [hE]; linarith
  have hEpos : ∀ t x : ℝ, 0 ≤ t → 0 < E t x := fun t x ht =>
    (Real.exp_pos _).trans_le (hE1 t x ht)
  set clock : ℝ × ℝ → ℝ := fun p => (1/2) * Real.log (E p.1 p.2) with hclock
  have hclock_ge : ∀ t x : ℝ, 0 ≤ t → t ≤ clock (t, x) := by
    intro t x ht
    simp only [hclock]
    have := Real.log_le_log (Real.exp_pos _) (hE1 t x ht)
    rw [Real.log_exp] at this
    linarith
  -- closed form of the time-changed flow
  have hform : ∀ t x : ℝ, 0 ≤ t →
      x + clock (t, x) = (1/2) * Real.log ((Real.exp (2 * x) + 1) * Real.exp (2 * t) - 1) := by
    intro t x ht
    have h1 : (Real.exp (2 * x) + 1) * Real.exp (2 * t) - 1 = Real.exp (2 * x) * E t x := by
      simp only [hE]
      have : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by rw [← Real.exp_add]; simp
      linear_combination (1 - Real.exp (2 * t)) * this
    rw [h1, Real.log_mul (Real.exp_pos _).ne' (hEpos t x ht).ne', Real.log_exp]
    simp only [hclock]
    ring
  have hpos2 : ∀ t x : ℝ, 0 ≤ t → 0 < (Real.exp (2 * x) + 1) * Real.exp (2 * t) - 1 := by
    intro t x ht
    have : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have := Real.exp_pos (2 * x)
    nlinarith
  set flow : ℝ≥0 → ℝ → ℝ := fun s x => x + s with hflow
  set changed : ℝ≥0 → ℝ → ℝ := fun t x => x + clock ((t : ℝ), x) with hchanged
  have hch : ∀ (t : ℝ≥0) x, changed t x =
      (1/2) * Real.log ((Real.exp (2 * x) + 1) * Real.exp (2 * (t:ℝ)) - 1) :=
    fun t x => hform t x t.2
  have hexpch : ∀ (t : ℝ≥0) x, Real.exp (2 * changed t x) =
      (Real.exp (2 * x) + 1) * Real.exp (2 * (t:ℝ)) - 1 := by
    intro t x
    rw [hch, show 2 * ((1:ℝ)/2 * Real.log ((Real.exp (2 * x) + 1) * Real.exp (2 * (t:ℝ)) - 1)) =
      Real.log ((Real.exp (2 * x) + 1) * Real.exp (2 * (t:ℝ)) - 1) by ring,
      Real.exp_log (hpos2 (t:ℝ) x t.2)]
  refine ⟨flow, clock, ⟨⟨fun x => by simp [hflow], fun s t x => by simp [hflow]; ring⟩, ?_⟩,
    ?_, ?_, changed, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- the translation flow is Feller
    intro f
    let tr : ℝ≥0 → ZeroAtInftyContinuousMap ℝ ℝ := fun t =>
      { toFun := fun x => f (x + t)
        continuous_toFun := (map_continuous f).comp (continuous_add_const _)
        zero_at_infty' := (f.zero_at_infty').comp
          ((Homeomorph.addRight ((t : ℝ))).map_cocompact.le) }
    refine ⟨tr, ?_, fun t x => rfl⟩
    rw [Metric.continuous_iff]
    intro b ε hε
    obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.mp
      (ZeroAtInftyContinuousMap.uniformContinuous f) (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun a hab => ?_⟩
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    have hle : dist (tr a).toBCF (tr b).toBCF ≤ ε / 2 := by
      refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x => ?_
      show dist (f (x + a)) (f (x + b)) ≤ ε / 2
      refine (hfδ ?_).le
      rw [NNReal.dist_eq] at hab
      rw [Real.dist_eq]
      simpa using hab
    linarith
  · -- smoothness of the clock
    have : ContDiff ℝ ∞ (fun p : ℝ × ℝ => E p.1 p.2) := by
      simp only [hE]; fun_prop
    exact contDiffOn_const.mul (this.contDiffOn.log fun p hp => (hEpos _ _ hp.1).ne')
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · simp [hclock, hE]
    · intro s t hst
      simp only [hclock]
      have hst' : (s:ℝ) < t := hst
      have h1 : E s x < E t x := by
        simp only [hE]
        have := Real.exp_lt_exp.mpr (show 2 * (s:ℝ) < 2 * t by linarith)
        have := Real.exp_pos (-2 * x)
        nlinarith
      have := Real.log_lt_log (hEpos _ _ s.2) h1
      exact mul_lt_mul_of_pos_left this (show (0:ℝ) < 1/2 by norm_num)
    · refine tendsto_atTop_mono (fun t => hclock_ge t x t.2) ?_
      exact NNReal.tendsto_coe_atTop.mpr tendsto_id
  · intro t x
    refine ⟨⟨clock ((t:ℝ), x), (t.2.trans (hclock_ge t x t.2))⟩, rfl, rfl⟩
  · intro x
    simp [hchanged, hclock, hE]
  · intro s t x
    have key : Real.exp (2 * changed (s + t) x) = Real.exp (2 * changed t (changed s x)) := by
      rw [hexpch, hexpch, hexpch, NNReal.coe_add]
      rw [show 2 * ((s:ℝ) + t) = 2 * s + 2 * t by ring, Real.exp_add]
      ring
    have := Real.exp_injective key
    linarith
  · intro t
    have : changed t = fun x =>
        (1/2) * Real.log ((Real.exp (2 * x) + 1) * Real.exp (2 * (t:ℝ)) - 1) := funext (hch t)
    rw [this]
    refine continuous_const.mul (Continuous.log (by fun_prop) fun x => (hpos2 (t:ℝ) x t.2).ne')
  · -- the time-changed flow is not Feller: points come in from -∞ in finite time
    rintro ⟨-, H⟩
    set c : ℝ := (1/2) * Real.log (Real.exp 2 - 1) with hc
    let f : ZeroAtInftyContinuousMap ℝ ℝ :=
      { toFun := fun x => (1 + (x - c) ^ 2)⁻¹
        continuous_toFun := by
          refine Continuous.inv₀ (by fun_prop) fun x => by positivity
        zero_at_infty' := by
          have h1 : Tendsto (fun x : ℝ => 1 + (x - c) ^ 2) (cocompact ℝ) atTop := by
            have h2 : Tendsto (fun x : ℝ => x - c) (cocompact ℝ) (cocompact ℝ) :=
              (Homeomorph.subRight c).map_cocompact.le
            have h3 := tendsto_norm_cocompact_atTop.comp h2
            refine tendsto_atTop_mono (fun x => ?_) h3
            simp only [Function.comp, Real.norm_eq_abs]
            nlinarith [abs_nonneg (x - c), sq_abs (x - c)]
          exact tendsto_inv_atTop_zero.comp h1 }
    obtain ⟨orbit, -, horbit⟩ := H f
    have hlim0 : Tendsto (orbit 1) atBot (𝓝 0) :=
      (orbit 1).zero_at_infty'.mono_left atBot_le_cocompact
    have hlimc : Tendsto (orbit 1) atBot (𝓝 (f c)) := by
      have hfun : (orbit 1 : ℝ → ℝ) = fun x => f (changed 1 x) := funext fun x => horbit 1 x
      rw [hfun]
      have hcont : Tendsto (changed 1) atBot (𝓝 c) := by
        have e : changed 1 = (fun u => (1/2) * Real.log ((u + 1) * Real.exp 2 - 1)) ∘
            (fun x => Real.exp (2 * x)) := by
          funext x; rw [hch]; simp
        rw [e]
        have hu : Tendsto (fun x : ℝ => Real.exp (2 * x)) atBot (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num))
        have hg : ContinuousAt (fun u : ℝ => (1/2) * Real.log ((u + 1) * Real.exp 2 - 1)) 0 := by
          refine continuousAt_const.mul (ContinuousAt.log (by fun_prop) ?_)
          have := Real.add_one_lt_exp (show (2:ℝ) ≠ 0 by norm_num)
          norm_num; linarith
        have := hg.tendsto.comp hu
        simpa [hc] using this
      exact ((map_continuous f).tendsto c).comp hcont
    have := tendsto_nhds_unique hlimc hlim0
    have hfc : f c = 1 := by simp [f]
    rw [hfc] at this
    exact one_ne_zero this
