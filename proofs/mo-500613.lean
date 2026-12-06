import OMAStatements.S_mo_500613

open scoped Manifold
open Complex Set Real

namespace OMA.Cex
universe u
abbrev Plane := OMA.S_mo_500613.Plane

noncomputable def E : ℂ ≃L[ℝ] Plane := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

abbrev MS := ULift.{u} ℂ

noncomputable def dev (z : MS) : Plane := E (exp z.down)

lemma dev_cont : Continuous (dev : MS.{u} → Plane) :=
  E.continuous.comp (continuous_exp.comp continuous_uliftDown)

lemma dev_open : IsOpenMap (dev : MS.{u} → Plane) :=
  E.toHomeomorph.isOpenMap.comp (isOpenMap_exp.comp Homeomorph.ulift.isOpenMap)

def strip (c : ℝ) : Set MS.{u} := {z | z.down.im ∈ Ioo (c - π) (c + π)}

lemma strip_open (c : ℝ) : IsOpen (strip.{u} c) :=
  isOpen_Ioo.preimage (continuous_im.comp continuous_uliftDown)

lemma injOn_strip (c : ℝ) : InjOn dev (strip.{u} c) := by
  intro x hx y hy h
  have : exp x.down = exp y.down := E.injective h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 this
  have him : x.down.im = y.down.im + n * (2*π) := by rw [hn]; simp
  simp only [strip, mem_setOf_eq, mem_Ioo] at hx hy
  have h1 : (n:ℝ) * (2*π) < 2 * π := by linarith
  have h2 : -(2 * π) < (n:ℝ) * (2*π) := by linarith
  have hp := Real.pi_pos
  have h3 : (n:ℝ) < 1 := by nlinarith
  have h4 : (-1:ℝ) < n := by nlinarith
  have : n = 0 := by
    have : n < 1 := by exact_mod_cast h3
    have : -1 < n := by exact_mod_cast h4
    omega
  subst this
  apply ULift.ext
  simpa using hn

instance : Nonempty MS.{u} := ⟨⟨0⟩⟩

noncomputable def chart (c : ℝ) : OpenPartialHomeomorph MS.{u} Plane :=
  OpenPartialHomeomorph.ofContinuousOpen ((injOn_strip c).toPartialEquiv dev (strip c))
    dev_cont.continuousOn dev_open (strip_open c)

@[simp] lemma chart_apply (c : ℝ) (z : MS.{u}) : chart c z = dev z := rfl
@[simp] lemma chart_source (c : ℝ) : (chart.{u} c).source = strip c := rfl

noncomputable instance : ChartedSpace Plane MS.{u} where
  atlas := range chart
  chartAt z := chart z.down.im
  mem_chart_source z := by
    show z ∈ strip _
    simp [strip, Real.pi_pos]
  chart_mem_atlas z := mem_range_self _


lemma chartAt_eq (z : MS.{u}) : chartAt Plane z = chart z.down.im := rfl

lemma affine : OMA.S_mo_500613.HasAffineTransitions MS.{u} := by
  intro e he e' he'
  refine ⟨ContinuousAffineEquiv.refl ℝ Plane, ?_⟩
  obtain ⟨c, rfl⟩ := he
  obtain ⟨c', rfl⟩ := he'
  intro x hx
  have hx' : x ∈ (chart.{u} c).target := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hx
    exact hx.1
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, chart_apply,
    ContinuousAffineEquiv.refl_apply]
  rw [← chart_apply c]
  exact (chart c).right_inv hx'

lemma mfd_curve (γ : ℝ → MS.{u}) (t : ℝ) (v : Plane) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight v) ↔
      ContinuousAt γ t ∧ HasDerivAt (dev ∘ γ) v t := by
  unfold HasMFDerivAt
  simp only [writtenInExtChartAt, extChartAt, chartAt_eq, mfld_simps]
  rw [hasDerivAt_iff_hasFDerivAt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, hasFDerivWithinAt_univ.1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, hasFDerivWithinAt_univ.2 h2⟩

lemma mfd_chart (x y : MS.{u}) (hy : y ∈ (chartAt Plane x).source) :
    HasMFDerivAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (chartAt Plane x) y (ContinuousLinearMap.id ℝ Plane) := by
  refine ⟨(chartAt Plane x).continuousAt hy, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, chartAt_eq, mfld_simps]
  apply hasFDerivWithinAt_univ.2
  apply (hasFDerivAt_id _).congr_of_eventuallyEq
  have : (chart.{u} y.down.im).target ∈ nhds (dev y) := by
    apply (chart y.down.im).open_target.mem_nhds
    rw [← chart_apply y.down.im]
    exact (chart _).map_source (mem_chart_source Plane y)
  filter_upwards [this] with p hp
  simp only [Function.comp_apply, chart_apply, id]
  rw [← chart_apply y.down.im]
  exact (chart _).right_inv hp


lemma E_apply0 (z : ℂ) : (E z) 0 = z.re := by
  simp [E, Complex.orthonormalBasisOneI_repr_apply]
lemma E_apply1 (z : ℂ) : (E z) 1 = z.im := by
  simp [E, Complex.orthonormalBasisOneI_repr_apply]

noncomputable def Vc (w : ℂ) : ℂ := I * (w - 3) + (w - 3) * ((1 - normSq (w - 3) : ℝ) : ℂ)

noncomputable def Xf (y : MS.{u}) : TangentSpace 𝓘(ℝ, Plane) y := E (Vc (exp y.down))

noncomputable def poly : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i =>
  if i = 0 then
    -(MvPolynomial.X 1) + (MvPolynomial.X 0 - 3) * (1 - (MvPolynomial.X 0 - 3)^2 - (MvPolynomial.X 1)^2)
  else
    (MvPolynomial.X 0 - 3) + MvPolynomial.X 1 * (1 - (MvPolynomial.X 0 - 3)^2 - (MvPolynomial.X 1)^2)

lemma polyField : OMA.S_mo_500613.IsPolynomialVectorField Xf.{u} := by
  intro x
  refine ⟨(chartAt Plane x).source, (chartAt Plane x).open_source, mem_chart_source Plane x,
    subset_rfl, poly, ?_⟩
  intro y hy
  refine ⟨ContinuousLinearMap.id ℝ Plane, mfd_chart x y hy, ?_⟩
  intro i
  simp only [ContinuousLinearMap.id_apply, chartAt_eq, chart_apply, Xf, dev]
  fin_cases i
  · simp [poly, E_apply0, E_apply1, Vc, normSq_apply]; ring_nf; simp
  · simp [poly, E_apply0, E_apply1, Vc, normSq_apply]; ring_nf; simp


lemma curve_iff (γ : ℝ → MS.{u}) : IsMIntegralCurve γ Xf ↔
    ∀ t, ContinuousAt γ t ∧ HasDerivAt (fun s => exp (γ s).down) (Vc (exp (γ t).down)) t := by
  unfold IsMIntegralCurve
  refine forall_congr' fun t => ?_
  refine (mfd_curve γ t (Xf (γ t))).trans ?_
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · have := (E.symm : Plane →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t h
    simpa [Function.comp_def, dev, Xf] using this
  · have := (E : ℂ →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt t h
    simpa [Function.comp_def, dev, Xf] using this

noncomputable def wk (t : ℝ) : ℂ := 3 + exp (t * I)

lemma wk_re (t : ℝ) : 2 ≤ (wk t).re := by
  simp only [wk, add_re, exp_ofReal_mul_I_re]
  norm_num
  linarith [Real.neg_one_le_cos t]

lemma wk_slit (t : ℝ) : wk t ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (by linarith [wk_re t]))

lemma wk_ne (t : ℝ) : wk t ≠ 0 := slitPlane_ne_zero (wk_slit t)

noncomputable def gk (k : ℤ) (t : ℝ) : MS.{u} := ⟨log (wk t) + (k : ℂ) * (2 * π * I)⟩

lemma exp_gk (k : ℤ) (t : ℝ) : exp (gk.{u} k t).down = wk t := by
  simp only [gk, Complex.exp_add, exp_log (wk_ne t), exp_int_mul_two_pi_mul_I, mul_one]

lemma normSq_wk (t : ℝ) : normSq (wk t - 3) = 1 := by
  simp [wk, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]

lemma wk_deriv (t : ℝ) : HasDerivAt wk (Vc (wk t)) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).mul_const I).cexp.const_add 3
  have e : Vc (wk t) = exp (t * I) * (1 * I) := by
    rw [Vc, normSq_wk]; simp [wk]; ring
  rw [e]
  exact h

lemma gk_cont (k : ℤ) : Continuous (gk.{u} k) := by
  apply continuous_uliftUp.comp
  rw [continuous_iff_continuousAt]
  intro t
  apply ContinuousAt.add _ continuousAt_const
  exact ContinuousAt.clog (wk_deriv t).continuousAt (wk_slit t)

lemma gk_integral (k : ℤ) : IsMIntegralCurve (gk.{u} k) Xf := by
  rw [curve_iff]
  intro t
  refine ⟨(gk_cont k).continuousAt, ?_⟩
  simp only [exp_gk]
  exact wk_deriv t

lemma wk_periodic : Function.Periodic wk (2 * π) := by
  intro t
  simp only [wk]
  rw [show ((t + 2 * π : ℝ) : ℂ) * I = t * I + 2 * π * I by push_cast; ring]
  rw [exp_periodic]

lemma gk_periodic (k : ℤ) : Function.Periodic (gk.{u} k) (2 * π) := by
  intro t
  simp only [gk, wk_periodic t]

lemma gk_im (k : ℤ) (t : ℝ) : (gk.{u} k t).down.im = arg (wk t) + k * (2 * π) := by
  simp [gk, log_im]

lemma gk_strip (k : ℤ) (t : ℝ) : gk.{u} k t ∈ strip (k * (2 * π)) := by
  simp only [strip, mem_setOf_eq, mem_Ioo, gk_im]
  have h1 := neg_pi_lt_arg (wk t)
  have h2 : arg (wk t) < π := arg_lt_pi_iff.2 (Or.inl (by linarith [wk_re t]))
  constructor <;> linarith

lemma gk_nonconst (k : ℤ) : gk.{u} k 0 ≠ gk k π := by
  intro h
  have := congrArg (fun z : MS.{u} => (exp z.down).re) h
  simp only [exp_gk, wk, add_re, exp_ofReal_mul_I_re] at this
  simp at this
  norm_num at this


lemma core (w : ℝ → ℂ) (hw : ∀ t, HasDerivAt w (Vc (w t)) t) (T : ℝ) (hT : 0 < T)
    (hp : Function.Periodic w T) (hb : ∀ t, normSq (w t - 3) ∈ Ioo (1/4:ℝ) 4) :
    normSq (w 0 - 3) = 1 ∧ ∀ t, w t = 3 + (w 0 - 3) * exp (t * I) := by
  set ρ : ℝ → ℝ := fun t => normSq (w t - 3) with hρdef
  have hρ : ∀ t, HasDerivAt ρ (2 * ρ t * (1 - ρ t)) t := by
    intro t
    have hu := (hw t).sub_const 3
    have hre : HasDerivAt (fun s => (w s - 3).re) (Vc (w t)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
    have him : HasDerivAt (fun s => (w s - 3).im) (Vc (w t)).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
    have := (hre.mul hre).add (him.mul him)
    have e : ρ = fun s => (w s - 3).re * (w s - 3).re + (w s - 3).im * (w s - 3).im :=
      funext fun s => normSq_apply _
    rw [e]
    refine this.congr_deriv ?_
    simp [Vc, normSq_apply]; ring
  have hcont : Continuous ρ := continuous_iff_continuousAt.2 fun t => (hρ t).continuousAt
  have hpρ : Function.Periodic ρ T := fun t => by simp [ρ, hp t]
  have hcomp := hpρ.compact_of_continuous hT.ne' hcont
  obtain ⟨y, ⟨t0, rfl⟩, hy⟩ := hcomp.exists_isGreatest (range_nonempty ρ)
  obtain ⟨y', ⟨t1, rfl⟩, hy'⟩ := hcomp.exists_isLeast (range_nonempty ρ)
  have hmax : IsLocalMax ρ t0 := Filter.Eventually.of_forall fun t => hy ⟨t, rfl⟩
  have hmin : IsLocalMin ρ t1 := Filter.Eventually.of_forall fun t => hy' ⟨t, rfl⟩
  have e0 := hmax.hasDerivAt_eq_zero (hρ t0)
  have e1 := hmin.hasDerivAt_eq_zero (hρ t1)
  have b0 := hb t0
  have b1 := hb t1
  simp only [mem_Ioo] at b0 b1
  have r0 : ρ t0 = 1 := by
    rcases mul_eq_zero.1 e0 with h | h
    · simp only [ρ] at h; nlinarith
    · linarith
  have r1 : ρ t1 = 1 := by
    rcases mul_eq_zero.1 e1 with h | h
    · simp only [ρ] at h; nlinarith
    · linarith
  have hρ1 : ∀ t, ρ t = 1 := fun t => le_antisymm (r0 ▸ hy ⟨t, rfl⟩) (r1 ▸ hy' ⟨t, rfl⟩)
  have hw' : ∀ t, HasDerivAt w (I * (w t - 3)) t := by
    intro t
    have := hw t
    have h1 : normSq (w t - 3) = 1 := hρ1 t
    simpa [Vc, h1] using this
  set f : ℝ → ℂ := fun s => (w s - 3) * exp (-(s * I)) with hf
  have hfd : ∀ t, HasDerivAt f 0 t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => exp (-((s:ℂ) * I))) (exp (-(t * I)) * (-(1 * I))) t :=
      (((hasDerivAt_id t).ofReal_comp).mul_const I).neg.cexp
    have := ((hw' t).sub_const 3).mul h2
    exact this.congr_deriv (by ring)
  have hconst : ∀ t, f t = f 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hfd s).differentiableAt) (fun s => (hfd s).deriv) t 0
  refine ⟨hρ1 0, fun t => ?_⟩
  have h := hconst t
  simp only [f, ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at h
  have : w t - 3 = (w 0 - 3) * exp (t * I) := by
    rw [← h, mul_assoc, ← Complex.exp_add]; simp
  linear_combination this


lemma recover (k : ℤ) (z : MS.{u}) (hz : z ∈ strip (k * (2 * π))) :
    z = ⟨log (exp z.down) + (k : ℂ) * (2 * π * I)⟩ := by
  simp only [strip, mem_setOf_eq, mem_Ioo] at hz
  have e : exp z.down = exp (z.down - (k : ℂ) * (2 * π * I)) := by
    rw [Complex.exp_sub, exp_int_mul_two_pi_mul_I, div_one]
  have him : (z.down - (k : ℂ) * (2 * π * I)).im = z.down.im - k * (2 * π) := by simp
  rw [e, log_exp (by rw [him]; linarith) (by rw [him]; linarith)]
  apply ULift.ext
  simp

def Ucell (k : ℤ) : Set MS.{u} :=
  strip (k * (2 * π)) ∩ {z | normSq (exp z.down - 3) ∈ Ioo (1/4:ℝ) 4}

lemma Ucell_open (k : ℤ) : IsOpen (Ucell.{u} k) :=
  (strip_open _).inter (isOpen_Ioo.preimage (Complex.continuous_normSq.comp
    ((Complex.continuous_exp.comp continuous_uliftDown).sub continuous_const)))

lemma isLimit (k : ℤ) : OMA.S_mo_500613.IsLimitCycle Xf (range (gk.{u} k)) := by
  refine ⟨⟨gk k, 2 * π, by positivity, gk_periodic k, gk_integral k, ⟨0, π, gk_nonconst k⟩, rfl⟩,
    Ucell k, Ucell_open k, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨gk_strip k t, ?_⟩
    simp only [mem_setOf_eq, exp_gk, normSq_wk, mem_Ioo]
    norm_num
  · rintro C' ⟨γ, T, hT, hp, hint, -, rfl⟩ hsub
    have hc := (curve_iff γ).1 hint
    set w : ℝ → ℂ := fun s => exp (γ s).down with hwdef
    have hb : ∀ t, normSq (w t - 3) ∈ Ioo (1/4:ℝ) 4 := fun t => (hsub ⟨t, rfl⟩).2
    have hpw : Function.Periodic w T := fun t => by simp only [w, hp t]
    obtain ⟨hn, hform⟩ := core w (fun t => (hc t).2) T hT hpw hb
    set φ := arg (w 0 - 3)
    have hnorm : ‖w 0 - 3‖ = 1 := by
      rw [normSq_eq_norm_sq] at hn
      have := norm_nonneg (w 0 - 3)
      nlinarith
    have hpol : w 0 - 3 = exp (φ * I) := by
      have := norm_mul_exp_arg_mul_I (w 0 - 3)
      rw [hnorm] at this
      simpa using this.symm
    have hγ : γ = gk k ∘ (fun t => t + φ) := by
      funext t
      rw [recover k (γ t) (hsub ⟨t, rfl⟩).1]
      simp only [Function.comp_apply, gk]
      congr 3
      change w t = wk (t + φ)
      rw [hform t, hpol, wk, ← Complex.exp_add]
      push_cast; ring_nf
    rw [hγ]
    exact Function.Surjective.range_comp (fun y => ⟨y - φ, by ring⟩) _

lemma gk_inj : Function.Injective (fun k : ℤ => range (gk.{u} k)) := by
  intro k j h
  simp only at h
  have : gk.{u} k 0 ∈ range (gk.{u} j) := h ▸ ⟨0, rfl⟩
  obtain ⟨s, hs⟩ := this
  have h1 := gk_strip.{u} k 0
  have h2 := gk_strip.{u} j s
  rw [hs] at h2
  simp only [strip, mem_setOf_eq, mem_Ioo] at h1 h2
  have hp := Real.pi_pos
  have a : ((k:ℝ) - j) * (2 * π) < 2 * π := by nlinarith
  have b : -(2 * π) < ((k:ℝ) - j) * (2 * π) := by nlinarith
  have a' : (k:ℝ) - j < 1 := by nlinarith
  have b' : -1 < (k:ℝ) - j := by nlinarith
  have : k - j < 1 := by exact_mod_cast a'
  have : -1 < k - j := by exact_mod_cast b'
  omega

example : T2Space MS.{u} := inferInstance
example : SecondCountableTopology MS.{u} := inferInstance
example : ConnectedSpace MS.{u} := inferInstance

end OMA.Cex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500613.main) := by
  intro h
  have hfin := h OMA.Cex.MS OMA.Cex.affine OMA.Cex.Xf OMA.Cex.polyField
  exact (Set.infinite_of_injective_forall_mem OMA.Cex.gk_inj
    (fun k => OMA.Cex.isLimit k)) hfin
