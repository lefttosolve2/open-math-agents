import OMAStatements.S_mo_508449

/-!
# Uniqueness for the spherical harmonic map heat flow

On each short time interval choose a smooth spatial map P near both flows.
For w = 1 - inner u v and A = inner (u + v) P - 3/2 the heat operator D
satisfies D w ≤ E w and D A ≥ E A - C. Here E is the sum of the two
energy densities and C depends only on P. A positive maximum of
w / (exp (K (t-s)) A) contradicts these inequalities when K = 4 C + 1.
Uniform convergence at spatial infinity ensures that the maximum is attained.
-/

namespace HarmonicFlowComparison

open Set Metric Filter
open scoped InnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem gap_eq_half_sq {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1 - ⟪u,v⟫_ℝ = ‖u-v‖^2 / 2 := by rw [norm_sub_sq_real, hu, hv]; ring

/-- The error from one spatial derivative of the reference map is
absorbed into half the energy of both solutions. -/
theorem absorb_one_direction (du dv dp : V) :
    -4*‖dp‖^2 ≤ (‖du‖^2+‖dv‖^2)/2 - 2*⟪du+dv,dp⟫_ℝ := by
  rw [inner_add_left]
  nlinarith [real_inner_le_norm du dp, real_inner_le_norm dv dp,
    sq_nonneg (‖du‖-2*‖dp‖), sq_nonneg (‖dv‖-2*‖dp‖)]

/-- The exact second-derivative product formula used on each coordinate
line in the PDE. The first derivatives are classical Fréchet derivatives. -/
theorem inner_second {u v : ℝ → V} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (r : ℝ) :
    deriv (deriv (fun s => ⟪u s,v s⟫_ℝ)) r =
      ⟪deriv (deriv u) r,v r⟫_ℝ + 2*⟪deriv u r,deriv v r⟫_ℝ + ⟪u r,deriv (deriv v) r⟫_ℝ := by
  have du := hu.differentiable (by norm_num)
  have dv := hv.differentiable (by norm_num)
  have he : deriv (fun s => ⟪u s,v s⟫_ℝ) =
      fun s => ⟪u s,deriv v s⟫_ℝ + ⟪deriv u s,v s⟫_ℝ := by
    ext s
    exact deriv_inner_apply ℝ (du s) (dv s)
  rw [he]
  calc
    _ = (⟪u r,deriv (deriv v) r⟫_ℝ+⟪deriv u r,deriv v r⟫_ℝ) +
          (⟪deriv u r,deriv v r⟫_ℝ+⟪deriv (deriv u) r,v r⟫_ℝ) :=
      (((du r).hasDerivAt.inner ℝ (hv.differentiable_deriv_two r).hasDerivAt).add
        ((hu.differentiable_deriv_two r).hasDerivAt.inner ℝ (dv r).hasDerivAt)).deriv
    _ = _ := by ring

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem line_first {g : Plane → V} (hg : Differentiable ℝ g) (x e : Plane) (r : ℝ) :
    deriv (fun s : ℝ => g (x+s • e)) r = fderiv ℝ g (x+r • e) e := by
  have hline : HasDerivAt (fun s : ℝ => x+s • e) e r := by
    simpa using (((hasDerivAt_id r).smul_const e).const_add x)
  exact ((hg _).hasFDerivAt.comp_hasDerivAt r hline).deriv

theorem line_second {g : Plane → V} (hg : Differentiable ℝ g) (x e : Plane)
    (hdir : Differentiable ℝ (fun y => fderiv ℝ g y e)) :
    deriv (deriv (fun s : ℝ => g (x+s • e))) 0 =
      fderiv ℝ (fun y => fderiv ℝ g y e) x e := by
  have he : deriv (fun s : ℝ => g (x+s • e)) = fun r => fderiv ℝ g (x+r • e) e :=
    funext (line_first hg x e)
  rw [he]
  simpa using line_first hdir x e 0

/-- The reference can be chosen C², in the closed unit ball, uniformly
close to the given sphere-valued slice, and constant off a spatial ball. -/
theorem exists_reference {u : Plane → V} {e : V} (hu : ContDiff ℝ 2 u)
    (hn : ∀ x, ‖u x‖ = 1) (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (htail : ∃ R : ℝ, ∀ x : Plane, R ≤ ‖x‖ → ‖u x-e‖ < ε) :
    ∃ P : Plane → V, ContDiff ℝ 2 P ∧ (∀ x, ‖P x‖ ≤ 1) ∧
      (∀ x, ‖P x-u x‖ < ε) ∧ ∃ R : ℝ, ∀ x : Plane, R ≤ ‖x‖ → P x=e := by
  obtain ⟨R,hR⟩ := htail
  let b : ContDiffBump (0:Plane) :=
    ⟨max R 1, max R 1+1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), by linarith⟩
  let P := fun x : Plane => b x • u x + (1-b x) • e
  have hdiff : ContDiff ℝ 2 P :=
    (b.contDiff.smul hu).add ((contDiff_const.sub b.contDiff).smul contDiff_const)
  refine ⟨P,hdiff,?_,?_,b.rOut,?_⟩
  · intro x
    have h := norm_add_le (b x • u x) ((1-b x) • e)
    simpa [P, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg,
      abs_of_nonneg (sub_nonneg.mpr b.le_one), hn x, he] using h
  · intro x
    by_cases hx : ‖x‖ ≤ b.rIn
    · have hb := b.one_of_mem_closedBall (by simpa [mem_closedBall] using hx)
      simpa [P,hb] using hε
    · have hRt : R ≤ ‖x‖ := (le_max_left R 1).trans (le_of_not_ge hx)
      have hval : P x-u x = (1-b x) • (e-u x) := by
        dsimp [P]
        simp only [sub_smul, smul_sub, one_smul]
        abel
      rw [hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr b.le_one), norm_sub_rev e (u x)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ b.nonneg)).trans_lt (hR x hRt)
  · intro x hx
    have hb := b.zero_of_le_dist (by simpa using hx)
    simp [P,hb]

/-- Uniformity of the spatial limit upgrades joint continuity to a uniform
short-time estimate on the entire plane, including times near the trace. -/
theorem uniform_time_control {Y : Type*} [PseudoMetricSpace Y] {U : ℝ × Plane → Y}
    {e : Y} {s t : ℝ} (hc : ContinuousOn U (Icc s t ×ˢ univ))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : ℝ × Plane,
      z.1 ∈ Icc s t → R ≤ ‖z.2‖ → dist (U z) e < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Icc s t, ∀ q ∈ Icc s t, dist p q < δ →
      ∀ x : Plane, dist (U (p,x)) (U (q,x)) < ε := by
  obtain ⟨R,hR⟩ := htail (ε/2) (half_pos hε)
  let B := closedBall (0:Plane) R
  have hcomp : IsCompact (Icc s t ×ˢ B) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous (hc.mono (prod_mono_right (subset_univ B)))) ε hε
  refine ⟨δ,hδ,?_⟩
  intro p hp q hq ht x
  by_cases hx : x ∈ B
  · exact hmod (p,x) ⟨hp,hx⟩ (q,x) ⟨hq,hx⟩ (by simpa only [dist_prod_same_right] using ht)
  · have hout : R < ‖x‖ := by simpa [B, mem_closedBall] using hx
    have hp' := hR (p,x) hp hout.le
    have hq' := hR (q,x) hq hout.le
    linarith [dist_triangle_right (U (p,x)) (U (q,x)) e]

/-- A positive value of a comparison function forces a positive
space-time maximum away from the initial face of the full cylinder. -/
theorem positive_max_on_cylinder {H : ℝ × Plane → ℝ} {s t : ℝ}
    (hc : ContinuousOn H (Icc s t ×ˢ univ))
    (hstart : ∀ x, H (s,x) ≤ 0)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : ℝ × Plane,
      z.1 ∈ Icc s t → R ≤ ‖z.2‖ → H z ≤ ε)
    {w : ℝ × Plane} (hw : w.1 ∈ Icc s t) (hpos : 0 < H w) :
    ∃ z : ℝ × Plane, z.1 ∈ Ioc s t ∧ 0 < H z ∧ ∀ y : ℝ × Plane,
      y.1 ∈ Icc s t → H y ≤ H z := by
  obtain ⟨R, hR⟩ := htail (H w/2) (half_pos hpos)
  let B := closedBall (0:Plane) (max R ‖w.2‖)
  have hwB : w.2 ∈ B := by simp [B, mem_closedBall]
  have hwK : w ∈ Icc s t ×ˢ B := ⟨hw,hwB⟩
  obtain ⟨z, hz, hmax⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_isMaxOn
    ⟨w,hwK⟩ (hc.mono (prod_mono_right (subset_univ B)))
  have hm : H w ≤ H z := isMaxOn_iff.mp hmax w hwK
  have hzpos := hpos.trans_le hm
  have htime : s < z.1 := by
    apply lt_of_le_of_ne hz.1.1
    intro heq
    have h := hstart z.2
    rw [heq] at h
    exact (not_lt_of_ge h) hzpos
  refine ⟨z, ⟨htime,hz.1.2⟩, hzpos, ?_⟩
  intro y hy
  by_cases h : y.2 ∈ B
  · exact isMaxOn_iff.mp hmax y ⟨hy,h⟩
  · have hout : max R ‖w.2‖ < ‖y.2‖ := by simpa [B, mem_closedBall] using h
    exact (hR y hy ((le_max_left _ _).trans hout.le)).trans ((half_le_self hpos.le).trans hm)

theorem second_deriv_nonpos {f : ℝ → ℝ} {x : ℝ} (hm : IsLocalMax f x)
    (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! h
  have hmin := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] (fun _ => f x) := hm.and hmin |>.mono (fun _ hy => le_antisymm hy.1 hy.2)
  have he := heq.deriv.deriv_eq
  simp at he
  linarith

theorem terminal_time_deriv_nonneg {f : ℝ → ℝ} {a x : ℝ} (ha : a < x)
    (hd : DifferentiableAt ℝ f x) (hm : ∀ t ∈ Icc a x, f t ≤ f x) :
    0 ≤ deriv f x := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).1
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm t ⟨ht.1.le,ht.2.le⟩))
    (sub_nonpos.mpr ht.2.le)

end HarmonicFlowComparison

namespace HeatUniqueness

open OMA.S_mo_508449 Set
open scoped InnerProductSpace

abbrev ScalarField := ℝ → Plane → ℝ

noncomputable def ray (x : Plane) (i : Fin 2) (r : ℝ) : Plane :=
  x + r • EuclideanSpace.single i (1 : ℝ)

theorem ray_zero (x : Plane) (i : Fin 2) : ray x i 0 = x := by simp [ray]

theorem ray_smooth (x : Plane) (i : Fin 2) : ContDiff ℝ 2 (ray x i) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

/-- Time derivative and the second spatial derivatives along the two coordinate lines, with their heat-operator value. -/
def Jet (F : ScalarField) (t : ℝ) (x : Plane) (rate : ℝ) : Prop :=
  ∃ a : ℝ, ∃ b : Fin 2 → ℝ, HasDerivAt (fun r => F r x) a t ∧
    (∀ i, ContDiff ℝ 2 (fun r => F t (ray x i r)) ∧
      deriv (deriv (fun r => F t (ray x i r))) 0 = b i) ∧ a - ∑ i, b i = rate

theorem jet_const (c t : ℝ) (x : Plane) : Jet (fun _ _ => c) t x 0 := by
  refine ⟨0,fun _ => 0,hasDerivAt_const _ _,fun _ => ⟨contDiff_const,?_⟩,by simp⟩
  simp

theorem second_sub {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    deriv (deriv (fun r => f r - g r)) 0 = deriv (deriv f) 0 - deriv (deriv g) 0 := by
  have e : deriv (fun r => f r - g r) = fun r => deriv f r - deriv g r :=
    funext fun r => deriv_fun_sub (hf.differentiable (by norm_num) r) (hg.differentiable (by norm_num) r)
  rw [e, deriv_fun_sub (hf.differentiable_deriv_two 0) (hg.differentiable_deriv_two 0)]

theorem second_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    deriv (deriv (fun r => f r + g r)) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 := by
  have e : deriv (fun r => f r + g r) = fun r => deriv f r + deriv g r :=
    funext fun r => deriv_fun_add (hf.differentiable (by norm_num) r) (hg.differentiable (by norm_num) r)
  rw [e, deriv_fun_add (hf.differentiable_deriv_two 0) (hg.differentiable_deriv_two 0)]

theorem jet_sub {F G : ScalarField} {t a b : ℝ} {x : Plane}
    (hf : Jet F t x a) (hg : Jet G t x b) :
    Jet (fun r y => F r y - G r y) t x (a-b) := by
  obtain ⟨af,bf,tf,sf,rf⟩ := hf
  obtain ⟨ag,bg,tg,sg,rg⟩ := hg
  refine ⟨af-ag,fun i => bf i-bg i,tf.sub tg,fun i => ⟨(sf i).1.sub (sg i).1,?_⟩,?_⟩
  · rw [second_sub (sf i).1 (sg i).1, (sf i).2, (sg i).2]
  · rw [Finset.sum_sub_distrib, ← rf, ← rg]; ring

theorem jet_add {F G : ScalarField} {t a b : ℝ} {x : Plane}
    (hf : Jet F t x a) (hg : Jet G t x b) :
    Jet (fun r y => F r y + G r y) t x (a+b) := by
  obtain ⟨af,bf,tf,sf,rf⟩ := hf
  obtain ⟨ag,bg,tg,sg,rg⟩ := hg
  refine ⟨af+ag,fun i => bf i+bg i,tf.add tg,fun i => ⟨(sf i).1.add (sg i).1,?_⟩,?_⟩
  · rw [second_add (sf i).1 (sg i).1, (sf i).2, (sg i).2]
  · rw [Finset.sum_add_distrib, ← rf, ← rg]; ring

theorem jet_time_mul {F : ScalarField} {k : ℝ → ℝ} {t a k' : ℝ} {x : Plane}
    (hf : Jet F t x a) (hk : HasDerivAt k k' t) :
    Jet (fun r y => k r * F r y) t x (k' * F t x + k t*a) := by
  obtain ⟨af,bf,tf,sf,rf⟩ := hf
  refine ⟨k' * F t x + k t * af,fun i => k t * bf i,hk.mul tf,fun i =>
    ⟨contDiff_const.mul (sf i).1,?_⟩,?_⟩
  · rw [deriv_const_mul_field', deriv_const_mul_field, (sf i).2]
  · rw [← Finset.mul_sum, ← rf]; ring

theorem partial_smooth {f : Plane → Ambient} (h : ContDiff ℝ 2 f) (i : Fin 2) :
    ContDiff ℝ 1 (partialSpace i f) := by
  exact (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem jet_inner {u v : ℝ → Plane → Ambient} {t : ℝ} {x : Plane} {du dv : Ambient}
    (hu : ContDiff ℝ 2 (u t)) (hv : ContDiff ℝ 2 (v t))
    (hut : HasDerivAt (fun r => u r x) du t) (hvt : HasDerivAt (fun r => v r x) dv t) :
    Jet (fun r y => ⟪u r y,v r y⟫_ℝ) t x
      (⟪du-laplace (u t) x,v t x⟫_ℝ + ⟪u t x,dv-laplace (v t) x⟫_ℝ -
        2*∑ i, ⟪partialSpace i (u t) x,partialSpace i (v t) x⟫_ℝ) := by
  let b := fun i => ⟪partialSpace i (partialSpace i (u t)) x, v t x⟫_ℝ +
    2*⟪partialSpace i (u t) x,partialSpace i (v t) x⟫_ℝ +
    ⟪u t x,partialSpace i (partialSpace i (v t)) x⟫_ℝ
  refine ⟨_,b,hut.inner ℝ hvt,fun i => ⟨(hu.comp (ray_smooth x i)).inner ℝ (hv.comp (ray_smooth x i)),?_⟩,?_⟩
  · have hfirst (g : Plane → Ambient) (hg : ContDiff ℝ 2 g) :
        deriv (fun r => g (ray x i r)) 0 = partialSpace i g x := by
      simpa [ray,partialSpace] using HarmonicFlowComparison.line_first
        (hg.differentiable (by norm_num)) x (EuclideanSpace.single i (1:ℝ)) 0
    have hsecond (g : Plane → Ambient) (hg : ContDiff ℝ 2 g) :
        deriv (deriv (fun r => g (ray x i r))) 0 = partialSpace i (partialSpace i g) x := by
      exact HarmonicFlowComparison.line_second (hg.differentiable (by norm_num)) x _
        ((partial_smooth hg i).differentiable (by norm_num))
    have e := HarmonicFlowComparison.inner_second (hu.comp (ray_smooth x i)) (hv.comp (ray_smooth x i)) 0
    simpa only [Function.comp_def,ray_zero,hfirst _ hu,hfirst _ hv,hsecond _ hu,hsecond _ hv,b] using e
  · simp only [b,laplace,Fin.sum_univ_two,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right]
    ring

end HeatUniqueness

namespace HeatUniqueness

open OMA.S_mo_508449 Set
open scoped Topology

theorem jet_at_max {F : ScalarField} {s t rate : ℝ} {x : Plane} (h : Jet F t x rate)
    (hst : s < t) (hm : ∀ r ∈ Icc s t, ∀ y, F r y ≤ F t x) : 0 ≤ rate := by
  obtain ⟨a,b,ht,hs,hr⟩ := h
  have hat := HarmonicFlowComparison.terminal_time_deriv_nonneg hst ht.differentiableAt
    (fun r h => hm r h x)
  rw [ht.deriv] at hat
  have hb (i : Fin 2) : b i ≤ 0 := by
    have hloc : IsLocalMax (fun r => F t (ray x i r)) 0 := by
      apply Filter.Eventually.of_forall
      intro r
      simpa [ray_zero] using hm t ⟨hst.le,le_rfl⟩ (ray x i r)
    rw [← (hs i).2]
    exact HarmonicFlowComparison.second_deriv_nonpos hloc (hs i).1.continuous.continuousAt
  rw [← hr]
  exact sub_nonneg.mpr ((Finset.sum_nonpos (fun i _ => hb i)).trans hat)

/-- At a positive maximum of the weighted quotient, subtract its value times the denominator. The resulting function touches zero from below. -/
theorem contact_comparison {W A : ScalarField} {s t C : ℝ} (hC : 0 ≤ C)
    (hwc : ContinuousOn (fun z : ℝ × Plane => W z.1 z.2) (Icc s t ×ˢ univ))
    (hac : ContinuousOn (fun z : ℝ × Plane => A z.1 z.2) (Icc s t ×ˢ univ))
    (hA : ∀ r ∈ Icc s t, ∀ x, 1/4 ≤ A r x)
    (hstart : ∀ x, W s x = 0)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r ∈ Icc s t, ∀ x : Plane,
      R ≤ ‖x‖ → W r x ≤ ε)
    (hjet : ∀ r ∈ Ioc s t, ∀ x, ∃ dw da E : ℝ, Jet W r x dw ∧ Jet A r x da ∧
      dw ≤ E*W r x ∧ -C ≤ da-E*A r x) :
    ∀ r ∈ Icc s t, ∀ x, W r x ≤ 0 := by
  let K := 4*C+1
  let b := fun r : ℝ => Real.exp (K*(r-s))
  let H := fun z : ℝ × Plane => W z.1 z.2 / (b z.1 * A z.1 z.2)
  have hK : 0 < K := by dsimp [K]; linarith
  have hb (r : ℝ) : 0 < b r := Real.exp_pos _
  have hble (r : ℝ) (hr : r ∈ Icc s t) : 1 ≤ b r :=
    Real.one_le_exp (mul_nonneg hK.le (sub_nonneg.mpr hr.1))
  have hpa (r : ℝ) (hr : r ∈ Icc s t) (x : Plane) : 0 < A r x :=
    lt_of_lt_of_le (by norm_num) (hA r hr x)
  have hden (r : ℝ) (hr : r ∈ Icc s t) (x : Plane) : 1/4 ≤ b r*A r x := by
    exact (hA r hr x).trans (le_mul_of_one_le_left (hpa r hr x).le (hble r hr))
  have hbc : Continuous (fun z : ℝ × Plane => b z.1) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))
  have hhc : ContinuousOn H (Icc s t ×ˢ univ) :=
    hwc.div (hbc.continuousOn.mul hac) (fun z hz => (mul_pos (hb _) (hpa _ hz.1 _)).ne')
  have hht : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : ℝ × Plane,
      z.1 ∈ Icc s t → R ≤ ‖z.2‖ → H z ≤ ε := by
    intro ε hε
    obtain ⟨R,hR⟩ := htail (ε/4) (by positivity)
    refine ⟨R,fun z hz hx => (div_le_iff₀ (mul_pos (hb _) (hpa _ hz _))).2 ?_⟩
    have h := mul_le_mul_of_nonneg_left (hden _ hz z.2) hε.le
    linarith [hR _ hz _ hx]
  intro r hr x
  by_contra! hp
  have hpos : 0 < H (r,x) := div_pos hp (mul_pos (hb _) (hpa _ hr _))
  obtain ⟨z,hz,hM,hmax⟩ := HarmonicFlowComparison.positive_max_on_cylinder hhc
    (fun y => by simp [H,hstart]) hht (w := (r,x)) hr hpos
  let M := H z
  have hz' : z.1 ∈ Icc s t := ⟨hz.1.le,hz.2⟩
  have heq : W z.1 z.2 = M*b z.1*A z.1 z.2 := by
    dsimp [M,H]; field_simp [(hb _).ne',(hpa _ hz' _).ne']
  let G := fun q y => W q y - (M*b q)*A q y
  have hle (q : ℝ) (hq : q ∈ Icc s z.1) (y : Plane) : G q y ≤ G z.1 z.2 := by
    have hq' : q ∈ Icc s t := ⟨hq.1,hq.2.trans hz.2⟩
    have h := (div_le_iff₀ (mul_pos (hb _) (hpa _ hq' _))).mp (hmax (q,y) hq')
    change W q y - M*b q*A q y ≤ W z.1 z.2 - M*b z.1*A z.1 z.2
    rw [heq,sub_self,sub_nonpos,mul_assoc]
    exact h
  have db : HasDerivAt (fun q => M*b q) (M*b z.1*K) z.1 := by
    have h := (((hasDerivAt_id z.1).sub_const s).const_mul K).exp.const_mul M
    simpa only [b, id, mul_one, one_mul, mul_assoc, mul_comm, mul_left_comm] using h
  obtain ⟨dw,da,E,jw,ja,hdw,hda⟩ := hjet z.1 hz z.2
  have jg : Jet G z.1 z.2 (dw-(M*b z.1*K*A z.1 z.2 + M*b z.1*da)) :=
    jet_sub jw (jet_time_mul ja db)
  have hnon := jet_at_max jg hz.1 hle
  have hkA : C < K*A z.1 z.2 := by
    have h := mul_le_mul_of_nonneg_left (hA _ hz' z.2) hK.le
    dsimp [K] at h ⊢
    linarith
  have hneg : E*A z.1 z.2-da-K*A z.1 z.2 < 0 := by linarith
  have hlt : E*W z.1 z.2-(M*b z.1*K*A z.1 z.2+M*b z.1*da) < 0 := by
    rw [heq]
    calc
      _ = (M*b z.1)*(E*A z.1 z.2-da-K*A z.1 z.2) := by ring
      _ < 0 := mul_neg_of_pos_of_neg (mul_pos hM (hb _)) hneg
  linarith only [hnon,hdw,hlt]

end HeatUniqueness

namespace HeatUniqueness

open OMA.S_mo_508449 Set Filter Metric
open scoped InnerProductSpace Topology

noncomputable def gap (u v : ℝ → Plane → Ambient) : ScalarField :=
  fun t x => 1 - ⟪u t x,v t x⟫_ℝ

noncomputable def weight (u v : ℝ → Plane → Ambient) (P : Plane → Ambient) : ScalarField :=
  fun t x => (⟪u t x,P x⟫_ℝ + ⟪v t x,P x⟫_ℝ) - 3/2

noncomputable def refCost (P : Plane → Ambient) (x : Plane) : ℝ :=
  4*energyDensity P x + 2*‖laplace P x‖

theorem energy_nonneg (f : Plane → Ambient) (x : Plane) : 0 ≤ energyDensity f x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem ref_bound {P : Plane → Ambient} (hP : ContDiff ℝ 2 P) {e : Ambient}
    {R : ℝ} (hR : ∀ x : Plane, R ≤ ‖x‖ → P x=e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, refCost P x ≤ C := by
  have hfirst (i : Fin 2) := partial_smooth hP i
  have hsecond (i : Fin 2) : Continuous (partialSpace i (partialSpace i P)) :=
    (((hfirst i).fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  have hcont : Continuous (refCost P) := by
    unfold refCost energyDensity laplace
    simp only [Fin.sum_univ_two]
    fun_prop (disch := first | exact (hfirst _).continuous | exact hsecond _)
  let B := closedBall (0:Plane) (max R 1)
  have hzero : (0:Plane) ∈ B := by simp [B,mem_closedBall]
  obtain ⟨a,_,ha⟩ := (isCompact_closedBall (0:Plane) (max R 1)).exists_isMaxOn ⟨0,hzero⟩ hcont.continuousOn
  refine ⟨max 0 (refCost P a),le_max_left _ _,fun x => ?_⟩
  by_cases hx : x ∈ B
  · exact (isMaxOn_iff.mp ha x hx).trans (le_max_right _ _)
  · have hRx : R < ‖x‖ := (le_max_left R 1).trans_lt (by simpa [B,mem_closedBall] using hx)
    have exterior : ∀ᶠ y in 𝓝 x, R < ‖y‖ := continuous_norm.continuousAt (Ioi_mem_nhds hRx)
    have hloc : P =ᶠ[𝓝 x] (fun _ => e) := exterior.mono (fun y hy => hR y hy.le)
    have hdir (i : Fin 2) : partialSpace i P =ᶠ[𝓝 x] (fun _ => 0) :=
      hloc.eventuallyEq_nhds.mono fun y hy => by simp [partialSpace,hy.fderiv_eq]
    have hz (i : Fin 2) : partialSpace i (partialSpace i P) x = 0 := by
      simp [partialSpace,(hdir i).fderiv_eq]
    simp [refCost,energyDensity,laplace,fun i => (hdir i).eq_of_nhds,hz]

theorem field_rates {u v : ℝ → Plane → Ambient} {P : Plane → Ambient} {t : ℝ} {x : Plane}
    (hu : ContDiff ℝ 2 (u t)) (hv : ContDiff ℝ 2 (v t)) (hP : ContDiff ℝ 2 P)
    (hut : HasDerivAt (fun r => u r x) (laplace (u t) x + energyDensity (u t) x • u t x) t)
    (hvt : HasDerivAt (fun r => v r x) (laplace (v t) x + energyDensity (v t) x • v t x) t)
    (hnu : ‖u t x‖=1) (hnv : ‖v t x‖=1) (hnP : ‖P x‖≤1) :
    ∃ dw da E : ℝ, Jet (gap u v) t x dw ∧ Jet (weight u v P) t x da ∧
      dw ≤ E*gap u v t x ∧ -(refCost P x) ≤ da-E*weight u v P t x := by
  have jpair := jet_inner hu hv hut hvt
  have jup := jet_inner (v := fun _ => P) hu hP hut (hasDerivAt_const t (P x))
  have jvp := jet_inner (v := fun _ => P) hv hP hvt (hasDerivAt_const t (P x))
  simp only [add_sub_cancel_left, real_inner_smul_left, real_inner_smul_right, zero_sub,
    inner_neg_right] at jpair jup jvp
  refine ⟨_,_,energyDensity (u t) x + energyDensity (v t) x,
    jet_sub (jet_const 1 t x) jpair,jet_sub (jet_add jup jvp) (jet_const (3/2) t x),?_,?_⟩
  · have hf : 0 ≤ ∑ i : Fin 2, ‖partialSpace i (u t) x-partialSpace i (v t) x‖^2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simp only [Fin.sum_univ_two,norm_sub_sq_real] at hf
    simp only [gap,energyDensity,Fin.sum_univ_two]
    nlinarith only [hf]
  · have up : ⟪u t x,P x⟫_ℝ ≤ 1 := (real_inner_le_norm _ _).trans (by simpa [hnu] using hnP)
    have vp : ⟪v t x,P x⟫_ℝ ≤ 1 := (real_inner_le_norm _ _).trans (by simpa [hnv] using hnP)
    have up' := mul_nonneg (energy_nonneg (v t) x) (sub_nonneg.mpr up)
    have vp' := mul_nonneg (energy_nonneg (u t) x) (sub_nonneg.mpr vp)
    have hlU := real_inner_le_norm (u t x) (laplace P x)
    have hlV := real_inner_le_norm (v t x) (laplace P x)
    rw [hnu,one_mul] at hlU
    rw [hnv,one_mul] at hlV
    have hdir (i : Fin 2) := HarmonicFlowComparison.absorb_one_direction
      (partialSpace i (u t) x) (partialSpace i (v t) x) (partialSpace i P x)
    simp only [inner_add_left] at hdir
    simp only [refCost,weight,energyDensity,Fin.sum_univ_two] at up' vp' ⊢
    nlinarith only [hlU,hlV,up',vp',hdir 0,hdir 1]

end HeatUniqueness

namespace HeatUniqueness

open OMA.S_mo_508449 Set Metric
open scoped InnerProductSpace

theorem dot_gap_le (U P : Ambient) (hU : ‖U‖ = 1) :
    1-⟪U,P⟫_ℝ ≤ ‖U-P‖ := by
  simpa [inner_sub_right,real_inner_self_eq_norm_sq,hU] using real_inner_le_norm U (U-P)

def approaches (T : ℝ) (e : Ambient) (u : ℝ → Plane → Ambient) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ r ∈ Ico 0 T, ∀ x : Plane,
    R ≤ ‖x‖ → ‖u r x-e‖ < ε

theorem north_unit : ‖north‖ = 1 := by simp [north,EuclideanSpace.single,PiLp.norm_single]

/-- Compare the flows on a time interval where both stay uniformly close to their common starting slice. -/
theorem strip {u v : ℝ → Plane → Ambient} {u₀ : Plane → Ambient} {T s t : ℝ} {e : Ambient} (he : ‖e‖=1)
    (hu : classicalFlow T u₀ u) (hv : classicalFlow T u₀ v)
    (huN : approaches T e u) (hvN : approaches T e v)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (heq : u s=v s)
    (hun : ∀ r ∈ Icc s t, ∀ x, dist (u r x) (u s x) < 1/32)
    (hvn : ∀ r ∈ Icc s t, ∀ x, dist (v r x) (v s x) < 1/32) :
    u t=v t := by
  by_cases ht0 : t=0
  · have hs0 : s=0 := le_antisymm (ht0 ▸ hst) hs
    simpa [hs0,ht0] using heq
  have htp : 0 < t := lt_of_le_of_ne (hs.trans hst) (Ne.symm ht0)
  obtain ⟨hcu,_,hnu,hsu,_,_,hdu⟩ := hu
  obtain ⟨hcv,_,hnv,hsv,_,_,hdv⟩ := hv
  have hinc {r : ℝ} (hr : r ∈ Icc s t) : r ∈ Ico 0 T := ⟨hs.trans hr.1,hr.2.trans_lt ht⟩
  have hss : s ∈ Ico 0 T := ⟨hs,hst.trans_lt ht⟩
  have htt : t ∈ Ico 0 T := ⟨htp.le,ht⟩
  obtain ⟨R,_,hR⟩ := huN (1/32) (by norm_num)
  obtain ⟨P,hP,hnP,hclose,Rp,hRp⟩ := HarmonicFlowComparison.exists_reference (hsu t ⟨htp,ht⟩)
    (hnu t htt) he (by norm_num : (0:ℝ) < 1/32) ⟨R,hR t htt⟩
  obtain ⟨C,hC,hbound⟩ := ref_bound hP hRp
  have hweight (r : ℝ) (hr : r ∈ Icc s t) (x : Plane) : 1/4 ≤ weight u v P r x := by
    have hcT : ‖u t x-P x‖ < 1/32 := by rw [norm_sub_rev]; exact hclose x
    have hts := hun t ⟨hst,le_rfl⟩ x
    rw [dist_eq_norm,norm_sub_rev] at hts
    have hc : ‖u s x-P x‖ < 1/16 := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (u s x) (u t x) (P x)]
    have hc' : ‖v s x-P x‖ < 1/16 := by rw [← heq]; exact hc
    have huclose := (hun r hr x)
    have hvclose := (hvn r hr x)
    rw [dist_eq_norm] at huclose hvclose
    have hgu := dot_gap_le (u r x) (P x) (hnu r (hinc hr) x)
    have hgv := dot_gap_le (v r x) (P x) (hnv r (hinc hr) x)
    dsimp [weight]
    linarith [norm_sub_le_norm_sub_add_norm_sub (u r x) (u s x) (P x),
      norm_sub_le_norm_sub_add_norm_sub (v r x) (v s x) (P x)]
  have hsub : Icc s t ×ˢ (univ : Set Plane) ⊆ Ico 0 T ×ˢ univ :=
    fun _ h => ⟨hinc h.1,mem_univ _⟩
  have uc := hcu.mono hsub
  have vc := hcv.mono hsub
  have pc : Continuous (fun z : ℝ × Plane => P z.2) := hP.continuous.comp continuous_snd
  have hwc : ContinuousOn (fun z : ℝ × Plane => gap u v z.1 z.2) (Icc s t ×ˢ univ) :=
    continuousOn_const.sub (uc.inner vc)
  have hac : ContinuousOn (fun z : ℝ × Plane => weight u v P z.1 z.2) (Icc s t ×ˢ univ) :=
    ((uc.inner pc.continuousOn).add (vc.inner pc.continuousOn)).sub continuousOn_const
  have hstart (x : Plane) : gap u v s x = 0 := by
    simp [gap,heq,hnv s hss x]
  have htail (ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ r ∈ Icc s t, ∀ x : Plane,
      R ≤ ‖x‖ → gap u v r x ≤ ε := by
    obtain ⟨Ru,_,hRu⟩ := huN (ε/2) (half_pos hε)
    obtain ⟨Rv,_,hRv⟩ := hvN (ε/2) (half_pos hε)
    refine ⟨max Ru Rv,fun r hr x hx => ?_⟩
    have a := hRu r (hinc hr) x ((le_max_left _ _).trans hx)
    have b := hRv r (hinc hr) x ((le_max_right _ _).trans hx)
    rw [norm_sub_rev (v r x) e] at b
    exact (dot_gap_le (u r x) (v r x) (hnu r (hinc hr) x)).trans
      ((norm_sub_le_norm_sub_add_norm_sub _ e _).trans (by linarith))
  have hj (r : ℝ) (hr : r ∈ Ioc s t) (x : Plane) :
      ∃ dw da E : ℝ, Jet (gap u v) r x dw ∧ Jet (weight u v P) r x da ∧
        dw ≤ E*gap u v r x ∧ -C ≤ da-E*weight u v P r x := by
    have hi : r ∈ Ioo 0 T := ⟨hs.trans_lt hr.1,hr.2.trans_lt ht⟩
    have hi' : r ∈ Ico 0 T := ⟨hi.1.le,hi.2⟩
    obtain ⟨dw,da,E,jw,ja,hw,ha⟩ := field_rates (hsu r hi) (hsv r hi) hP
      (hdu r hi x) (hdv r hi x) (hnu r hi' x) (hnv r hi' x) (hnP x)
    exact ⟨dw,da,E,jw,ja,hw,(neg_le_neg (hbound x)).trans ha⟩
  have hle := contact_comparison hC hwc hac hweight hstart htail hj t ⟨hst,le_rfl⟩
  funext x
  have h1 := hle x
  have hi : t ∈ Ico 0 T := ⟨hs.trans hst,ht⟩
  change 1-⟪u t x,v t x⟫_ℝ ≤ 0 at h1
  rw [HarmonicFlowComparison.gap_eq_half_sq (hnu t hi x) (hnv t hi x)] at h1
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u t x-v t x)]))

theorem common_modulus {u : ℝ → Plane → Ambient} {u₀ : Plane → Ambient} {T t : ℝ} {e : Ambient}
    (hu : classicalFlow T u₀ u) (huN : approaches T e u) (ht : t < T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Icc 0 t, ∀ q ∈ Icc 0 t, dist p q < δ →
      ∀ x, dist (u p x) (u q x) < 1/32 := by
  let U := fun z : ℝ × Plane => u z.1 z.2
  have inc {r : ℝ} (hr : r ∈ Icc 0 t) : r ∈ Ico 0 T := ⟨hr.1,hr.2.trans_lt ht⟩
  have uc : ContinuousOn U (Icc 0 t ×ˢ univ) :=
    hu.1.mono fun _ h => ⟨inc h.1,mem_univ _⟩
  apply HarmonicFlowComparison.uniform_time_control (e := e) uc _ (by norm_num : (0:ℝ) < 1/32)
  intro ε hε
  obtain ⟨R,_,hR⟩ := huN ε hε
  exact ⟨R,fun z hz h => by simpa [U,dist_eq_norm] using hR z.1 (inc hz) z.2 h⟩

theorem uniqueness {u v : ℝ → Plane → Ambient} {u₀ : Plane → Ambient} {T : ℝ} {e : Ambient} (he : ‖e‖=1)
    (hu : classicalFlow T u₀ u) (hv : classicalFlow T u₀ v)
    (huN : approaches T e u) (hvN : approaches T e v)
    {t : ℝ} (ht : t ∈ Ico 0 T) : u t=v t := by
  obtain ⟨δu,hδu,mu⟩ := common_modulus hu huN ht.2
  obtain ⟨δv,hδv,mv⟩ := common_modulus hv hvN ht.2
  let η := min δu δv / 2
  have hη : 0 < η := half_pos (lt_min hδu hδv)
  have ηu : η < δu := (half_lt_self (lt_min hδu hδv)).trans_le (min_le_left _ _)
  have ηv : η < δv := (half_lt_self (lt_min hδu hδv)).trans_le (min_le_right _ _)
  have hzero : u 0=v 0 := hu.2.1.trans hv.2.1.symm
  have step (n : ℕ) : ∀ r ∈ Icc 0 t, r ≤ (n:ℝ)*η → u r=v r := by
    induction n with
    | zero =>
      intro r hr hrn
      have eq : r = 0 := le_antisymm (by simpa using hrn) hr.1
      simpa [eq] using hzero
    | succ n ih =>
      intro r hr hsize
      let s := max 0 (r-η)
      have hs : 0 ≤ s := le_max_left _ _
      have hsr : s ≤ r := max_le hr.1 (by linarith)
      have hsl : r-s ≤ η := by linarith [le_max_right 0 (r-η)]
      have hsn : s ≤ (n:ℝ)*η := by
        apply max_le (mul_nonneg (Nat.cast_nonneg n) hη.le)
        push_cast at hsize
        linarith
      have hst : s ∈ Icc 0 t := ⟨hs,hsr.trans hr.2⟩
      have same := ih s hst hsn
      have dist_bound {p : ℝ} (hp : p ∈ Icc s r) : dist p s ≤ η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp.1)]
        linarith [hp.2]
      apply strip he hu hv huN hvN hs hsr (hr.2.trans_lt ht.2) same
      · intro p hp
        exact mu p ⟨hs.trans hp.1,hp.2.trans hr.2⟩ s hst ((dist_bound hp).trans_lt ηu)
      · intro p hp
        exact mv p ⟨hs.trans hp.1,hp.2.trans hr.2⟩ s hst ((dist_bound hp).trans_lt ηv)
  obtain ⟨n,hn⟩ := exists_nat_gt (t/η)
  exact step n t ⟨ht.1,le_rfl⟩ ((div_lt_iff₀ hη).mp hn).le

/-- The equation and continuity hypotheses restrict to a shorter forward cylinder. -/
theorem restrict_flow {u : ℝ → Plane → Ambient} {u₀ : Plane → Ambient} {S T : ℝ}
    (hST : S ≤ T) (h : classicalFlow T u₀ u) : classicalFlow S u₀ u := by
  obtain ⟨hc,h0,hn,hs,h1,h2,ht⟩ := h
  have inc : Ico (0:ℝ) S ⊆ Ico 0 T := fun _ hx => ⟨hx.1,hx.2.trans_le hST⟩
  have into : Ioo (0:ℝ) S ⊆ Ioo 0 T := fun _ hx => ⟨hx.1,hx.2.trans_le hST⟩
  have sub : Ioo (0:ℝ) S ×ˢ (univ : Set Plane) ⊆ Ioo 0 T ×ˢ univ :=
    fun _ hx => ⟨into hx.1,hx.2⟩
  exact ⟨hc.mono (fun _ hx => ⟨inc hx.1,hx.2⟩),h0,fun r hr => hn r (inc hr),
    fun r hr => hs r (into hr),fun i => (h1 i).mono sub,fun i j => (h2 i j).mono sub,
    fun r hr => ht r (into hr)⟩

/-- A common sphere-valued limit locally uniform in time suffices.
The common initial trace may be continuous, with no separate energy hypothesis. -/
theorem uniqueness_local_in_time {u v : ℝ → Plane → Ambient} {u₀ : Plane → Ambient}
    {T : ℝ} {e : Ambient} (he : ‖e‖ = 1) (hu : classicalFlow T u₀ u)
    (hv : classicalFlow T u₀ v)
    (huN : ∀ S ∈ Ioo 0 T, approaches S e u)
    (hvN : ∀ S ∈ Ioo 0 T, approaches S e v) {t : ℝ} (ht : t ∈ Ico 0 T) : u t=v t := by
  let S := (t+T)/2
  have hTS : t < S := by dsimp [S]; linarith [ht.2]
  have hST : S < T := by dsimp [S]; linarith [ht.2]
  have hS : S ∈ Ioo 0 T := ⟨ht.1.trans_lt hTS,hST⟩
  exact uniqueness he (restrict_flow hST.le hu) (restrict_flow hST.le hv)
    (huN S hS) (hvN S hS) ⟨ht.1,hTS⟩

theorem restrict_limit {u : ℝ → Plane → Ambient} {e : Ambient} {S T : ℝ}
    (hST : S ≤ T) (h : approaches T e u) : approaches S e u := by
  intro ε hε
  obtain ⟨R,hR,tail⟩ := h ε hε
  exact ⟨R,hR,fun r hr => tail r ⟨hr.1,hr.2.trans_le hST⟩⟩

end HeatUniqueness

theorem OMA.solution : type_of% @OMA.S_mo_508449.main := by
  intro T _ u₀ _ _ _ _ u v hu hv huN hvN t ht
  exact HeatUniqueness.uniqueness_local_in_time HeatUniqueness.north_unit hu hv
    (fun _ h => HeatUniqueness.restrict_limit h.2.le huN)
    (fun _ h => HeatUniqueness.restrict_limit h.2.le hvN) ht
