import OMAStatements.S_mo_302504

/-!
Proof for https://mathoverflow.net/questions/302504 (Miskel).
Credit: @SimonkingCat

Integration by parts gives the weak forward equation for the corrected drift.
Picard iteration and a prefix Grönwall estimate construct a continuous causal
response to additive noise. The Brownian characteristic function fixes its
scale. A normalized correlated Gaussian separates this drift from the bare one.
-/
open Set MeasureTheory ProbabilityTheory OMA.S_mo_302504
open scoped NNReal Topology BigOperators
noncomputable section
namespace CorrelatedDiffusion
variable {d : ℕ}

private lemma d_sub (i : I d) {f g : X d → ℝ} {z : X d}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    D i (fun x => f x - g x) z = D i f z - D i g z := by
  unfold D
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]
  rfl

private lemma d_log (i : I d) {p : X d → ℝ} {z : X d} (hp : DifferentiableAt ℝ p z)
    (hz : 0 < p z) : D i (fun y => Real.log (p y)) z = (p z)⁻¹ * D i p z := by
  unfold D
  rw [(hp.hasFDerivAt.log hz.ne').fderiv]
  rfl

private lemma compo_pack (h : I d → ℝ) (i : I d) : compo (pack h) i = h i := by
  cases i <;> rfl

private lemma d_smooth {m n : WithTop ℕ∞} {f : X d → ℝ} (hf : ContDiff ℝ n f)
    (hm : m+1 ≤ n) (i : I d) : ContDiff ℝ m (D i f) :=
  (hf.fderiv_right hm).clm_apply contDiff_const

private lemma field_data (c p : X d → ℝ) (a b : V d → ℝ)
    (hp : ∀ z, 0 < p z) (hma : ∀ x, 0 < margA p x) (hmb : ∀ y, 0 < margB p y)
    (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y)
    (hps : ContDiff ℝ 2 p) (hcs : ContDiff ℝ 2 c)
    (hmas : ContDiff ℝ 2 (margA p)) (hmbs : ContDiff ℝ 2 (margB p))
    (has : ContDiff ℝ 2 a) (hbs : ContDiff ℝ 2 b) :
    ContDiff ℝ 2 (potential c p a b) ∧
    ∀ z i, p z * compo (drift c p a b z) i - D i p z = -p z * D i (potential c p a b) z := by
  let U := potential c p a b
  let B := bare c a b
  let J := dependence p
  have hlog := hps.log (fun z => (hp z).ne')
  have hB : ContDiff ℝ 2 B := (hcs.sub ((has.log fun x => (ha x).ne').comp contDiff_fst)).sub
    ((hbs.log fun x => (hb x).ne').comp contDiff_snd)
  have hJ : ContDiff ℝ 2 J := (hlog.sub ((hmas.log fun x => (hma x).ne').comp contDiff_fst)).sub
    ((hmbs.log fun x => (hmb x).ne').comp contDiff_snd)
  have hU : ContDiff ℝ 2 U := (hcs.add (((hmas.div has (fun x => (ha x).ne')).log
    (fun x => (div_pos (hma x) (ha x)).ne')).comp contDiff_fst)).add
    (((hmbs.div hbs (fun y => (hb y).ne')).log (fun y => (div_pos (hmb y) (hb y)).ne')).comp contDiff_snd)
  refine ⟨hU, fun z i => ?_⟩
  have he : (fun y => Real.log (p y) - U y) = fun y => J y - B y := by
    funext y
    simp only [U, B, J, potential, bare, dependence,
      Real.log_div (hma _).ne' (ha _).ne', Real.log_div (hmb _).ne' (hb _).ne']
    ring
  have hv := congrArg (fun f : X d → ℝ => D i f z) he
  change D i (fun y => Real.log (p y) - U y) z = D i (fun y => J y - B y) z at hv
  rw [d_sub i (hlog.differentiable (by norm_num) z) (hU.differentiable (by norm_num) z),
    d_sub i (hJ.differentiable (by norm_num) z) (hB.differentiable (by norm_num) z),
    d_log i (hps.differentiable (by norm_num) z) (hp z)] at hv
  rw [drift, compo_pack]
  change p z * (-D i B z + D i J z) - D i p z = -p z * D i U z
  field_simp [(hp z).ne'] at hv
  linarith only [hv]

private lemma cc_product {f g : X d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hs : HasCompactSupport g) : Integrable (fun z => f z * g z) :=
  (hf.mul hg).integrable_of_hasCompactSupport hs.mul_left

private lemma generator_identity {p U : X d → ℝ} {v : X d → X d}
    (hp : ContDiff ℝ 2 p) (hU : ContDiff ℝ 2 U)
    (hf₀ : ∀ z i, p z * compo (v z) i - D i p z = -p z * D i U z)
    (f : X d → ℝ) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    (∫ z, p z * generator v f z) = -(∑ i : I d, ∫ z, p z * D i U z * D i f z) := by
  let A (i : I d) (z : X d) := D i p z * D i f z
  let B (i : I d) (z : X d) := p z * D i U z * D i f z
  let C (i : I d) (z : X d) := p z * D i (D i f) z
  have sf (i : I d) : ContDiff ℝ 1 (D i f) := d_smooth hf (by norm_num) i
  have ss (i : I d) : HasCompactSupport (D i f) := hs.fderiv_apply ℝ (ax i)
  have ai (i : I d) : Integrable (A i) := cc_product (d_smooth (m:=1) hp (by norm_num) i).continuous
    (sf i).continuous (ss i)
  have bi (i : I d) : Integrable (B i) := cc_product
    (hp.continuous.mul (d_smooth (m:=1) hU (by norm_num) i).continuous) (sf i).continuous (ss i)
  have ci (i : I d) : Integrable (C i) := cc_product hp.continuous
    (d_smooth (m:=0) (sf i) (by norm_num) i).continuous ((ss i).fderiv_apply ℝ (ax i))
  let _ : (volume : Measure (V d)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi (Fin d)
  let _ : (volume : Measure (X d)).IsAddHaarMeasure := by
    change ((volume : Measure (V d)).prod (volume : Measure (V d))).IsAddHaarMeasure
    exact Measure.prod.instIsAddHaarMeasure _ _
  have parts (i : I d) : (∫ z, C i z) = -(∫ z, A i z) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := p) (g := D i f) (v := ax i)
      (ai i) (ci i) (cc_product hp.continuous (sf i).continuous (ss i))
      (fun z _ => hp.differentiable (by norm_num) z)
      (fun z _ => (sf i).differentiable (by norm_num) z)
  have split : (fun z => p z * generator v f z) =
      (fun z => ∑ i : I d, ((A i z - B i z) + C i z)) := by
    funext z
    rw [generator, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [A, B, C]
    linear_combination (D i f z) * hf₀ z i
  rw [split, integral_finsetSum Finset.univ (f := fun i z => (A i z - B i z) + C i z) (fun i _ => ((ai i).sub (bi i)).add (ci i)),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_add (f := fun z => A i z - B i z) (g := C i) ((ai i).sub (bi i)) (ci i), integral_sub (ai i) (bi i), parts i]
  dsimp only [B]
  ring

private lemma forward_identity {p U : X d → ℝ} {v : X d → X d}
    (hf : ∀ z i, p z * compo (v z) i - D i p z = -p z * D i U z) (z : X d) :
    forwardOp p v z = requestedOp p U z := by
  unfold forwardOp requestedOp
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => D i p y - p y * compo (v y) i) = fun y => p y * D i U y := by
    funext y
    linarith only [hf y i]
  rw [he]

private lemma weak_evolution (T : ℝ) (p : ℝ → X d → ℝ) (c : X d → ℝ) (a b : V d → ℝ)
    (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y) (hc : ContDiff ℝ 2 c)
    (has : ContDiff ℝ 2 a) (hbs : ContDiff ℝ 2 b)
    (hreg : ∀ s ∈ Icc (0:ℝ) T, (∀ z, 0 < p s z) ∧ (∫ z, p s z = 1) ∧
      (∀ x, 0 < margA (p s) x) ∧ (∀ y, 0 < margB (p s) y) ∧ ContDiff ℝ 2 (p s) ∧
      ContDiff ℝ 2 (margA (p s)) ∧ ContDiff ℝ 2 (margB (p s))) (t : ℝ) (ht : t ∈ Icc 0 T)
    (f : X d → ℝ) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    ((∫ z, p t z * f z) - (∫ z, p 0 z * f z) =
      ∫ s in (0:ℝ)..t, -(∑ i : I d, ∫ z, p s z * D i (potential c (p s) a b) z * D i f z)) ↔
    ((∫ z, p t z * f z) - (∫ z, p 0 z * f z) =
      ∫ s in (0:ℝ)..t, ∫ z, p s z * generator (drift c (p s) a b) f z) := by
  suffices he : (∫ s in (0:ℝ)..t, ∫ z, p s z * generator (drift c (p s) a b) f z) =
      ∫ s in (0:ℝ)..t, -(∑ i : I d, ∫ z, p s z * D i (potential c (p s) a b) z * D i f z) by
    rw [he]
  apply intervalIntegral.integral_congr
  intro s hs'
  rw [uIcc_of_le ht.1] at hs'
  obtain ⟨hpos, _, hmA, hmB, hpd, hAd, hBd⟩ := hreg s ⟨hs'.1, hs'.2.trans ht.2⟩
  obtain ⟨hU, hflux⟩ := field_data c (p s) a b hpos hmA hmB ha hb hpd hc hAd hBd has hbs
  exact generator_identity hpd hU hflux f hf hs

set_option maxHeartbeats 800000 in
private lemma offset_solution (v : ℝ → X d → X d) (L K : ℝ≥0)
    (hvc : Continuous (Function.uncurry v)) (hvK : ∀ t, LipschitzWith K (v t))
    (hvL : ∀ t z, ‖v t z‖ ≤ L) (T : ℝ) (hT : 0 ≤ T)
    (w : ℝ → X d) (hw : Continuous w) (z₀ : X d) :
    ∃ γ : ℝ → X d, Continuous γ ∧ ∀ t ∈ Icc 0 T,
      γ t = z₀ + ∫ s in (0:ℝ)..t, v s (γ s + Real.sqrt 2 • w s) := by
  let t₀ : Icc (0:ℝ) T := ⟨0, le_rfl, hT⟩
  let V' (t : ℝ) (z : X d) := v t (z + Real.sqrt 2 • w t)
  have hpic : IsPicardLindelof V' t₀ z₀ (L * ⟨T, hT⟩) 0 L K := by
    constructor
    · intro t _ x _ y _
      simpa [V', edist_add_right] using (hvK t) (x + Real.sqrt 2 • w t) (y + Real.sqrt 2 • w t)
    · intro x _
      exact (hvc.comp (continuous_id.prodMk (continuous_const.add (hw.const_smul (Real.sqrt 2))))).continuousOn
    · exact fun t _ x _ => hvL t _
    · change (L:ℝ) * max (T - 0) (0 - 0) ≤ (L:ℝ) * T - 0
      simp [max_eq_left hT] 
  have hx : z₀ ∈ Metric.closedBall z₀ (0:ℝ) := Metric.mem_closedBall_self le_rfl
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpic hx
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) :
      α.compProj t = ODE.picard V' 0 z₀ α.compProj t := by
    calc
      α.compProj t = α ⟨t, ht⟩ := ODE.FunSpace.compProj_of_mem ht
      _ = (ODE.FunSpace.next hpic hx α) ⟨t, ht⟩ := congrArg (fun a : ODE.FunSpace t₀ z₀ 0 L => a.toFun ⟨t,ht⟩) hα.symm
      _ = _ := rfl
  exact ⟨α.compProj, α.continuous_compProj, heq⟩

private lemma ext_at {T : ℝ} (hT : 0 ≤ T) (w : Paths d T) (t : Icc (0:ℝ) T) :
    extendPath hT w t = w t := by simp [extendPath]

private lemma ext_cont {T : ℝ} (hT : 0 ≤ T) (w : Paths d T) : Continuous (extendPath hT w) :=
  w.continuous.comp continuous_projIcc

private lemma prefix_bound {v : ℝ → X d → X d} {K : ℝ≥0}
    (hv : ∀ t, LipschitzWith K (v t)) {T R : ℝ} (_hR : 0 ≤ R)
    {w u F G : ℝ → X d} (hFc : Continuous F) (hGc : Continuous G)
    (hF : ∀ s ∈ Ico 0 T, HasDerivAt F (v s (F s + Real.sqrt 2 • w s)) s)
    (hG : ∀ s ∈ Ico 0 T, HasDerivAt G (v s (G s + Real.sqrt 2 • u s)) s)
    (h0 : F 0 = G 0) (hwu : ∀ s ∈ Icc 0 T, dist (w s) (u s) ≤ R) (hT : 0 ≤ T) :
    dist (F T + Real.sqrt 2 • w T) (G T + Real.sqrt 2 • u T) ≤
      (Real.sqrt 2 * Real.exp (((K:ℝ)+1)*T)) * R := by
  let k : ℝ≥0 := K+1
  have hk : (0 : ℝ) < k := by dsimp [k]; positivity
  have hv' (t : ℝ) : LipschitzWith k (v t) := (hv t).weaken (by dsimp [k]; simp)
  let b (t : ℝ) (x : X d) := v t (x + Real.sqrt 2 • w t)
  have hl (t : ℝ) : LipschitzWith k (b t) := by
    intro x y
    simpa [b, edist_add_right] using hv' t (x + Real.sqrt 2 • w t) (y + Real.sqrt 2 • w t)
  have hε : ∀ s ∈ Ico 0 T,
      dist (v s (G s + Real.sqrt 2 • u s)) (b s (G s)) ≤ (k:ℝ)*(Real.sqrt 2*R) := by
    intro s hs
    apply (hv' s).dist_le_mul .. |>.trans
    apply mul_le_mul_of_nonneg_left _ k.2
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg (Real.sqrt_nonneg _), dist_comm]
    exact mul_le_mul_of_nonneg_left (hwu s ⟨hs.1, hs.2.le⟩) (Real.sqrt_nonneg _)
  have h := dist_le_of_approx_trajectories_ODE (v := b) (εf := 0)
    (εg := (k:ℝ)*(Real.sqrt 2*R)) (δ := 0) hl hFc.continuousOn
    (fun s hs => (hF s hs).hasDerivWithinAt) (fun s _ => le_of_eq (dist_self _)) hGc.continuousOn
    (fun s hs => (hG s hs).hasDerivWithinAt) hε (by rw [h0, dist_self]) T ⟨hT, le_rfl⟩
  simp only [zero_add, sub_zero, gronwallBound_of_K_ne_0 hk.ne', zero_mul, zero_add,
    mul_div_cancel_left₀ _ hk.ne'] at h
  have e := dist_add_add_le (F T) (Real.sqrt 2 • w T) (G T) (Real.sqrt 2 • u T)
  rw [dist_smul₀, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at e
  have en := mul_le_mul_of_nonneg_left (hwu T ⟨hT, le_rfl⟩) (Real.sqrt_nonneg 2)
  change dist (F T + Real.sqrt 2 • w T) (G T + Real.sqrt 2 • u T) ≤
    (Real.sqrt 2 * Real.exp ((k:ℝ)*T))*R
  nlinarith only [h, e, en]

set_option maxHeartbeats 800000 in
private lemma response (v : ℝ → X d → X d) (L K : ℝ≥0)
    (hvc : Continuous (Function.uncurry v)) (hvK : ∀ t, LipschitzWith K (v t))
    (hvL : ∀ t z, ‖v t z‖ ≤ L) (T : ℝ) (hT : 0 ≤ T) (z₀ : X d) :
    ∃ S : Paths d T → Paths d T, Continuous S ∧
        (∀ w (t : Icc (0:ℝ) T), S w t = z₀ +
          (∫ s in (0:ℝ)..t, v s (extendPath hT (S w) s)) + Real.sqrt 2 • w t) ∧
        (∀ w u (t : Icc (0:ℝ) T), (∀ s : Icc (0:ℝ) T, s ≤ t → w s = u s) →
          S w t = S u t) := by
  classical
  choose g hc he using fun w : Paths d T =>
    offset_solution v L K hvc hvK hvL T hT (extendPath hT w) (ext_cont hT w) z₀
  let vel (w : Paths d T) (s : ℝ) := v s (g w s + Real.sqrt 2 • extendPath hT w s)
  have hvel (w : Paths d T) : Continuous (vel w) :=
    hvc.comp (continuous_id.prodMk ((hc w).add ((ext_cont hT w).const_smul (Real.sqrt 2))))
  let F (w : Paths d T) (t : ℝ) := z₀ + ∫ s in (0:ℝ)..t, vel w s
  have dF (w : Paths d T) (s : ℝ) : HasDerivAt (F w) (vel w s) s :=
    (intervalIntegral.integral_hasDerivAt_right ((hvel w).intervalIntegrable ..)
      (hvel w).stronglyMeasurable.stronglyMeasurableAtFilter (hvel w).continuousAt).const_add z₀
  have hF (w : Paths d T) : Continuous (F w) := continuous_iff_continuousAt.2
    (fun t => (dF w t).continuousAt)
  have eqF (w : Paths d T) (s : ℝ) (hs : s ∈ Icc 0 T) : g w s = F w s := he w s hs
  have dF' (w : Paths d T) (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (F w) (v s (F w s + Real.sqrt 2 • extendPath hT w s)) s := by
    rw [← eqF w s hs]
    exact dF w s
  let S (w : Paths d T) : Paths d T :=
    ⟨fun t => F w t + Real.sqrt 2 • w t, ((hF w).comp continuous_subtype_val).add
      (w.continuous.const_smul (Real.sqrt 2))⟩
  have cmp (w u : Paths d T) (t : Icc (0:ℝ) T) {R : ℝ} (hR : 0 ≤ R)
      (hu : ∀ s : Icc (0:ℝ) T, s ≤ t → dist (w s) (u s) ≤ R) :
      dist (S w t) (S u t) ≤ (Real.sqrt 2 * Real.exp (((K:ℝ)+1)*(t:ℝ)))*R := by
    have q := prefix_bound hvK hR (w := extendPath hT w) (u := extendPath hT u) (T := (t:ℝ))
      (hF w) (hF u) (fun s hs => dF' w s ⟨hs.1, hs.2.le.trans t.2.2⟩)
      (fun s hs => dF' u s ⟨hs.1, hs.2.le.trans t.2.2⟩) (by simp [F])
      (fun s hs => by
        have hx : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
        simpa only [extendPath, projIcc_of_mem _ hx] using hu ⟨s,hx⟩ hs.2) t.2.1
    simpa only [S, ContinuousMap.coe_mk, ext_at] using q
  refine ⟨S, ?_, ?_, ?_⟩
  · let M : ℝ≥0 := ⟨Real.sqrt 2 * Real.exp (((K:ℝ)+1)*T), by positivity⟩
    apply LipschitzWith.continuous (K := M)
    apply LipschitzWith.of_dist_le_mul
    intro w u
    apply (ContinuousMap.dist_le (by positivity : (0:ℝ) ≤ (M:ℝ) * dist w u)).mpr
    intro t
    apply (cmp w u t dist_nonneg (fun s _ => ContinuousMap.dist_apply_le_dist s)).trans
    change (Real.sqrt 2 * Real.exp (((K:ℝ)+1)*(t:ℝ))) * dist w u ≤
      (Real.sqrt 2 * Real.exp (((K:ℝ)+1)*T)) * dist w u
    gcongr
    exact t.2.2
  · intro w t
    change F w t + _ = _ + _
    congr 1
    unfold F
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.2.1] at hs
    have hsT : s ∈ Icc (0:ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
    simp only [vel, extendPath, S, ContinuousMap.coe_mk, projIcc_of_mem _ hsT, eqF w s hsT]
  · intro w u t heq
    apply dist_le_zero.mp
    simpa using cmp w u t (le_rfl : (0:ℝ) ≤ 0) (fun s hs => by rw [heq s hs, dist_self])

private lemma brownian_symbol (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : I d → ℝ≥0 → Ω → ℝ) (hw : ∀ i, IsBrownianReal (W i) P)
    (hind : ∀ h, iIndepFun (fun i => W i h) P) (h : ℝ≥0) (k : I d → ℝ) :
    charFun (P.map (fun ω => WithLp.toLp 2 (fun i => W i h ω)))
      (WithLp.toLp 2 (fun i => Real.sqrt 2 * k i)) =
      Complex.exp (-(h:ℂ) * ∑ i, (k i : ℂ)^2) := by
  let q : EuclideanSpace ℝ (I d) := WithLp.toLp 2 (fun i => Real.sqrt 2 * k i)
  have hind' := (iIndepFun_iff_charFun_pi (fun i => (hw i).toIsPreBrownianReal.aemeasurable h)).mp (hind h) q
  rw [hind', Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [((hw i).toIsPreBrownianReal.hasLaw_eval h).map_eq, charFun_gaussianReal]
  change Complex.exp (((Real.sqrt 2 * k i : ℝ) : ℂ) * (0:ℝ) * Complex.I -
    (h:ℂ) * ((Real.sqrt 2 * k i : ℝ) : ℂ)^2 / 2) = _
  congr 1
  push_cast
  rw [mul_pow]
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [hs]
  ring

private def gc : ℝ := (Real.sqrt (2 * Real.pi * (2 / 3)))⁻¹ *
  (Real.sqrt (2 * Real.pi * (1 / 2)))⁻¹

private lemma gaussian_form (x y : ℝ) :
    gJoint x y = gc * Real.exp (-(x^2 - x*y + y^2)) := by
  unfold gJoint gMarg gaussianPDFReal gc
  push_cast
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

private lemma gaussian_symm (x y : ℝ) : gJoint x y = gJoint y x := by
  rw [gaussian_form, gaussian_form y x]
  congr 2
  ring

private lemma xscore (x y : ℝ) :
    HasDerivAt (fun u => gJoint u y) ((-2*x+y)*gJoint x y) x := by
  simp only [gaussian_form]
  convert (((((hasDerivAt_id x).pow 2).sub ((hasDerivAt_id x).mul_const y)).add_const
    (y^2)).neg.exp.const_mul gc) using 1 <;> first | rfl | (change (-2*x+y)*(gc*Real.exp (-(x^2-x*y+y^2))) = gc*(Real.exp (-(x^2-x*y+y^2)) * -(2*x^1*1-1*y)); ring)

private lemma yscore (x y : ℝ) :
    HasDerivAt (fun v => gJoint x v) ((x-2*y)*gJoint x y) y := by
  simpa only [gaussian_symm x, sub_eq_add_neg, neg_mul, add_comm] using xscore y x

private lemma gmarg_left (x : ℝ) : (∫ y, gJoint x y) = gMarg x := by
  simp only [gJoint, integral_const_mul, integral_gaussianPDFReal_eq_one (x/2)
    (v := (1/2 : ℝ≥0)) (by norm_num), mul_one]

private lemma corrected_stationary (x y : ℝ) :
    scalarForward gJoint (fun u v => -2*u+v) (fun u v => u-2*v) x y = 0 := by
  have h₁ : (fun u => deriv (fun w => gJoint w y) u - gJoint u y * (-2*u+y)) = fun _ => 0 := by
    funext u
    rw [(xscore u y).deriv]
    ring
  have h₂ : (fun v => deriv (fun w => gJoint x w) v - gJoint x v * (x-2*v)) = fun _ => 0 := by
    funext v
    rw [(yscore x v).deriv]
    ring
  rw [scalarForward, h₁, h₂]
  simp

private lemma incorrect_at_origin :
    scalarForward gJoint (fun u _ => -3*u/2) (fun _ v => -3*v/2) 0 0 = -gJoint 0 0 := by
  have h₁ : (fun u => deriv (fun w => gJoint w 0) u - gJoint u 0 * (-3*u/2)) =
      fun u => (-u/2) * gJoint u 0 := by
    funext u
    rw [(xscore u 0).deriv]
    ring
  have h₂ : (fun v => deriv (fun w => gJoint 0 w) v - gJoint 0 v * (-3*v/2)) =
      fun v => (-v/2) * gJoint 0 v := by
    funext v
    rw [(yscore 0 v).deriv]
    ring
  have hlin : HasDerivAt (fun u : ℝ => -u/2) (-1/2) 0 := ((hasDerivAt_id (0:ℝ)).neg.div_const 2)
  rw [scalarForward, h₁, h₂, (hlin.fun_mul (xscore 0 0)).deriv, (hlin.fun_mul (yscore 0 0)).deriv]
  ring

private lemma example_result :
    (∀ x, ∫ y, gJoint x y = gMarg x) ∧ (∀ y, ∫ x, gJoint x y = gMarg y) ∧
    (∫ x, gMarg x = 1) ∧
    (∀ x y, scalarForward gJoint (fun u v => -2*u+v) (fun u v => u-2*v) x y = 0) ∧
    scalarForward gJoint (fun u _ => -3*u/2) (fun _ v => -3*v/2) 0 0 < 0 := by
  refine ⟨gmarg_left, fun y => ?_, integral_gaussianPDFReal_eq_one 0 (by norm_num),
    corrected_stationary, ?_⟩
  · simpa only [gaussian_symm y] using gmarg_left y
  · rw [incorrect_at_origin, neg_lt_zero]
    exact mul_pos (gaussianPDFReal_pos _ _ _ (by norm_num)) (gaussianPDFReal_pos _ _ _ (by norm_num))

end CorrelatedDiffusion

open CorrelatedDiffusion

theorem OMA.solution : type_of% @OMA.S_mo_302504.main := by
  refine ⟨?_, fun _ => weak_evolution, fun _ => response, fun _ => brownian_symbol, example_result⟩
  intro d c p a b hp _ hma hmb ha hb hps hcs hmas hmbs has hbs
  obtain ⟨hU, hflux⟩ := field_data c p a b hp hma hmb ha hb hps hcs hmas hmbs has hbs
  exact ⟨hflux, forward_identity hflux, generator_identity hps hU hflux⟩

end
