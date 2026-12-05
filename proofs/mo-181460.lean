import OMAStatements.S_mo_181460

open MeasureTheory

namespace OMAAux

lemma mv_bound (f : ℝ → ℝ) (hf : Differentiable ℝ f) (C : ℝ) (hC : ∀ x, |deriv f x| ≤ C) (a b : ℝ) :
    |f b - f a| ≤ C * |b - a| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Set.univ) (x := a) (y := b)
    (fun x _ => hf x) (fun x _ => by simpa [Real.norm_eq_abs] using hC x) convex_univ trivial trivial
  simpa [Real.norm_eq_abs] using this

lemma taylor_K (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (K : NNReal) (hK : LipschitzWith K (deriv g))
    (a b : ℝ) : |g (a + b) - g a - deriv g a * b| ≤ K * b ^ 2 := by
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  set f : ℝ → ℝ := fun t => g t - deriv g a * t with hfdef
  have hfd : ∀ t, HasDerivAt f (deriv g t - deriv g a) t := by
    intro t
    have h1 := (hd t).hasDerivAt
    have h2 := (hasDerivAt_id t).const_mul (deriv g a)
    simp only [id, mul_one] at h2
    exact h1.sub h2
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Set.uIcc a (a + b))
    (x := a) (y := a + b) (C := K * |b|)
    (fun x _ => (hfd x).differentiableAt) (fun x hx => by
      rw [(hfd x).deriv, Real.norm_eq_abs]
      have := hK.dist_le_mul x a
      rw [Real.dist_eq, Real.dist_eq] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ K.2)
      rcases Set.mem_uIcc.1 hx with h | h
      · rw [abs_of_nonneg (show (0:ℝ) ≤ x - a by linarith), abs_of_nonneg (show (0:ℝ) ≤ b by linarith)]; linarith
      · rw [abs_of_nonpos (show x - a ≤ 0 by linarith), abs_of_nonpos (show b ≤ 0 by linarith)]; linarith)
    (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [hfdef, Real.norm_eq_abs] at key
  have e : g (a + b) - deriv g a * (a + b) - (g a - deriv g a * a) = g (a + b) - g a - deriv g a * b := by ring
  rw [e, add_sub_cancel_left] at key
  calc _ ≤ K * |b| * |b| := key
    _ = K * b ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

lemma rpow_bound (A B θ x : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hx : 0 ≤ x)
    (r : ℝ) (h1 : r ≤ A * x ^ 2) (h2 : r ≤ B * x) : r ≤ (A + B) * x ^ (1 + θ) := by
  rcases hx.eq_or_lt with h0 | hx
  · subst h0; have : (0:ℝ) ^ (1 + θ) = 0 := Real.zero_rpow (by linarith)
    rw [this]; nlinarith
  rcases le_total x 1 with h | h
  · have : x ^ (2:ℝ) ≤ x ^ (1 + θ) := Real.rpow_le_rpow_of_exponent_ge hx h (by linarith)
    rw [← Real.rpow_natCast] at h1
    push_cast at h1
    have : 0 ≤ B * x ^ (1 + θ) := by positivity
    nlinarith
  · have : x ^ (1:ℝ) ≤ x ^ (1 + θ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
    rw [Real.rpow_one] at this
    have : 0 ≤ A * x ^ (1 + θ) := by positivity
    nlinarith

lemma rpow_bound' (A B θ x : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hx : 0 ≤ x)
    (r : ℝ) (h1 : r ≤ A * x) (h2 : r ≤ B) : r ≤ (A + B) * x ^ θ := by
  rcases hx.eq_or_lt with h0 | hx
  · subst h0; have : 0 ≤ (A + B) * (0:ℝ) ^ θ := by positivity
    nlinarith
  rcases le_total x 1 with h | h
  · have : x ^ (1:ℝ) ≤ x ^ θ := Real.rpow_le_rpow_of_exponent_ge hx h hθ1
    rw [Real.rpow_one] at this
    have : 0 ≤ B * x ^ θ := by positivity
    nlinarith
  · have : 1 ≤ x ^ θ := Real.one_le_rpow h hθ
    have : 0 ≤ A * x ^ θ := by positivity
    nlinarith

lemma pt_rem (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (M : ℝ) (hM : ∀ x, |deriv g x| ≤ M)
    (K : NNReal) (hK : LipschitzWith K (deriv g)) (θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (a b : ℝ) :
    |g (a + b) - g a - deriv g a * b| ≤ (K + 2 * M) * |b| ^ (1 + θ) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  apply rpow_bound _ _ _ _ K.2 (by linarith) hθ hθ1 (abs_nonneg _)
  · rw [sq_abs]; exact taylor_K g hg K hK a b
  · have h1 := mv_bound g (hg.differentiable (by norm_num)) M hM a (a + b)
    rw [add_sub_cancel_left] at h1
    have h2 : |deriv g a * b| ≤ M * |b| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM a) (abs_nonneg _)
    calc _ ≤ |g (a + b) - g a| + |deriv g a * b| := abs_sub _ _
      _ ≤ _ := by linarith

lemma pt_der (g : ℝ → ℝ) (M : ℝ) (hM : ∀ x, |deriv g x| ≤ M)
    (K : NNReal) (hK : LipschitzWith K (deriv g)) (θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (a c : ℝ) :
    |deriv g a - deriv g c| ≤ (K + 2 * M) * |a - c| ^ θ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  apply rpow_bound' _ _ _ _ K.2 (by linarith) hθ hθ1 (abs_nonneg _)
  · have := hK.dist_le_mul a c; rwa [Real.dist_eq, Real.dist_eq] at this
  · have := abs_sub (deriv g a) (deriv g c); have := hM a; have := hM c; linarith


section est
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma rem_est (f b : α → ℝ) (A θ : ℝ) (hA : 0 ≤ A) (hθ : 0 ≤ θ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ A * ‖b x‖ ^ (1 + θ)) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal A * eLpNorm b (ENNReal.ofReal (2 * (1 + θ))) μ ^ (1 + θ) := by
  calc eLpNorm f 2 μ ≤ eLpNorm (A • fun x => ‖b x‖ ^ (1 + θ)) 2 μ :=
        eLpNorm_mono_ae_real (by simpa [Pi.smul_apply, smul_eq_mul] using h)
    _ = ‖A‖ₑ * eLpNorm (fun x => ‖b x‖ ^ (1 + θ)) 2 μ := eLpNorm_const_smul _ _ _ _
    _ = _ := by
      rw [eLpNorm_norm_rpow b (by linarith), Real.enorm_of_nonneg hA,
        ENNReal.ofReal_mul (by norm_num)]
      norm_num

lemma holder_est (f d b : α → ℝ) (hd : AEStronglyMeasurable d μ) (hb : AEStronglyMeasurable b μ)
    (A θ : ℝ) (hA : 0 ≤ A) (hθ : 0 < θ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ A * (‖d x‖ ^ θ * ‖b x‖)) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal A * (eLpNorm d (ENNReal.ofReal (2 * (1 + θ))) μ ^ θ *
      eLpNorm b (ENNReal.ofReal (2 * (1 + θ))) μ) := by
  have hT : ENNReal.HolderTriple (ENNReal.ofReal (2 * (1 + θ) / θ)) (ENNReal.ofReal (2 * (1 + θ))) 2 := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have : (2 * (1 + θ) / θ)⁻¹ + (2 * (1 + θ))⁻¹ = (2:ℝ)⁻¹ := by
      field_simp; ring
    rw [this, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hd' : AEStronglyMeasurable (fun x => ‖d x‖ ^ θ) μ :=
    (hd.norm.aemeasurable.pow_const θ).aestronglyMeasurable
  have H := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := ENNReal.ofReal (2 * (1 + θ) / θ))
    (q := ENNReal.ofReal (2 * (1 + θ))) (r := 2) hd' hb.norm (fun s t => s * t) 1
    (Filter.Eventually.of_forall fun x => by simp [norm_mul])
  calc eLpNorm f 2 μ ≤ eLpNorm (A • fun x => ‖d x‖ ^ θ * ‖b x‖) 2 μ :=
        eLpNorm_mono_ae_real (by simpa [Pi.smul_apply, smul_eq_mul] using h)
    _ = ‖A‖ₑ * eLpNorm (fun x => ‖d x‖ ^ θ * ‖b x‖) 2 μ := eLpNorm_const_smul _ _ _ _
    _ ≤ _ := by
      rw [Real.enorm_of_nonneg hA]
      gcongr
      refine H.trans (le_of_eq ?_)
      rw [eLpNorm_norm, eLpNorm_norm_rpow d hθ, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hθ.ne']
      simp
end est

section mult
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma memLp_mul (a : α → ℝ) (ha : AEStronglyMeasurable a μ) (M : ℝ) (hM : ∀ x, |a x| ≤ M)
    (f : Lp ℝ 2 μ) : MemLp (fun x => a x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (ha.mul (Lp.aestronglyMeasurable f)) (Filter.Eventually.of_forall fun x => by
    rw [norm_mul, Real.norm_eq_abs (a x)]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

noncomputable def mulL (a : α → ℝ) (ha : AEStronglyMeasurable a μ) (M : ℝ) (hM : ∀ x, |a x| ≤ M) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul a ha M hM f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mul a ha M hM (f+g)),
          MemLp.coeFn_toLp (memLp_mul a ha M hM f), MemLp.coeFn_toLp (memLp_mul a ha M hM g),
          Lp.coeFn_add f g, Lp.coeFn_add ((memLp_mul a ha M hM f).toLp _)
            ((memLp_mul a ha M hM g).toLp _)] with x h1 h2 h3 h4 h5
        rw [h5, Pi.add_apply, h1, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mul a ha M hM (c • f)),
          MemLp.coeFn_toLp (memLp_mul a ha M hM f),
          Lp.coeFn_smul c f, Lp.coeFn_smul c ((memLp_mul a ha M hM f).toLp _)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h4, Pi.smul_apply, h1, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    M (fun f => Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [MemLp.coeFn_toLp (memLp_mul a ha M hM f)] with x hx
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hx, norm_mul, Real.norm_eq_abs (a x)]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)))

lemma mulL_ae (a : α → ℝ) (ha : AEStronglyMeasurable a μ) (M : ℝ) (hM : ∀ x, |a x| ≤ M)
    (f : Lp ℝ 2 μ) : mulL a ha M hM f =ᵐ[μ] fun x => a x * f x :=
  MemLp.coeFn_toLp (memLp_mul a ha M hM f)
end mult

section abs
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem abstract_C1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] Lp ℝ 2 μ) (θ C : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C)
    (hL : ∀ v, eLpNorm (L v) (ENNReal.ofReal (2 * (1 + θ))) μ ≤ ENNReal.ofReal (C * ‖v‖))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (M : ℝ) (hM : ∀ x, |deriv g x| ≤ M) (K : NNReal)
    (hK : LipschitzWith K (deriv g))
    (N : V → Lp ℝ 2 μ) (hN : ∀ v, N v =ᵐ[μ] fun x => g (L v x)) : ContDiff ℝ 1 N := by
  have hgc : Continuous (deriv g) := hK.continuous
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set A : ℝ := (K : ℝ) + 2 * M with hAdef
  have hA : 0 ≤ A := by have := K.2; positivity
  let D : V → V →L[ℝ] Lp ℝ 2 μ := fun v =>
    (mulL (fun x => deriv g (L v x)) (hgc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      M (fun x => hM _)).comp L
  have hDae : ∀ v h, ⇑(D v h) =ᵐ[μ] fun x => deriv g (L v x) * L h x := fun v h =>
    mulL_ae (fun x => deriv g (L v x)) (hgc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      M (fun x => hM _) (L h)
  have hq : ∀ v, eLpNorm (L v) (ENNReal.ofReal (2 * (1 + θ))) μ ^ θ ≤ ENNReal.ofReal ((C * ‖v‖) ^ θ) := by
    intro v
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ.le]
    gcongr
    exact hL v
  have hq1 : ∀ v, eLpNorm (L v) (ENNReal.ofReal (2 * (1 + θ))) μ ^ (1 + θ) ≤
      ENNReal.ofReal ((C * ‖v‖) ^ (1 + θ)) := by
    intro v
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
    gcongr
    exact hL v
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨D, ?_, ?_⟩
  · have key : ∀ v w, ‖D v - D w‖ ≤ A * (C * ‖v - w‖) ^ θ * C := by
      intro v w
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro h
      rw [Lp.norm_def]
      have hae : ⇑((D v - D w) h) =ᵐ[μ] fun x => (deriv g (L v x) - deriv g (L w x)) * L h x := by
        filter_upwards [hDae v h, hDae w h, Lp.coeFn_sub (D v h) (D w h)] with x h1 h2 h3
        rw [show (D v - D w) h = D v h - D w h from rfl, h3, Pi.sub_apply, h1, h2]; ring
      have hdiff : ⇑(L (v - w)) =ᵐ[μ] fun x => L v x - L w x := by
        filter_upwards [Lp.coeFn_sub (L v) (L w)] with x h1
        rw [map_sub, h1, Pi.sub_apply]
      have H := holder_est (⇑((D v - D w) h)) (L (v - w)) (L h) (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _) A θ hA hθ (by
          filter_upwards [hae, hdiff] with x h1 h2
          rw [h1, h2, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (pt_der g M hM K hK θ hθ.le hθ1 _ _) (abs_nonneg _))
      apply ENNReal.toReal_le_of_le_ofReal (by positivity)
      refine H.trans ?_
      calc ENNReal.ofReal A * (eLpNorm (L (v - w)) (ENNReal.ofReal (2 * (1 + θ))) μ ^ θ *
            eLpNorm (L h) (ENNReal.ofReal (2 * (1 + θ))) μ)
          ≤ ENNReal.ofReal A * (ENNReal.ofReal ((C * ‖v - w‖) ^ θ) * ENNReal.ofReal (C * ‖h‖)) := by
            gcongr
            · exact hq _
            · exact hL _
        _ = ENNReal.ofReal (A * (C * ‖v - w‖) ^ θ * C * ‖h‖) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA]; ring_nf
    rw [continuous_iff_continuousAt]; intro v
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun w => key w v)
    have hc : Continuous fun w : V => A * (C * ‖w - v‖) ^ θ * C := by
      have : Continuous fun w : V => (C * ‖w - v‖) ^ θ :=
        (continuous_const.mul (continuous_id.sub continuous_const).norm).rpow_const
          (fun _ => Or.inr hθ.le)
      exact (continuous_const.mul this).mul continuous_const
    have := hc.tendsto v
    simpa [Real.zero_rpow hθ.ne'] using this
  · intro v
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have key : ∀ h, ‖N (v + h) - N v - D v h‖ ≤ A * (C * ‖h‖) ^ (1 + θ) := by
      intro h
      rw [Lp.norm_def]
      have hae : ⇑(N (v + h) - N v - D v h) =ᵐ[μ]
          fun x => g (L v x + L h x) - g (L v x) - deriv g (L v x) * L h x := by
        filter_upwards [hDae v h, hN (v + h), hN v, Lp.coeFn_sub (N (v + h) - N v) (D v h),
          Lp.coeFn_sub (N (v + h)) (N v), Lp.coeFn_add (L v) (L h)] with x h1 h2 h3 h4 h5 h6
        rw [h4, Pi.sub_apply, h5, Pi.sub_apply, h1, h2, h3, map_add, h6, Pi.add_apply]
      have H := rem_est (μ := μ) (⇑(N (v + h) - N v - D v h)) (L h) A θ hA hθ.le (by
        filter_upwards [hae] with x h1
        rw [h1, Real.norm_eq_abs, Real.norm_eq_abs]
        exact pt_rem g hg M hM K hK θ hθ.le hθ1 _ _)
      apply ENNReal.toReal_le_of_le_ofReal (by positivity)
      refine H.trans ?_
      rw [ENNReal.ofReal_mul hA]
      gcongr
      exact hq1 h
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have ht : Filter.Tendsto (fun h : V => A * C ^ (1 + θ) * ‖h‖ ^ θ) (nhds 0) (nhds 0) := by
      have : Continuous fun h : V => A * C ^ (1 + θ) * ‖h‖ ^ θ :=
        continuous_const.mul (continuous_norm.rpow_const (fun _ => Or.inr hθ.le))
      simpa [Real.zero_rpow hθ.ne'] using this.tendsto 0
    filter_upwards [(ht.eventually (gt_mem_nhds hc))] with h hh
    refine (key h).trans ?_
    rw [Real.mul_rpow hC (norm_nonneg _), Real.rpow_add' (norm_nonneg _) (by linarith), Real.rpow_one]
    have := norm_nonneg h
    calc A * (C ^ (1 + θ) * (‖h‖ * ‖h‖ ^ θ)) = (A * C ^ (1 + θ) * ‖h‖ ^ θ) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le this
end abs

section prodn
lemma eLpNorm_prod_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [SFinite ν] (f : X → ℝ) (h : Y → ℝ) (hf : AEStronglyMeasurable f μ)
    (hh : AEStronglyMeasurable h ν) (p : ENNReal) (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    eLpNorm (fun z : X × Y => f z.1 * h z.2) p (μ.prod ν) = eLpNorm f p μ * eLpNorm h p ν := by
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt, enorm_mul]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
  rw [lintegral_prod_mul (hf.enorm.pow_const _) (hh.enorm.pow_const _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

lemma fderiv_prod_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → ℝ) (χ : F → ℝ)
    (hφ : Differentiable ℝ φ) (hχ : Differentiable ℝ χ) (z : E × F) :
    ‖fderiv ℝ (fun z : E × F => φ z.1 * χ z.2) z‖ ≤
      ‖fderiv ℝ φ z.1‖ * ‖χ z.2‖ + ‖φ z.1‖ * ‖fderiv ℝ χ z.2‖ := by
  have h1 : HasFDerivAt (fun z : E × F => φ z.1) ((fderiv ℝ φ z.1).comp (ContinuousLinearMap.fst ℝ E F)) z :=
    (hφ z.1).hasFDerivAt.comp z (hasFDerivAt_fst)
  have h2 : HasFDerivAt (fun z : E × F => χ z.2) ((fderiv ℝ χ z.2).comp (ContinuousLinearMap.snd ℝ E F)) z :=
    (hχ z.2).hasFDerivAt.comp z (hasFDerivAt_snd)
  have h3 : HasFDerivAt (fun z : E × F => φ z.1 * χ z.2) _ z := h1.mul h2
  rw [h3.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm, norm_smul, norm_smul]
  have c1 : ‖(fderiv ℝ φ z.1).comp (ContinuousLinearMap.fst ℝ E F)‖ ≤ ‖fderiv ℝ φ z.1‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ E F) (norm_nonneg (fderiv ℝ φ z.1)))
  have c2 : ‖(fderiv ℝ χ z.2).comp (ContinuousLinearMap.snd ℝ E F)‖ ≤ ‖fderiv ℝ χ z.2‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ E F) (norm_nonneg (fderiv ℝ χ z.2)))
  calc _ ≤ ‖χ z.2‖ * ‖fderiv ℝ φ z.1‖ + ‖φ z.1‖ * ‖fderiv ℝ χ z.2‖ :=
        add_le_add (mul_le_mul_of_nonneg_left c1 (norm_nonneg _)) (mul_le_mul_of_nonneg_left c2 (norm_nonneg _))
    _ = _ := by ring
end prodn

section sob
abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma hpq_aux (n : ℕ) : ((2 : NNReal)⁻¹ : NNReal) - ((n : ℝ) + 3)⁻¹ ≤ (2 * (1 + 1 / ((n : ℝ) + 1)))⁻¹ := by
  have h1 : (0:ℝ) < n + 1 := by positivity
  have e : (2 * (1 + 1 / ((n : ℝ) + 1)))⁻¹ = (n + 1) / (2 * (n + 2)) := by
    field_simp; ring
  rw [e]
  push_cast
  rw [show (2:ℝ)⁻¹ - ((n:ℝ) + 3)⁻¹ = (n + 1) / (2 * (n + 3)) by field_simp; ring]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem sobolev_smooth (n : ℕ) (Ω : Set (EE n)) (hΩ : Bornology.IsBounded Ω) :
    ∃ C₀ : ENNReal, C₀ ≠ ⊤ ∧ ∀ φ : EE n → ℝ, ContDiff ℝ 1 φ → φ.support ⊆ Ω →
      eLpNorm φ (ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1)))) volume ≤
        C₀ * (eLpNorm φ 2 volume + eLpNorm (fderiv ℝ φ) 2 volume) := by
  set F := EuclideanSpace ℝ (Fin 3)
  let b : ContDiffBump (0 : F) := ⟨1, 2, by norm_num, by norm_num⟩
  set χ : F → ℝ := ⇑b with hχdef
  have hχc : ContDiff ℝ 1 χ := b.contDiff
  have hχs : HasCompactSupport χ := b.hasCompactSupport
  have hχcont : Continuous χ := hχc.continuous
  have hDχcont : Continuous (fderiv ℝ χ) := hχc.continuous_fderiv one_ne_zero
  set μ' := (volume : Measure (EE n)).prod (volume : Measure F)
  set qr : NNReal := Real.toNNReal (2 * (1 + 1 / ((n : ℝ) + 1))) with hqr
  have hqr_real : (qr : ℝ) = 2 * (1 + 1 / ((n : ℝ) + 1)) := Real.coe_toNNReal _ (by positivity)
  have hq_eq : ((qr : NNReal) : ENNReal) = ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1))) := rfl
  have hq0 : ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1))) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  set S : Set (EE n × F) := Ω ×ˢ tsupport χ
  have hS : Bornology.IsBounded S := hΩ.prod hχs.isCompact.isBounded
  set c := eLpNormLESNormFDerivOfLeConst ℝ μ' S 2 qr
  set X := eLpNorm χ (ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1)))) volume
  set B := eLpNorm χ 2 volume + eLpNorm (fderiv ℝ χ) 2 volume
  have hX0 : X ≠ 0 := by
    intro h
    rw [eLpNorm_eq_zero_iff hχcont.aestronglyMeasurable hq0] at h
    have := (Continuous.ae_eq_iff_eq volume hχcont continuous_const).1 h
    have h1 : χ 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have h2 := congrFun this 0
    have h3 : (1:ℝ) = 0 := h1.symm.trans h2
    norm_num at h3
  have hXt : X ≠ ⊤ := (hχcont.memLp_of_hasCompactSupport hχs).eLpNorm_ne_top
  have hBt : B ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨(hχcont.memLp_of_hasCompactSupport hχs).eLpNorm_ne_top,
     (hDχcont.memLp_of_hasCompactSupport (hχs.fderiv (𝕜 := ℝ))).eLpNorm_ne_top⟩
  refine ⟨c * B * X⁻¹, ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hBt) (ENNReal.inv_ne_top.2 hX0)
  intro φ hφ hsupp
  have hφcont : Continuous φ := hφ.continuous
  have hDφcont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  set Φ : EE n × F → ℝ := fun z => φ z.1 * χ z.2
  have hΦ : ContDiff ℝ 1 Φ := (hφ.comp contDiff_fst).mul (hχc.comp contDiff_snd)
  have hΦs : Φ.support ⊆ S := by
    intro z hz
    simp only [Function.mem_support, Φ, ne_eq, mul_eq_zero, not_or] at hz
    exact ⟨hsupp hz.1, subset_tsupport _ hz.2⟩
  have hGNS := eLpNorm_le_eLpNorm_fderiv_of_le (μ := μ') hΦ hΦs (p := 2) (q := qr) (by norm_num)
    (by simp [F, Module.finrank_prod]; norm_cast; omega) (by
      rw [hqr_real]
      have : (Module.finrank ℝ (EE n × F) : ℝ) = (n : ℝ) + 3 := by
        simp [F, Module.finrank_prod]
      rw [this]; exact hpq_aux n) hS
  rw [hq_eq, eLpNorm_prod_mul φ χ hφcont.aestronglyMeasurable hχcont.aestronglyMeasurable _ hq0
    ENNReal.ofReal_ne_top] at hGNS
  have hD : eLpNorm (fderiv ℝ Φ) 2 μ' ≤
      (eLpNorm φ 2 volume + eLpNorm (fderiv ℝ φ) 2 volume) * B := by
    calc eLpNorm (fderiv ℝ Φ) 2 μ'
        ≤ eLpNorm ((fun z : EE n × F => ‖fderiv ℝ φ z.1‖ * ‖χ z.2‖) +
            (fun z : EE n × F => ‖φ z.1‖ * ‖fderiv ℝ χ z.2‖)) 2 μ' :=
          eLpNorm_mono_ae_real (Filter.Eventually.of_forall fun z =>
            fderiv_prod_bound φ χ (hφ.differentiable one_ne_zero) (hχc.differentiable one_ne_zero) z)
      _ ≤ eLpNorm (fun z : EE n × F => ‖fderiv ℝ φ z.1‖ * ‖χ z.2‖) 2 μ' +
            eLpNorm (fun z : EE n × F => ‖φ z.1‖ * ‖fderiv ℝ χ z.2‖) 2 μ' :=
          eLpNorm_add_le (by fun_prop) (by fun_prop) (by norm_num)
      _ = eLpNorm (fderiv ℝ φ) 2 volume * eLpNorm χ 2 volume +
            eLpNorm φ 2 volume * eLpNorm (fderiv ℝ χ) 2 volume := by
          rw [eLpNorm_prod_mul (fun x => ‖fderiv ℝ φ x‖) (fun y => ‖χ y‖)
              hDφcont.norm.aestronglyMeasurable hχcont.norm.aestronglyMeasurable 2 (by norm_num) (by norm_num),
            eLpNorm_prod_mul (fun x => ‖φ x‖) (fun y => ‖fderiv ℝ χ y‖)
              hφcont.norm.aestronglyMeasurable hDχcont.norm.aestronglyMeasurable 2 (by norm_num) (by norm_num)]
          rw [eLpNorm_norm (f := fderiv ℝ χ), eLpNorm_norm (f := fderiv ℝ φ), eLpNorm_norm (f := χ),
            eLpNorm_norm (f := φ)]
      _ ≤ _ := by
          rw [add_mul]
          rw [add_comm (eLpNorm (fderiv ℝ φ) 2 volume * eLpNorm χ 2 volume)]
          gcongr
          all_goals first
            | exact le_self_add | exact le_add_self
  have key : eLpNorm φ (ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1)))) volume * X ≤
      c * ((eLpNorm φ 2 volume + eLpNorm (fderiv ℝ φ) 2 volume) * B) :=
    hGNS.trans (mul_le_mul_right hD _)
  calc eLpNorm φ (ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1)))) volume
      = eLpNorm φ (ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1)))) volume * X * X⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hX0 hXt, mul_one]
    _ ≤ c * ((eLpNorm φ 2 volume + eLpNorm (fderiv ℝ φ) 2 volume) * B) * X⁻¹ :=
        mul_le_mul_left key _
    _ = _ := by ring
end sob

section ext
open OMA.S_mo_181460

lemma grad_norm {n : ℕ} (φ : EE n → ℝ) (x : EE n) : ‖gradient φ x‖ = ‖fderiv ℝ φ x‖ := by
  simp [gradient]

lemma testPair_bound (n : ℕ) (Ω : Set (EE n)) (C₀ : ENNReal)
    (hC : ∀ φ : EE n → ℝ, ContDiff ℝ 1 φ → φ.support ⊆ Ω →
      eLpNorm φ (ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1)))) volume ≤
        C₀ * (eLpNorm φ 2 volume + eLpNorm (fderiv ℝ φ) 2 volume))
    (p) (hp : p ∈ testPairs Ω) :
    eLpNorm p.1 (ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1)))) ((volume : Measure (EE n)).restrict Ω) ≤
      C₀ * ENNReal.ofReal (‖p.1‖ + ‖p.2‖) := by
  obtain ⟨φ, hφ, hcs, hts, h1, h2⟩ := hp
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hs : φ.support ⊆ Ω := (subset_tsupport φ).trans hts
  have e0 : eLpNorm (p.1 : EE n → ℝ) (ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1))))
      ((volume : Measure (EE n)).restrict Ω) ≤
      eLpNorm φ (ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1)))) volume := by
    rw [eLpNorm_congr_ae h1]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have e1 : ENNReal.ofReal ‖p.1‖ = eLpNorm φ 2 volume := by
    rw [ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae h1, eLpNorm_restrict_eq_of_support_subset hs]
  have e2 : ENNReal.ofReal ‖p.2‖ = eLpNorm (fderiv ℝ φ) 2 volume := by
    rw [ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae h2]
    rw [eLpNorm_congr_norm_ae (g := fderiv ℝ φ) (Filter.Eventually.of_forall fun x => grad_norm φ x)]
    exact eLpNorm_restrict_eq_of_support_subset ((support_fderiv_subset ℝ).trans hts)
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), e1, e2]
  exact e0.trans (hC φ hφ1 hs)

lemma span_sub (n : ℕ) (Ω : Set (EE n)) :
    (Submodule.span ℝ (testPairs Ω) : Set _) ⊆ testPairs Ω := by
  let T : Submodule ℝ (Lp ℝ 2 ((volume : Measure (EE n)).restrict Ω) ×
      Lp (EE n) 2 ((volume : Measure (EE n)).restrict Ω)) :=
    { carrier := testPairs Ω
      zero_mem' := by
        refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, ?_, ?_⟩
        · exact Lp.coeFn_zero _ _ _
        · filter_upwards [Lp.coeFn_zero (EE n) 2 ((volume : Measure (EE n)).restrict Ω)] with x hx
          rw [Prod.snd_zero, hx]
          exact (gradient_const (c := (0:ℝ)) (x := x)).symm
      add_mem' := by
        rintro a b ⟨φ, hφ, hcs, hts, h1, h2⟩ ⟨ψ, hψ, hcs', hts', h1', h2'⟩
        refine ⟨φ + ψ, hφ.add hψ, hcs.add hcs', ?_, ?_, ?_⟩
        · exact (closure_mono (Function.support_add φ ψ)).trans
            (closure_union.le.trans (Set.union_subset hts hts'))
        · filter_upwards [Lp.coeFn_add a.1 b.1, h1, h1'] with x hx e1 e2
          rw [Prod.fst_add, hx, Pi.add_apply, e1, e2, Pi.add_apply]
        · filter_upwards [Lp.coeFn_add a.2 b.2, h2, h2'] with x hx e1 e2
          rw [Prod.snd_add, hx, Pi.add_apply, e1, e2]
          simp only [gradient]
          rw [fderiv_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x), map_add]
      smul_mem' := by
        rintro c a ⟨φ, hφ, hcs, hts, h1, h2⟩
        refine ⟨fun x => c * φ x, contDiff_const.mul hφ, hcs.mul_left (f := fun _ => c), ?_, ?_, ?_⟩
        · exact (tsupport_smul_subset_right (fun _ => c) φ).trans hts
        · filter_upwards [Lp.coeFn_smul c a.1, h1] with x hx e1
          rw [Prod.smul_fst, hx, Pi.smul_apply, e1, smul_eq_mul]
        · filter_upwards [Lp.coeFn_smul c a.2, h2] with x hx e1
          rw [Prod.smul_snd, hx, Pi.smul_apply, e1]
          simp only [gradient]
          rw [fderiv_const_mul (hφ.differentiable (by simp) x), map_smul] }
  exact Submodule.span_le.2 (show testPairs Ω ⊆ (T : Set _) from fun x hx => hx)
end ext

section clo
open Filter Topology

lemma closed_T (n : ℕ) (Ω : Set (EE n)) (C₀ : ENNReal) (hC₀ : C₀ ≠ ⊤) :
    IsClosed {p : Lp ℝ 2 ((volume : Measure (EE n)).restrict Ω) ×
      Lp (EE n) 2 ((volume : Measure (EE n)).restrict Ω) |
      eLpNorm p.1 (ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1)))) ((volume : Measure (EE n)).restrict Ω) ≤
      C₀ * ENNReal.ofReal (‖p.1‖ + ‖p.2‖)} := by
  apply IsSeqClosed.isClosed
  intro x p hx hlim
  have h1 : Tendsto (fun k => (x k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h1
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
    (fun k => Lp.aestronglyMeasurable (x k).1) (Lp.aestronglyMeasurable p.1) h1
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  have hlow := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1))))
    (fun i => Lp.aestronglyMeasurable (x (ns i)).1) _ hae
  have hR : Tendsto (fun i => C₀ * ENNReal.ofReal (‖(x (ns i)).1‖ + ‖(x (ns i)).2‖)) atTop
      (𝓝 (C₀ * ENNReal.ofReal (‖p.1‖ + ‖p.2‖))) := by
    have h3 : Tendsto (fun i => x (ns i)) atTop (𝓝 p) := hlim.comp hns.tendsto_atTop
    have h2 : Continuous fun z : Lp ℝ 2 ((volume : Measure (EE n)).restrict Ω) ×
        Lp (EE n) 2 ((volume : Measure (EE n)).restrict Ω) => ‖z.1‖ + ‖z.2‖ := by fun_prop
    exact ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.tendsto _).comp ((h2.tendsto p).comp h3)) (Or.inr hC₀)
  show eLpNorm (p.1 : EE n → ℝ) (ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1))))
      ((volume : Measure (EE n)).restrict Ω) ≤ C₀ * ENNReal.ofReal (‖p.1‖ + ‖p.2‖)
  calc eLpNorm (p.1 : EE n → ℝ) (ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1))))
        ((volume : Measure (EE n)).restrict Ω)
      ≤ liminf (fun i => eLpNorm ((x (ns i)).1 : EE n → ℝ) (ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1))))
        ((volume : Measure (EE n)).restrict Ω)) atTop := hlow
    _ ≤ liminf (fun i => C₀ * ENNReal.ofReal (‖(x (ns i)).1‖ + ‖(x (ns i)).2‖)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun i => hx (ns i))
    _ = _ := hR.liminf_eq
end clo

end OMAAux

theorem OMA.solution : type_of% @OMA.S_mo_181460.main := by
  intro n Ω _hΩo hΩb g _hg0 hgW V hV N hN
  obtain ⟨hg, -, ⟨M, hM⟩, ⟨K, hK⟩⟩ := hgW
  obtain ⟨C₀, hC₀, hC⟩ := OMAAux.sobolev_smooth n Ω hΩb
  have hT : ∀ v : V, eLpNorm v.1.1 (ENNReal.ofReal (2 * (1 + 1 / ((n : ℝ) + 1))))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) ≤
      C₀ * ENNReal.ofReal (‖v.1.1‖ + ‖v.1.2‖) := by
    intro v
    have hv : v.1 ∈ (V : Set _) := v.2
    have hv' : v.1 ∈ closure (SetLike.coe (Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω))) := by
      have e : (V : Set _) = closure (SetLike.coe (Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω))) := by
        rw [hV, Submodule.topologicalClosure_coe]
      rw [← e]; exact hv
    have hsub := closure_minimal ((OMAAux.span_sub n Ω).trans
      (fun p hp => OMAAux.testPair_bound n Ω C₀ hC p hp)) (OMAAux.closed_T n Ω C₀ hC₀)
    exact hsub hv'
  refine OMAAux.abstract_C1 (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
    ((ContinuousLinearMap.fst ℝ _ _).comp V.subtypeL) (1 / ((n : ℝ) + 1)) (C₀.toReal * 2)
    (by positivity) (by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
    (by positivity) ?_ g hg M hM K hK N (fun v => hN v)
  intro v
  refine (hT v).trans ?_
  have h3 := ENNReal.toReal_nonneg (a := C₀)
  rw [show C₀ * ENNReal.ofReal (‖v.1.1‖ + ‖v.1.2‖) = ENNReal.ofReal (C₀.toReal * (‖v.1.1‖ + ‖v.1.2‖)) by
    rw [ENNReal.ofReal_mul h3, ENNReal.ofReal_toReal hC₀]]
  apply ENNReal.ofReal_le_ofReal
  have h1 : ‖v.1.1‖ ≤ ‖v‖ := norm_fst_le v.1
  have h2 : ‖v.1.2‖ ≤ ‖v‖ := norm_snd_le v.1
  nlinarith
