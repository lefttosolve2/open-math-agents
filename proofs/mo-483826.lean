import OMAStatements.S_mo_483826

open MeasureTheory Set
open scoped ENNReal NNReal

namespace OMA.S_mo_483826

private noncomputable def ray (p : Plane) (v : Plane) (t : ℝ) : Plane :=
  p + (t - 1) • (p.1 • v)

-- The extended integral also covers slices whose majorant is not integrable.
private theorem abs_sub_le_lintegral {r r' B : ℝ → ℝ}
    (hr : ∀ t, HasDerivAt r (r' t) t) (hB : Measurable B)
    (hbound : ∀ t ∈ Ioc (0 : ℝ) 1, |r' t| ≤ B t) :
    ENNReal.ofReal |r 1 - r 0| ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (B t) := by
  by_cases htop : (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (B t)) = ⊤
  · simp [htop]
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)] B :=
    (ae_restrict_iff' measurableSet_Ioc).2 <| Filter.Eventually.of_forall fun t ht =>
      (abs_nonneg _).trans (hbound t ht)
  have hbi : IntegrableOn B (Ioc (0 : ℝ) 1) :=
    ⟨hB.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).2 (lt_top_iff_ne_top.2 htop)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hbi hnonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [← intervalIntegral.integral_of_le zero_le_one]
  rw [← Real.norm_eq_abs]
  apply norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one
    (fun t _ => (hr t).continuousAt.continuousWithinAt)
    (fun t _ => (hr t).differentiableAt.differentiableWithinAt)
  · exact Filter.Eventually.of_forall fun t ht => by
      rw [(hr t).deriv, Real.norm_eq_abs]
      exact hbound t ⟨ht.1, ht.2.le⟩
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hbi

private theorem ray_deriv (p v : Plane) (t : ℝ) :
    HasDerivAt (ray p v) (p.1 • v) t := by
  unfold ray
  simpa only [id_eq, one_smul] using
    (HasDerivAt.const_add p (((hasDerivAt_id t).sub_const 1).smul_const (p.1 • v)))

private theorem line_bound {f : Plane → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (fderiv ℝ f))
    (hzero : ∀ p : Plane, p.1 ≤ 0 → f p = 0)
    (p v : Plane) (hp : 0 < p.1) (hv : v.1 = 1)
    (hsize : ∀ q, |second f q v v| ≤ 2 * size f q)
    (hm : Measurable (size f)) :
    ENNReal.ofReal (|(f p - p.1 * fderiv ℝ f p v) / p.1 ^ 2|) ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t * (2 * size f (ray p v t))) := by
  let w : Plane := p.1 • v
  let g := fun t => f (ray p v t)
  let g' := fun t => fderiv ℝ f (ray p v t) w
  -- Differentiating this remainder cancels the first derivative.
  let r := fun t => (g t - t * g' t) / p.1 ^ 2
  have hg (t : ℝ) : HasDerivAt g (g' t) t :=
    (hf _).hasFDerivAt.comp_hasDerivAt t (ray_deriv p v t)
  have hg' (t : ℝ) : HasDerivAt g' (second f (ray p v t) w w) t := by
    exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t
      ((hf' _).hasFDerivAt.comp_hasDerivAt t (ray_deriv p v t))
  have hr (t : ℝ) : HasDerivAt r (-t * second f (ray p v t) v v) t := by
    have h := ((hg t).sub ((hasDerivAt_id t).mul (hg' t))).div_const (p.1 ^ 2)
    change HasDerivAt r ((g' t - (1 * g' t + t * second f (ray p v t) w w)) / p.1 ^ 2) t at h
    convert h using 1
    simp only [one_mul, second, w, map_smul, smul_apply, smul_eq_mul]
    field_simp [hp.ne']
    ring
  have hB : Measurable (fun t : ℝ => t * (2 * size f (ray p v t))) := by
    have hray : Continuous (ray p v) := by unfold ray; fun_prop
    exact measurable_id.mul (measurable_const.mul (hm.comp hray.measurable))
  have hb := abs_sub_le_lintegral hr hB (fun t ht => by
    rw [abs_mul, abs_neg, abs_of_pos ht.1]
    exact mul_le_mul_of_nonneg_left (hsize _) ht.1.le)
  have h0 : f (ray p v 0) = 0 := by
    apply hzero
    simp [ray, hv]
  have h1 : ray p v 1 = p := by simp [ray]
  simpa [r, g, g', w, h0, h1, map_smul, smul_eq_mul] using hb

private theorem diag_bound {f : Plane → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (fderiv ℝ f)) (p : Plane) :
    |second f p (ex + ey) (ex + ey)| ≤ 2 * size f p := by
  have hs : second f p ey ex = second f p ex ey :=
    second_derivative_symmetric (fun q => (hf q).hasFDerivAt) (hf' p).hasFDerivAt ey ex
  have he : second f p (ex + ey) (ex + ey) =
      (second f p ex ex + second f p ex ey) + (second f p ex ey + second f p ey ey) := by
    simp only [second, map_add, add_apply] at hs ⊢
    rw [hs]
  rw [he]
  calc
    _ ≤ |second f p ex ex + second f p ex ey| + |second f p ex ey + second f p ey ey| :=
      abs_add_le ..
    _ ≤ _ := by
      have h₁ := abs_add_le (second f p ex ex) (second f p ex ey)
      have h₂ := abs_add_le (second f p ex ey) (second f p ey ey)
      unfold size
      linarith [abs_nonneg (second f p ex ex), abs_nonneg (second f p ey ey)]

private theorem size_measurable (f : Plane → ℝ) : Measurable (size f) := by
  have h (v w : Plane) : Measurable (fun p => second f p v w) :=
    (ContinuousLinearMap.measurable_apply w).comp
      (measurable_fderiv_apply_const ℝ (fderiv ℝ f) v)
  exact ((h ex ex).abs.add (h ex ey).abs).add (h ey ey).abs

-- At fixed t, the ray map translates y and scales x by t.
private theorem ray_comp_lintegral {W : Plane → ℝ≥0∞} (hW : Measurable W)
    (v : Plane) (hv : v.1 = 1) {t : ℝ} (ht : 0 < t) :
    (∫⁻ p, ENNReal.ofReal t * W (ray p v t)) = ∫⁻ p, W p := by
  have hcoord (p : Plane) :
      ray p v t = (p.1 * t, p.2 + (t - 1) * p.1 * v.2) := by
    ext <;> simp [ray, hv] <;> ring
  have hray : Continuous (fun p => ray p v t) := by unfold ray; fun_prop
  have hWray : Measurable (fun p => W (ray p v t)) := hW.comp hray.measurable
  let V : ℝ → ℝ≥0∞ := fun x => ∫⁻ y : ℝ, W (x, y)
  have hV : Measurable V := hW.lintegral_prod_right'
  have htmeas : Measurable (fun x : ℝ => x * t) := measurable_id.mul_const t
  have hsc : (∫⁻ x : ℝ, V (x * t)) = (ENNReal.ofReal t)⁻¹ * ∫⁻ x : ℝ, V x := by
    rw [← lintegral_map hV htmeas, Real.map_volume_mul_right ht.ne',
      lintegral_smul_measure, abs_of_pos (inv_pos.mpr ht), ENNReal.ofReal_inv_of_pos ht]
    rfl
  rw [lintegral_const_mul _ hWray]
  have houter : (∫⁻ p, W (ray p v t)) = ∫⁻ x : ℝ, V (x * t) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hWray.aemeasurable]
    apply lintegral_congr
    intro x
    simp only [hcoord]
    exact lintegral_add_right_eq_self (fun y : ℝ => W (x * t, y)) ((t - 1) * x * v.2)
  rw [houter, hsc, ← mul_assoc, ENNReal.mul_inv_cancel (by simp [ht]) ENNReal.ofReal_ne_top,
    one_mul, Measure.volume_eq_prod, lintegral_prod _ hW.aemeasurable]

private theorem integrated_ray_bound {W : Plane → ℝ≥0∞} (hW : Measurable W)
    (v : Plane) (hv : v.1 = 1) (s : Set Plane) :
    (∫⁻ p in s, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal t * W (ray p v t)) ≤
      ∫⁻ p, W p := by
  have hray : Continuous (fun z : Plane × ℝ => ray z.1 v z.2) := by unfold ray; fun_prop
  have hkernel : Measurable (fun z : Plane × ℝ =>
      ENNReal.ofReal z.2 * W (ray z.1 v z.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).mul (hW.comp hray.measurable)
  rw [lintegral_lintegral_swap hkernel.aemeasurable]
  calc
    _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ∫⁻ p, W p := by
      apply lintegral_mono_ae
      apply (ae_restrict_iff' measurableSet_Ioc).2
      exact Filter.Eventually.of_forall fun t ht =>
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq (ray_comp_lintegral hW v hv ht.1)
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc]; simp

private theorem pointwise_bound {f : Plane → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (fderiv ℝ f))
    (hzero : ∀ p : Plane, p.1 ≤ 0 → f p = 0)
    (p : Plane) (hp : 0 < p.1) :
    ENNReal.ofReal (|fderiv ℝ f p ey| / p.1) ≤
      (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t * (2 * size f (ray p ex t)))) +
      (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t * (2 * size f (ray p (ex + ey) t)))) := by
  have hex (q : Plane) : |second f q ex ex| ≤ 2 * size f q := by
    unfold size
    linarith [abs_nonneg (second f q ex ex), abs_nonneg (second f q ex ey),
      abs_nonneg (second f q ey ey)]
  have h₀ := line_bound hf hf' hzero p ex hp rfl hex (size_measurable f)
  have h₁ := line_bound hf hf' hzero p (ex + ey) hp (by norm_num [ex, ey])
    (diag_bound hf hf') (size_measurable f)
  let a : ℝ := (f p - p.1 * fderiv ℝ f p ex) / p.1 ^ 2
  let b : ℝ := (f p - p.1 * fderiv ℝ f p (ex + ey)) / p.1 ^ 2
  have hab : a - b = fderiv ℝ f p ey / p.1 := by
    dsimp only [a, b]
    rw [map_add]
    field_simp [hp.ne']
    ring
  calc
    ENNReal.ofReal (|fderiv ℝ f p ey| / p.1) = ENNReal.ofReal |a - b| := by
      rw [hab, abs_div, abs_of_pos hp]
    _ ≤ ENNReal.ofReal (|a| + |b|) :=
      ENNReal.ofReal_le_ofReal (by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b))
    _ = ENNReal.ofReal |a| + ENNReal.ofReal |b| :=
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add h₀ h₁

private theorem plane_bound {f : Plane → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (fderiv ℝ f))
    (hzero : ∀ p : Plane, p.1 ≤ 0 → f p = 0) :
    (∫⁻ p in {q : Plane | 0 < q.1}, ENNReal.ofReal (|fderiv ℝ f p ey| / p.1)) ≤
      (4 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (size f p) := by
  let s : Set Plane := {q : Plane | 0 < q.1}
  let W : Plane → ℝ≥0∞ := fun p => ENNReal.ofReal (2 * size f p)
  let A : Plane → Plane → ℝ≥0∞ := fun v p =>
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal t * W (ray p v t)
  have hW : Measurable W :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (size_measurable f))
  have hA (v : Plane) : Measurable (A v) := by
    have hray : Continuous (fun z : Plane × ℝ => ray z.1 v z.2) := by unfold ray; fun_prop
    exact ((ENNReal.measurable_ofReal.comp measurable_snd).mul
      (hW.comp hray.measurable)).lintegral_prod_right'
  have hconvert (v p : Plane) :
      (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t * (2 * size f (ray p v t)))) = A v p := by
    apply lintegral_congr_ae
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact Filter.Eventually.of_forall fun t ht => ENNReal.ofReal_mul ht.1.le
  change (∫⁻ p in s, ENNReal.ofReal (|fderiv ℝ f p ey| / p.1)) ≤ _
  calc
    _ ≤ ∫⁻ p in s, (A ex p + A (ex + ey) p) := by
      apply lintegral_mono_ae
      apply (ae_restrict_iff' (measurableSet_lt measurable_const measurable_fst)).2
      exact Filter.Eventually.of_forall fun p hp => by
        simpa only [hconvert] using pointwise_bound hf hf' hzero p hp
    _ = (∫⁻ p in s, A ex p) + ∫⁻ p in s, A (ex + ey) p := lintegral_add_left (hA ex) _
    _ ≤ (∫⁻ p, W p) + ∫⁻ p, W p :=
      add_le_add (integrated_ray_bound hW ex rfl s)
        (integrated_ray_bound hW (ex + ey) (by norm_num [ex, ey]) s)
    _ = _ := by
      have hW' : (∫⁻ p, W p) = (2 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (size f p) := by
        simp only [W, ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num), ENNReal.ofReal_ofNat]
        exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (size_measurable f))
      rw [hW', ← add_mul]
      norm_num

end OMA.S_mo_483826

theorem OMA.solution : type_of% @OMA.S_mo_483826.main := by
  refine ⟨4, by norm_num, ?_⟩
  exact fun _ hf hf' hzero => by
    simpa only [ENNReal.coe_ofNat] using OMA.S_mo_483826.plane_bound hf hf' hzero
