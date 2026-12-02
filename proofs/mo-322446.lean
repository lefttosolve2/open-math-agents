import OMAStatements.S_mo_322446
import Mathlib

namespace W230

open MeasureTheory Filter Topology

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] (Φ : Flow ℝ M)

noncomputable def Cop (t : ℝ) : C(M, ℂ) →L[ℂ] C(M, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g => g.comp ⟨Φ t, Φ.continuous_toFun t⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun g => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => g.norm_coe_le_norm _)

lemma Cop_apply (t : ℝ) (g : C(M, ℂ)) (x : M) : Cop Φ t g x = g (Φ t x) := rfl

lemma Cop_norm (t : ℝ) (g : C(M, ℂ)) : ‖Cop Φ t g‖ ≤ ‖g‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => g.norm_coe_le_norm _

lemma Cop_comp (s t : ℝ) (g : C(M, ℂ)) : Cop Φ t (Cop Φ s g) = Cop Φ (s + t) g := by
  ext x; simp only [Cop_apply]; rw [Φ.map_add]

lemma Cop_zero (g : C(M, ℂ)) : Cop Φ 0 g = g := by
  ext x; simp only [Cop_apply]; rw [Φ.map_zero_apply]

lemma Cop_cont (g : C(M, ℂ)) : Continuous fun t : ℝ => Cop Φ t g := by
  let h : C(ℝ × M, ℂ) := ⟨fun p => g (Φ p.1 p.2), g.continuous.comp Φ.cont'⟩
  have : (fun t : ℝ => Cop Φ t g) = fun t => h.curry t := by
    funext t; ext x; rfl
  rw [this]; exact h.curry.continuous

lemma uniq {G H : ℂ → C(M, ℂ)} (hG : Differentiable ℂ G) (hH : Differentiable ℂ H)
    (h : ∀ t : ℝ, G t = H t) : G = H := by
  funext z
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht => by simpa using ht⟩
  have hfr : ∃ᶠ w in 𝓝[≠] (0 : ℂ), G w = H w :=
    ht.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall fun t => h t))
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (fun w _ => hG.analyticAt w)
    (fun w _ => hH.analyticAt w) isPreconnected_univ (Set.mem_univ 0) hfr (Set.mem_univ z)

def Dsub : Submodule ℂ C(M, ℂ) where
  carrier := {f | ∃ G : ℂ → C(M, ℂ), Differentiable ℂ G ∧ ∀ t : ℝ, G t = Cop Φ t f}
  add_mem' := by
    rintro f g ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F + G, hF.add hG, fun t => by simp [hF', hG']⟩
  zero_mem' := ⟨0, differentiable_const _, fun t => by simp⟩
  smul_mem' := by
    rintro c f ⟨F, hF, hF'⟩
    exact ⟨c • F, hF.const_smul c, fun t => by simp [hF']⟩

noncomputable def ext' (f : Dsub Φ) : ℂ → C(M, ℂ) := Classical.choose f.2

lemma ext'_diff (f : Dsub Φ) : Differentiable ℂ (ext' Φ f) := (Classical.choose_spec f.2).1

lemma ext'_real (f : Dsub Φ) (t : ℝ) : ext' Φ f t = Cop Φ t f := (Classical.choose_spec f.2).2 t

lemma ext'_eq (f : Dsub Φ) {G : ℂ → C(M, ℂ)} (hG : Differentiable ℂ G)
    (h : ∀ t : ℝ, G t = Cop Φ t f) : ext' Φ f = G :=
  uniq (ext'_diff Φ f) hG (fun t => by rw [ext'_real, h])

lemma ext'_shift (f : Dsub Φ) (t : ℝ) (z : ℂ) : ext' Φ f (z + t) = Cop Φ t (ext' Φ f z) := by
  have := uniq (G := fun z => ext' Φ f (z + t)) (H := fun z => Cop Φ t (ext' Φ f z))
    ((ext'_diff Φ f).comp (differentiable_id.add_const _))
    ((Cop Φ t).differentiable.comp (ext'_diff Φ f)) (fun s => by
      show ext' Φ f ((s : ℂ) + (t : ℂ)) = Cop Φ t (ext' Φ f s)
      rw [← Complex.ofReal_add, ext'_real, ext'_real, Cop_comp])
  exact congrFun this z

lemma ext'_mem (f : Dsub Φ) (z : ℂ) : ext' Φ f z ∈ Dsub Φ :=
  ⟨fun w => ext' Φ f (z + w), (ext'_diff Φ f).comp (differentiable_id.const_add _),
    fun t => ext'_shift Φ f t z⟩

noncomputable def Uop (z : ℂ) : Dsub Φ →ₗ[ℂ] Dsub Φ where
  toFun f := ⟨ext' Φ f z, ext'_mem Φ f z⟩
  map_add' f g := by
    apply Subtype.ext
    simp only [Submodule.coe_add]
    rw [ext'_eq Φ (f + g) ((ext'_diff Φ f).add (ext'_diff Φ g))
      (fun t => by simp [ext'_real])]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, RingHom.id_apply]
    rw [ext'_eq Φ (c • f) ((ext'_diff Φ f).const_smul c)
      (fun t => by simp [ext'_real])]
    rfl


noncomputable def Gb (b : ℝ) (f : C(M, ℂ)) (z : ℂ) : C(M, ℂ) :=
  ∫ s : ℝ, Complex.exp (-(b : ℂ) * ((s : ℂ) - z) ^ 2) • Cop Φ s f

lemma kernel_norm (b s : ℝ) (z : ℂ) :
    ‖Complex.exp (-(b : ℂ) * ((s : ℂ) - z) ^ 2)‖ = Real.exp (-b * ((s - z.re) ^ 2 - z.im ^ 2)) := by
  rw [Complex.norm_exp]; congr 1; simp [sq, Complex.mul_re]

lemma kernel_bound (b : ℝ) (hb : 0 < b) (z0 z : ℂ) (hz : z ∈ Metric.ball z0 1) (s : ℝ) :
    Real.exp (-b * ((s - z.re) ^ 2 - z.im ^ 2)) ≤
      Real.exp (b * (1 + (|z0.im| + 1) ^ 2)) * Real.exp (-(b / 2) * (s - z0.re) ^ 2) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.2
  have hd : ‖z - z0‖ < 1 := by simpa [dist_eq_norm] using hz
  have h1 : |z.re - z0.re| ≤ 1 := by
    have := Complex.abs_re_le_norm (z - z0); simp at this; linarith
  have h2 : |z.im - z0.im| ≤ 1 := by
    have := Complex.abs_im_le_norm (z - z0); simp at this; linarith
  have hy : z.im ^ 2 ≤ (|z0.im| + 1) ^ 2 := by
    apply sq_le_sq'
    · have := abs_le.1 h2; have := neg_abs_le z0.im; linarith
    · have := abs_le.1 h2; have := le_abs_self z0.im; linarith
  have hx : (z.re - z0.re) ^ 2 ≤ 1 := by
    have : (z.re - z0.re) ^ 2 = |z.re - z0.re| ^ 2 := (sq_abs _).symm
    rw [this]; nlinarith [abs_nonneg (z.re - z0.re)]
  have hB : (s - z0.re) ^ 2 ≤ 2 * (s - z.re) ^ 2 + 2 := by
    nlinarith [sq_nonneg (s - z.re - (z.re - z0.re))]
  nlinarith [mul_le_mul_of_nonneg_left hB hb.le, mul_le_mul_of_nonneg_left hy hb.le]

lemma dist_bound (z0 z : ℂ) (hz : z ∈ Metric.ball z0 1) (s : ℝ) :
    ‖(s : ℂ) - z‖ ≤ |s - z0.re| + (|z0.im| + 1) := by
  have hd : ‖z - z0‖ < 1 := by simpa [dist_eq_norm] using hz
  have h1 := Complex.norm_le_abs_re_add_abs_im ((s : ℂ) - z0)
  simp at h1
  calc ‖(s : ℂ) - z‖ = ‖((s : ℂ) - z0) - (z - z0)‖ := by ring_nf
    _ ≤ ‖(s : ℂ) - z0‖ + ‖z - z0‖ := norm_sub_le _ _
    _ ≤ |s - z0.re| + (|z0.im| + 1) := by linarith

lemma Gb_cont (b : ℝ) (f : C(M, ℂ)) (z : ℂ) :
    Continuous fun s : ℝ => Complex.exp (-(b : ℂ) * ((s : ℂ) - z) ^ 2) • Cop Φ s f :=
  (by fun_prop : Continuous fun s : ℝ => Complex.exp (-(b : ℂ) * ((s : ℂ) - z) ^ 2)).smul
    (Cop_cont Φ f)

lemma Gb_int (b : ℝ) (hb : 0 < b) (f : C(M, ℂ)) (z0 : ℂ) :
    Integrable fun s : ℝ => Complex.exp (-(b : ℂ) * ((s : ℂ) - z0) ^ 2) • Cop Φ s f := by
  refine Integrable.mono' (g := fun s => ‖f‖ * Real.exp (b * (1 + (|z0.im| + 1) ^ 2)) *
    Real.exp (-(b / 2) * (s - z0.re) ^ 2))
    (((integrable_exp_neg_mul_sq (b := b / 2) (by positivity)).comp_sub_right z0.re).const_mul _)
    (Gb_cont Φ b f z0).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [norm_smul, kernel_norm]
  have e1 := kernel_bound b hb z0 z0 (Metric.mem_ball_self one_pos) s
  have e3 := Cop_norm Φ s f
  calc Real.exp (-b * ((s - z0.re) ^ 2 - z0.im ^ 2)) * ‖Cop Φ s f‖
      ≤ (Real.exp (b * (1 + (|z0.im| + 1) ^ 2)) * Real.exp (-(b / 2) * (s - z0.re) ^ 2)) * ‖f‖ := by
        gcongr
    _ = _ := by ring

lemma Gb_diff (b : ℝ) (hb : 0 < b) (f : C(M, ℂ)) : Differentiable ℂ (Gb Φ b f) := by
  intro z0
  set Y := |z0.im| + 1
  set K := Real.exp (b * (1 + Y ^ 2))
  have hint : Integrable (fun u : ℝ => (|u| + Y) * Real.exp (-(b / 2) * u ^ 2)) := by
    have h1 := (integrable_mul_exp_neg_mul_sq (b := b / 2) (by positivity)).norm
    have h2 := (integrable_exp_neg_mul_sq (b := b / 2) (by positivity)).const_mul Y
    refine (h1.add h2).congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z (s : ℝ) => Complex.exp (-(b : ℂ) * ((s : ℂ) - z) ^ 2) • Cop Φ s f)
    (F' := fun z (s : ℝ) =>
      (Complex.exp (-(b : ℂ) * ((s : ℂ) - z) ^ 2) * (2 * b * ((s : ℂ) - z))) • Cop Φ s f)
    (x₀ := z0)
    (bound := fun s => ‖f‖ * (2 * b) * K * ((|s - z0.re| + Y) * Real.exp (-(b / 2) * (s - z0.re) ^ 2)))
    (Metric.ball_mem_nhds z0 one_pos)
    (Eventually.of_forall fun z => (Gb_cont Φ b f z).aestronglyMeasurable)
    (Gb_int Φ b hb f z0)
    ((by fun_prop : Continuous fun s : ℝ =>
      (Complex.exp (-(b : ℂ) * ((s : ℂ) - z0) ^ 2) * (2 * b * ((s : ℂ) - z0)))).smul
        (Cop_cont Φ f)).aestronglyMeasurable
    (Eventually.of_forall fun s z hz => by
      rw [norm_smul, norm_mul, kernel_norm]
      have e1 := kernel_bound b hb z0 z hz s
      have e2 := dist_bound z0 z hz s
      have e3 := Cop_norm Φ s f
      have e4 : ‖(2 : ℂ) * b * ((s : ℂ) - z)‖ = 2 * b * ‖(s : ℂ) - z‖ := by
        rw [norm_mul, norm_mul]; simp [abs_of_pos hb]
      rw [e4]
      calc Real.exp (-b * ((s - z.re) ^ 2 - z.im ^ 2)) * (2 * b * ‖(s : ℂ) - z‖) * ‖Cop Φ s f‖
          ≤ (K * Real.exp (-(b / 2) * (s - z0.re) ^ 2)) * (2 * b * (|s - z0.re| + Y)) * ‖f‖ := by
            gcongr
        _ = _ := by ring)
    ((hint.comp_sub_right z0.re).const_mul (‖f‖ * (2 * b) * K))
    (Eventually.of_forall fun s z _ => by
      have h : HasDerivAt (fun z : ℂ => -(b : ℂ) * ((s : ℂ) - z) ^ 2) (2 * b * ((s : ℂ) - z)) z := by
        have h0 : HasDerivAt (fun z : ℂ => (s : ℂ) - z) (-1) z := by
          simpa using (hasDerivAt_id z).const_sub (s : ℂ)
        exact ((h0.fun_pow 2).const_mul (-(b : ℂ))).congr_deriv (by push_cast; ring)
      exact h.cexp.smul_const (Cop Φ s f))
  exact key.2.differentiableAt

lemma Gb_shift (b : ℝ) (hb : 0 < b) (f : C(M, ℂ)) (t : ℝ) :
    Gb Φ b f t = Cop Φ t (Gb Φ b f 0) := by
  unfold Gb
  rw [← ContinuousLinearMap.integral_comp_comm _ (Gb_int Φ b hb f 0)]
  simp_rw [ContinuousLinearMap.map_smul, Cop_comp]
  rw [← integral_add_right_eq_self
    (fun s : ℝ => Complex.exp (-(b : ℂ) * ((s : ℂ) - t) ^ 2) • Cop Φ s f) t]
  congr 1; funext s; push_cast; ring_nf

lemma Gb_mem (b : ℝ) (hb : 0 < b) (f : C(M, ℂ)) : Gb Φ b f 0 ∈ Dsub Φ :=
  ⟨Gb Φ b f, Gb_diff Φ b hb f, fun t => Gb_shift Φ b hb f t⟩


lemma seq_mem (f : C(M, ℂ)) (n : ℕ) :
    (∫ u : ℝ, Complex.exp (-(u : ℂ) ^ 2) • Cop Φ (((n : ℝ) + 1)⁻¹ * u) f) ∈ Dsub Φ := by
  have hb : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  have := Measure.integral_comp_inv_mul_left
    (fun s : ℝ => Complex.exp (-(((((n : ℝ) + 1) ^ 2 : ℝ)) : ℂ) * ((s : ℂ) - 0) ^ 2) • Cop Φ s f)
    ((n : ℝ) + 1)
  have e : (fun u : ℝ => Complex.exp (-(u : ℂ) ^ 2) • Cop Φ (((n : ℝ) + 1)⁻¹ * u) f) =
      fun x : ℝ => (fun s : ℝ =>
        Complex.exp (-(((((n : ℝ) + 1) ^ 2 : ℝ)) : ℂ) * ((s : ℂ) - 0) ^ 2) • Cop Φ s f)
          (((n : ℝ) + 1)⁻¹ * x) := by
    funext u
    have hn : ((n : ℂ) + 1) ≠ 0 := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_ne_zero]; positivity
    congr 2
    push_cast
    field_simp
    ring
  rw [e, this]
  exact Submodule.smul_of_tower_mem _ _ (Gb_mem Φ _ hb f)

lemma seq_tendsto (f : C(M, ℂ)) :
    Tendsto (fun n : ℕ => ∫ u : ℝ, Complex.exp (-(u : ℂ) ^ 2) • Cop Φ (((n : ℝ) + 1)⁻¹ * u) f)
      atTop (𝓝 (∫ u : ℝ, Complex.exp (-(u : ℂ) ^ 2) • f)) := by
  have hn : ∀ u : ℝ, ‖Complex.exp (-(u : ℂ) ^ 2)‖ = Real.exp (-1 * u ^ 2) := by
    intro u; rw [Complex.norm_exp]; congr 1; simp [sq]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖f‖ * Real.exp (-1 * u ^ 2))
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
    ((integrable_exp_neg_mul_sq one_pos).const_mul _) (Eventually.of_forall fun u => ?_)
  · exact ((by fun_prop : Continuous fun u : ℝ => Complex.exp (-(u : ℂ) ^ 2)).smul
      ((Cop_cont Φ f).comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · refine Eventually.of_forall fun u => ?_
    rw [norm_smul, hn, mul_comm]
    exact mul_le_mul_of_nonneg_right (Cop_norm Φ _ f) (Real.exp_pos _).le
  · have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * u) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat).mul_const u
      simpa [one_div] using this
    have h2 := ((Cop_cont Φ f).tendsto 0).comp h1
    rw [Cop_zero] at h2
    exact tendsto_const_nhds.smul h2

lemma dense_D : Dense (Dsub Φ : Set C(M, ℂ)) := by
  intro f
  set c : ℂ := ∫ u : ℝ, Complex.exp (-(u : ℂ) ^ 2) with hc
  have hc0 : c ≠ 0 := by
    have : c = ((∫ u : ℝ, Real.exp (-1 * u ^ 2) : ℝ) : ℂ) := by
      rw [hc, ← integral_complex_ofReal]; congr 1; funext u; push_cast; ring_nf
    rw [this, integral_gaussian, Complex.ofReal_ne_zero]
    positivity
  have ht := (seq_tendsto Φ f).const_smul c⁻¹
  rw [integral_smul_const, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at ht
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n =>
    Submodule.smul_mem _ _ (seq_mem Φ f n))

end W230

open W230 in
theorem OMA.solution : type_of% @OMA.S_mo_322446.main := by
  intro M _ _ Φ
  refine ⟨W230.Dsub Φ, W230.dense_D Φ, W230.Uop Φ, ?_, ?_, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    show W230.ext' Φ f 0 = f
    have := W230.ext'_real Φ f 0
    rw [Complex.ofReal_zero] at this
    rw [this, W230.Cop_zero]
  · intro z w f
    apply Subtype.ext
    show W230.ext' Φ f (z + w) = W230.ext' Φ ⟨W230.ext' Φ f w, W230.ext'_mem Φ f w⟩ z
    rw [W230.ext'_eq Φ ⟨W230.ext' Φ f w, W230.ext'_mem Φ f w⟩
      (G := fun z => W230.ext' Φ f (w + z))
      ((W230.ext'_diff Φ f).comp (differentiable_id.const_add _))
      (fun t => W230.ext'_shift Φ f t w), add_comm]
  · intro f
    exact W230.ext'_diff Φ f
  · intro t f x
    show W230.ext' Φ f t x = (f : C(M, ℂ)) (Φ t x)
    rw [W230.ext'_real]
    rfl

