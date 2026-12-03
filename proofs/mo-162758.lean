import OMAStatements.S_mo_162758

namespace OMA.X_mo_162758

open MeasureTheory ProbabilityTheory Filter Finset Complex
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace ProbabilityTheory

abbrev I := ℕ × Fin 2
abbrev H : Type := ↥(lp (fun _ : I => ℝ) 2)
abbrev Ω := I → ℝ

noncomputable def a : HilbertBasis I ℝ H := ⟨LinearIsometryEquiv.refl ℝ H⟩

lemma a_def (i : I) : a i = lp.single 2 i 1 := by
  rw [← a.repr_symm_single]
  rfl

instance : TopologicalSpace.SeparableSpace H := by
  have h := (Set.countable_range a).isSeparable.span (R := ℝ)
  have hd : (Submodule.span ℝ (Set.range a)).topologicalClosure = ⊤ := a.dense_span
  have hu : TopologicalSpace.IsSeparable (Set.univ : Set H) := by
    simpa [← Submodule.topologicalClosure_coe, hd] using h.closure
  exact TopologicalSpace.isSeparable_univ_iff.mp hu

noncomputable instance : MeasurableSpace H := borel H
instance : BorelSpace H := ⟨rfl⟩

noncomputable def v (i : I) : ℝ≥0 :=
  (1 / 4 : ℝ≥0) ^ (if i.2 = 0 then 2 * i.1 else 4 * i.1 + 1)

lemma v_pos (i : I) : 0 < v i := by unfold v; positivity

lemma v_le_one (i : I) : v i ≤ 1 :=
  pow_le_one₀ (by positivity) (by exact_mod_cast (show (1 / 4 : ℝ) ≤ 1 by norm_num))

lemma v_summable : Summable (fun i => (v i : ℝ)) := by
  refine (summable_prod_of_nonneg (f := fun i : ℕ × Fin 2 => (v i : ℝ))
    (fun i => (v i).2)).mpr ⟨fun _ => summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
  simp only [tsum_fintype, Fin.sum_univ_two, v]
  have hg : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have h₀ : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (2 * n)) := by
    apply hg.comp_injective
    intro m n h
    change 2 * m = 2 * n at h
    omega
  have h₁ : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (4 * n + 1)) := by
    apply hg.comp_injective
    intro m n h
    change 4 * m + 1 = 4 * n + 1 at h
    omega
  simpa using h₀.add h₁

/-- Independent Gaussian coordinates with summable variances. -/
noncomputable def P : Measure Ω := Measure.infinitePi (fun i => gaussianReal 0 (v i))
instance : IsProbabilityMeasure P := by unfold P; infer_instance

lemma eval_law (i : I) : P.map (fun x => x i) = gaussianReal 0 (v i) :=
  Measure.infinitePi_map_eval _ i

lemma gaussian_square (w : ℝ≥0) : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 w = w := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := w)
  rw [variance_eq_integral (show AEMeasurable (fun x : ℝ => x) _ from measurable_id.aemeasurable),
    integral_id_gaussianReal] at h
  simp only [sub_zero] at h
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 w) :=
    (memLp_id_gaussianReal (μ := 0) (v := w) 2).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => sq_nonneg x), h]
  exact ENNReal.ofReal_coe_nnreal

lemma coord_square (i : I) : ∫⁻ x, ENNReal.ofReal (x i ^ 2) ∂P = v i := by
  rw [← lintegral_map (f := fun t : ℝ => ENNReal.ofReal (t ^ 2)) (by fun_prop)
    (measurable_pi_apply i), eval_law]
  exact gaussian_square _

lemma ae_summable_of_moments {α J : Type} [MeasurableSpace α] [Countable J]
    {p : Measure α} (f : J → α → ℝ) (hf : ∀ j, Measurable (f j))
    (hpos : ∀ j x, 0 ≤ f j x) (w : J → ℝ≥0)
    (hw : Summable (fun j => (w j : ℝ)))
    (hval : ∀ j, ∫⁻ x, ENNReal.ofReal (f j x) ∂p = w j) :
    ∀ᵐ x ∂p, Summable (fun j => f j x) := by
  have hm : ∀ j, AEMeasurable (fun x => ENNReal.ofReal (f j x)) p :=
    fun j => by fun_prop
  have hfin : ∫⁻ x, (∑' j, ENNReal.ofReal (f j x)) ∂p ≠ ⊤ := by
    rw [lintegral_tsum hm]
    simp_rw [hval]
    have hw' : Summable w := NNReal.summable_coe.mp hw
    rw [← ENNReal.coe_tsum hw']
    exact ENNReal.coe_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin] with x hx
  simpa only [ENNReal.toReal_ofReal (hpos _ x)] using
    ENNReal.summable_toReal hx.ne

lemma ae_mem (x : Ω) : Memℓp x 2 ↔ Summable (fun i => x i ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs, sq_abs]

lemma ae_mem_lp : ∀ᵐ x ∂P, Memℓp x 2 := by
  filter_upwards [ae_summable_of_moments (fun i (x : Ω) => x i ^ 2)
    (fun _ => by fun_prop) (fun _ _ => sq_nonneg _) v v_summable coord_square] with x hx
  exact (ae_mem x).mpr hx

noncomputable def sample (x : Ω) : H := ∑' i : I, lp.single 2 i (x i)

lemma single_measurable (i : I) : Measurable (fun x : Ω => (lp.single 2 i (x i) : H)) :=
  (lp.singleContinuousLinearMap ℝ (fun _ : I => ℝ) 2 i).continuous.measurable.comp
    (measurable_pi_apply i)

lemma sample_measurable : Measurable sample :=
  Measurable.tsum single_measurable

lemma hasSum_sample {x : Ω} (hx : Memℓp x 2) :
    HasSum (fun i : I => lp.single 2 i (x i)) (sample x) :=
  (lp.hasSum_single (by norm_num) (⟨x, hx⟩ : H)).summable.hasSum

lemma sample_eq {x : Ω} (hx : Memℓp x 2) (i : I) : sample x i = x i := by
  have h := (lp.hasSum_single (by norm_num) (⟨x, hx⟩ : H)).tsum_eq
  exact congrArg (fun y : H => y i) h

noncomputable def μ : Measure H := P.map sample
instance : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map sample_measurable.aemeasurable

lemma μ_coord (i : I) : μ.map (fun x : H => x i) = gaussianReal 0 (v i) := by
  have he : Measurable (fun x : H => x i) :=
    (lp.evalCLM ℝ (fun _ : I => ℝ) 2 i).continuous.measurable
  rw [μ, Measure.map_map he sample_measurable]
  rw [Measure.map_congr (f := (fun x : H => x i) ∘ sample) (g := fun x : Ω => x i) ?_, eval_law]
  filter_upwards [ae_mem_lp] with x hx
  exact sample_eq hx i

noncomputable def diag (r : I → ℝ) (hr : ∀ i, ‖r i‖ ≤ 1) : H →L[ℝ] H := by
  let A : H → H := fun x =>
    ⟨fun i => r i * x i, (lp.memℓp x).mono' (fun i => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hr i))⟩
  let f : H →ₗ[ℝ] H :=
    { toFun := A
      map_add' := fun x y => by ext i; change r i * (x i + y i) = r i * x i + r i * y i; ring
      map_smul' := fun c x => by ext i; change r i * (c * x i) = c * (r i * x i); ring }
  exact f.mkContinuous 1 fun x => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) fun i => by
      change ‖r i * x i‖ ≤ ‖x i‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hr i)

@[simp] lemma diag_apply (r : I → ℝ) (hr : ∀ i, ‖r i‖ ≤ 1) (x : H) (i : I) :
    diag r hr x i = r i * x i := rfl

lemma diag_symm (r : I → ℝ) (hr : ∀ i, ‖r i‖ ≤ 1) (x y : H) :
    ⟪diag r hr x, y⟫ = ⟪x, diag r hr y⟫ := by
  simp only [lp.inner_eq_tsum, Real.inner_apply, diag_apply]
  congr 1
  ext i
  ring

lemma diag_inner (r : I → ℝ) (hr : ∀ i, ‖r i‖ ≤ 1) (x : H) :
    HasSum (fun i => r i * x i ^ 2) ⟪diag r hr x, x⟫ := by
  have hf : (fun i : I => r i * x i ^ 2) = fun i => inner ℝ (diag r hr x i) (x i) := by
    funext i
    rw [Real.inner_apply, diag_apply]
    ring
  rw [hf]
  exact lp.hasSum_inner (𝕜 := ℝ) (diag r hr x) x

lemma diag_nonneg (r : I → ℝ) (hr : ∀ i, ‖r i‖ ≤ 1) (hn : ∀ i, 0 ≤ r i) (x : H) :
    0 ≤ ⟪diag r hr x, x⟫ := by
  rw [← (diag_inner r hr x).tsum_eq]
  exact tsum_nonneg fun i => mul_nonneg (hn i) (sq_nonneg _)

lemma v_norm (i : I) : ‖(v i : ℝ)‖ ≤ 1 := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg (v i))] using
    (NNReal.coe_le_one.mpr (v_le_one i))

noncomputable def D : H →L[ℝ] H := diag (fun i => (v i : ℝ)) v_norm

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (-(x : ℂ) / 2)

lemma phase_continuous : Continuous phase := by unfold phase; fun_prop

noncomputable def integrand (y x : H) : ℂ := Complex.exp ((⟪x, y⟫ : ℂ) * Complex.I)

lemma integrand_continuous (y : H) : Continuous (integrand y) := by
  unfold integrand
  fun_prop

lemma integrand_norm (x y : H) : ‖integrand y x‖ = 1 := by
  simp [integrand, Complex.norm_exp, Complex.mul_re]

lemma finite_measurable (s : Finset I) :
    Measurable (fun x : Ω => ∑ i ∈ s, (lp.single 2 i (x i) : H)) :=
  Finset.measurable_sum _ (fun i _ => single_measurable i)

lemma char_single (i : I) (y : H) :
    charFun (P.map (fun x : Ω => (lp.single 2 i (x i) : H))) y =
      charFun (gaussianReal 0 (v i)) (y i) := by
  change (∫ x, integrand y x ∂P.map (fun x : Ω => lp.single 2 i (x i))) = _
  rw [integral_map (single_measurable i).aemeasurable
    (integrand_continuous y).measurable.aestronglyMeasurable, charFun_apply_real, ← eval_law i,
    integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
  simp only [integrand, lp.inner_single_left, Real.inner_apply, Complex.ofReal_mul]
  exact integral_congr_ae (.of_forall fun x => by
    change Complex.exp ((↑(x i) : ℂ) * ↑(y i) * Complex.I) =
      Complex.exp ((↑(y i) : ℂ) * ↑(x i) * Complex.I)
    rw [mul_comm (↑(x i) : ℂ)])

lemma char_finite (s : Finset I) (y : H) :
    charFun (P.map (fun x : Ω => ∑ i ∈ s, (lp.single 2 i (x i) : H))) y =
      phase (∑ i ∈ s, (v i : ℝ) * y i ^ 2) := by
  have hi : iIndepFun (fun i (x : Ω) => (lp.single 2 i (x i) : H)) P :=
    iIndepFun_infinitePi (X := fun i (x : ℝ) => (lp.single 2 i x : H))
      (fun i => (lp.singleContinuousLinearMap ℝ (fun _ : I => ℝ) 2 i).continuous.measurable)
  have h := hi.restrict s |>.charFun_map_fun_finsetSum_eq_prod
    (fun i _ => (single_measurable i).aemeasurable)
  rw [congrFun h y, Finset.prod_apply]
  simp_rw [char_single, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum, phase]
  congr 1
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]

/-- Finite independent sums converge almost surely in the Hilbert space. -/
lemma char_μ (y : H) : charFun μ y = phase ⟪D y, y⟫ := by
  have hlim : Tendsto (fun s : Finset I =>
      ∫ x, integrand y (∑ i ∈ s, lp.single 2 i (x i)) ∂P) atTop
      (𝓝 (∫ x, integrand y (sample x) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact .of_forall fun s => ((integrand_continuous y).measurable.comp
        (finite_measurable s)).aestronglyMeasurable
    · exact .of_forall fun s => .of_forall fun x => (integrand_norm _ _).le
    · exact integrable_const _
    · filter_upwards [ae_mem_lp] with x hx
      exact ((integrand_continuous y).tendsto _).comp (hasSum_sample hx)
  have hlim' : Tendsto (fun s : Finset I =>
      phase (∑ i ∈ s, (v i : ℝ) * y i ^ 2)) atTop (𝓝 (charFun μ y)) := by
    convert hlim using 1
    · ext s
      rw [← char_finite]
      change (∫ x, integrand y x ∂P.map (fun x : Ω => ∑ i ∈ s, lp.single 2 i (x i))) = _
      rw [integral_map (finite_measurable s).aemeasurable
        (integrand_continuous y).measurable.aestronglyMeasurable]
    · congr 1
      change (∫ x, integrand y x ∂μ) = _
      rw [μ, integral_map sample_measurable.aemeasurable
        (integrand_continuous y).measurable.aestronglyMeasurable]
  exact tendsto_nhds_unique hlim' ((phase_continuous.tendsto _).comp (diag_inner _ _ y))

noncomputable def B : H →L[ℝ] H →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp D (ContinuousLinearMap.id ℝ H)

lemma B_apply (x y : H) : B x y = ⟪D x, y⟫ := rfl

lemma B_pos : B.toBilinForm.IsPosSemidef :=
  ⟨⟨fun x y => by
      change ⟪D x, y⟫ = ⟪D y, x⟫
      exact (diag_symm _ _ x y).trans (real_inner_comm _ _)⟩,
    ⟨fun x => diag_nonneg _ _ (fun i => (v i).2) x⟩⟩

lemma gaussian_format (y : H) :
    charFun μ y = Complex.exp ((⟪y, (0 : H)⟫ : ℂ) * Complex.I - (B y y : ℂ) / 2) := by
  rw [char_μ, phase, B_apply]
  simp [neg_div]

instance μ_gaussian : IsGaussian μ :=
  isGaussian_iff_gaussian_charFun.mpr ⟨0, B, B_pos, gaussian_format⟩

lemma μ_mean : (∫ x, x ∂μ) = 0 :=
  (gaussian_charFun_congr 0 B B_pos gaussian_format).1.symm

lemma μ_cov : covarianceOperator μ = D := by
  ext1 x
  apply ext_inner_right ℝ
  intro y
  rw [covarianceOperator_inner IsGaussian.memLp_two_id]
  have h := congrArg (fun C : H →L[ℝ] H →L[ℝ] ℝ => C x y)
    (gaussian_charFun_congr 0 B B_pos gaussian_format).2
  rw [B_apply] at h
  rw [h, covarianceBilin_apply IsGaussian.memLp_two_id]
  simp only [id_eq, μ_mean, sub_zero]


noncomputable def rootV (i : I) : ℝ := Real.sqrt (v i : ℝ)

lemma rootV_pos (i : I) : 0 < rootV i :=
  Real.sqrt_pos.2 (NNReal.coe_pos.2 (v_pos i))

lemma rootV_sq (i : I) : rootV i ^ 2 = (v i : ℝ) :=
  Real.sq_sqrt (NNReal.coe_nonneg _)

lemma rootV_norm (i : I) : ‖rootV i‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (rootV_pos i), rootV, Real.sqrt_le_left (by norm_num)]
  simpa using NNReal.coe_le_one.mpr (v_le_one i)

noncomputable def Q : H →L[ℝ] H := diag rootV rootV_norm

lemma Q_pos : Q.IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff _).2
  exact ⟨diag_symm _ _, diag_nonneg _ _ (fun i => (rootV_pos i).le)⟩

lemma Q_sq : Q.comp Q = covarianceOperator μ := by
  rw [μ_cov]
  ext x i
  simp only [ContinuousLinearMap.comp_apply, Q, D, diag_apply, ← mul_assoc, ← pow_two, rootV_sq]

lemma D_injective : Function.Injective D := by
  intro x y h
  ext i
  have hi := congrArg (fun z : H => z i) h
  simp only [D, diag_apply] at hi
  exact mul_left_cancel₀ (by exact_mod_cast (v_pos i).ne') hi

lemma diag_a (r : I → ℝ) (hr : ∀ i, ‖r i‖ ≤ 1) (i : I) :
    diag r hr (a i) = r i • a i := by
  rw [a_def]
  ext j
  simp only [diag_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst j
    rfl
  · simp only [lp.single_apply_ne _ _ _ h, mul_zero]

lemma a_range_Q (i : I) : a i ∈ Set.range Q := by
  refine ⟨(rootV i)⁻¹ • a i, ?_⟩
  rw [map_smul, Q, diag_a, smul_smul, inv_mul_cancel₀ (rootV_pos i).ne', one_smul]

noncomputable def u : ℝ := Real.sqrt (1 / 2 : ℝ)

lemma u_sq : u ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

/-- The rotated basis uses the sum and difference directions of each coordinate pair. -/
noncomputable def rot (i : I) : H :=
  u • (a (i.1, 0) + if i.2 = 0 then a (i.1, 1) else -a (i.1, 1))

lemma rot_zero (n : ℕ) : rot (n, 0) = u • (a (n, 0) + a (n, 1)) := by
  simp [rot]

lemma rot_one (n : ℕ) : rot (n, 1) = u • (a (n, 0) - a (n, 1)) := by
  simp [rot, sub_eq_add_neg]

lemma a_inner (i j : I) : ⟪a i, a j⟫ = if i = j then (1 : ℝ) else 0 :=
  orthonormal_iff_ite.mp a.orthonormal i j

lemma rot_orthonormal : Orthonormal ℝ rot := by
  rw [orthonormal_iff_ite]
  rintro ⟨n, j⟩ ⟨m, k⟩
  have hj : j = 0 ∨ j = 1 := by omega
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp only [rot_zero, rot_one, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, a_inner] <;>
    by_cases h : n = m <;> simp [h] <;> nlinarith [u_sq]

lemma a_rot_zero (n : ℕ) : a (n, 0) = u • (rot (n, 0) + rot (n, 1)) := by
  symm
  calc
    _ = (2 * u ^ 2) • a (n, 0) := by
      rw [rot_zero, rot_one]
      module
    _ = _ := by rw [u_sq]; norm_num

lemma a_rot_one (n : ℕ) : a (n, 1) = u • (rot (n, 0) - rot (n, 1)) := by
  symm
  calc
    _ = (2 * u ^ 2) • a (n, 1) := by
      rw [rot_zero, rot_one]
      module
    _ = _ := by rw [u_sq]; norm_num

lemma rot_dense : ⊤ ≤ (Submodule.span ℝ (Set.range rot)).topologicalClosure := by
  rw [← a.dense_span]
  apply Submodule.topologicalClosure_mono
  rw [Submodule.span_le]
  rintro _ ⟨⟨n, i⟩, rfl⟩
  have h (j : Fin 2) : rot (n, j) ∈ Submodule.span ℝ (Set.range rot) :=
    Submodule.subset_span ⟨(n, j), rfl⟩
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [a_rot_zero]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h 0) (h 1))
  · rw [a_rot_one]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (h 0) (h 1))

noncomputable def b : HilbertBasis I ℝ H := HilbertBasis.mk rot_orthonormal rot_dense

lemma b_def (i : I) : b i = rot i := congrFun (HilbertBasis.coe_mk _ _) i

lemma b_range_Q (i : I) : b i ∈ Set.range Q := by
  let M := LinearMap.range Q.toLinearMap
  change b i ∈ M
  rw [b_def, rot]
  apply M.smul_mem
  apply M.add_mem
  · exact a_range_Q (i.1, 0)
  · split
    · exact a_range_Q (i.1, 1)
    · exact M.neg_mem (a_range_Q (i.1, 1))

noncomputable def U : H ≃ₗᵢ[ℝ] H := b.repr.symm

lemma U_a (i : I) : U (a i) = b i := by
  rw [U, a_def, b.repr_symm_single]

noncomputable def ν : Measure H := μ.map U
instance : IsGaussian ν := isGaussian_map U.toLinearIsometry.toContinuousLinearMap

lemma liniso_inner_left (T : H ≃ₗᵢ[ℝ] H) (x y : H) : ⟪T x, y⟫ = ⟪x, T.symm y⟫ := by
  rw [← T.inner_map_map x (T.symm y), T.apply_symm_apply]

lemma liniso_inner_right (T : H ≃ₗᵢ[ℝ] H) (x y : H) : ⟪x, T y⟫ = ⟪T.symm x, y⟫ := by
  rw [← T.inner_map_map (T.symm x) y, T.apply_symm_apply]

lemma ν_mean : (∫ x, x ∂ν) = 0 := by
  rw [ν, integral_map U.continuous.measurable.aemeasurable (by fun_prop)]
  change (∫ x, U.toLinearIsometry x ∂μ) = 0
  rw [U.toLinearIsometry.integral_comp_comm (fun x => x), μ_mean, map_zero]

lemma ν_cov (x : H) : covarianceOperator ν x = U (D (U.symm x)) := by
  apply ext_inner_right ℝ
  intro y
  rw [liniso_inner_left, ← μ_cov]
  rw [covarianceOperator_inner IsGaussian.memLp_two_id, covarianceOperator_inner IsGaussian.memLp_two_id]
  rw [ν, integral_map U.continuous.measurable.aemeasurable (by fun_prop)]
  simp_rw [liniso_inner_right]

lemma b_eigen (i : I) : covarianceOperator ν (b i) = (v i : ℝ) • b i := by
  rw [ν_cov, ← U_a, U.symm_apply_apply, D, diag_a, map_smul]

lemma a_eigen (i : I) : covarianceOperator μ (a i) = (v i : ℝ) • a i := by
  rw [μ_cov, D, diag_a]

lemma μ_centered : OMA.S_mo_162758.CenteredNondegenerate μ :=
  ⟨μ_gaussian, μ_mean, μ_cov ▸ D_injective⟩

lemma ν_centered : OMA.S_mo_162758.CenteredNondegenerate ν := by
  refine ⟨inferInstance, ν_mean, ?_⟩
  intro x y h
  rw [ν_cov, ν_cov] at h
  exact U.symm.injective (D_injective (U.injective h))


lemma normed_law {α : Type} [MeasurableSpace α] {p : Measure α} {X : α → ℝ}
    (hX : Measurable X) (n : ℕ) (j : Fin 2)
    (h : p.map X = gaussianReal 0 (v (n, j))) :
    p.map (fun x => X x / rootV (n, 0)) =
      gaussianReal 0 (v (n, j) / v (n, 0)) := by
  change p.map ((fun y : ℝ => y / rootV (n, 0)) ∘ X) = _
  rw [← Measure.map_map (by fun_prop) hX, h, gaussianReal_map_div_const, zero_div]
  congr 2
  exact Subtype.ext (rootV_sq (n, 0))

lemma v_ratio (n : ℕ) : v (n, 1) / v (n, 0) = (1 / 4 : ℝ≥0) ^ (2 * n + 1) := by
  have h : 4 * n + 1 = 2 * n + 1 + 2 * n := by omega
  have hv : (1 / 4 : ℝ≥0) ^ (2 * n) ≠ 0 := by positivity
  change (1 / 4 : ℝ≥0) ^ (4 * n + 1) / (1 / 4) ^ (2 * n) = (1 / 4) ^ (2 * n + 1)
  rw [h, pow_add, mul_div_cancel_right₀ _ hv]

lemma coord_measurable (i : I) : Measurable (fun x : H => x i) :=
  (lp.evalCLM ℝ (fun _ : I => ℝ) 2 i).continuous.measurable

noncomputable def good (j : Fin 2) : Set H :=
  {x | Tendsto (fun n : ℕ => (x (n, j) / rootV (n, 0)) ^ 2) atTop (𝓝 0)}

lemma good_measurable (j : Fin 2) : MeasurableSet (good j) :=
  measurableSet_tendsto_fun
    (fun n => ((coord_measurable (n, j)).div_const _).pow_const 2) measurable_const

lemma μ_good_one : ∀ᵐ x ∂μ, x ∈ good 1 := by
  let w : ℕ → ℝ≥0 := fun n => (1 / 4 : ℝ≥0) ^ (2 * n + 1)
  have ws : Summable (fun n => (w n : ℝ)) := by
    have hg : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    have hi : Function.Injective (fun n : ℕ => 2 * n + 1) := by
      intro m n h
      change 2 * m + 1 = 2 * n + 1 at h
      omega
    change Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (2 * n + 1))
    exact hg.comp_injective hi
  have hm (n : ℕ) :
      ∫⁻ x, ENNReal.ofReal ((x (n, 1) / rootV (n, 0)) ^ 2) ∂μ = w n := by
    have hn := normed_law (coord_measurable (n, 1)) n 1 (μ_coord (n, 1))
    rw [← lintegral_map (f := fun t : ℝ => ENNReal.ofReal (t ^ 2)) (by fun_prop)
      ((coord_measurable (n, 1)).div_const _), hn, gaussian_square, v_ratio]
  filter_upwards [ae_summable_of_moments
    (fun n (x : H) => (x (n, 1) / rootV (n, 0)) ^ 2)
    (fun n => ((coord_measurable (n, 1)).div_const _).pow_const 2)
    (fun _ _ => sq_nonneg _) w ws hm] with x hx
  exact hx.tendsto_atTop_zero

noncomputable def events (n : ℕ) : Set Ω := {x | 1 < x (n, 0) / rootV (n, 0)}

lemma events_measurable (n : ℕ) : MeasurableSet (events n) :=
  ((measurable_pi_apply (n, (0 : Fin 2))).div_const _) measurableSet_Ioi

lemma events_law (n : ℕ) : P (events n) = gaussianReal 0 1 (Set.Ioi 1) := by
  have hcoord : Measurable (fun x : Ω => x (n, 0)) := measurable_pi_apply _
  have he := hcoord.div_const (rootV (n, 0))
  have hn := normed_law hcoord n 0 (eval_law (n, 0))
  rw [div_self (v_pos (n, 0)).ne'] at hn
  rw [← hn, Measure.map_apply he measurableSet_Ioi]
  rfl

lemma stdGaussian_tail : gaussianReal 0 1 (Set.Ioi 1) ≠ 0 := by
  intro h
  have h' := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0) h
  rw [Real.volume_Ioi] at h'
  exact ENNReal.top_ne_zero h'

lemma events_indep : iIndepSet events P := by
  have hcoords : iIndepFun (fun i (x : Ω) => x i) P :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have hj : Function.Injective (fun n : ℕ => (n, (0 : Fin 2))) :=
    fun _ _ h => congrArg Prod.fst h
  have h := (hcoords.precomp hj).comp
    (fun n (z : ℝ) => z / rootV (n, 0)) (fun _ => by fun_prop)
  apply (iIndepSet_iff_meas_biInter events_measurable).mpr
  intro s
  exact h.measure_inter_preimage_eq_mul s (sets := fun _ => Set.Ioi 1)
    (fun _ _ => measurableSet_Ioi)

/-- The standardized larger coordinates exceed one infinitely often by Borel–Cantelli. -/
lemma μ_bad_zero : ∀ᵐ x ∂μ, x ∉ good 0 := by
  have hsum : (∑' n, P (events n)) = ⊤ := by
    simp_rw [events_law]
    exact ENNReal.tsum_const_eq_top_of_ne_zero stdGaussian_tail
  have hm := measure_limsup_eq_one events_measurable events_indep hsum
  have hms : MeasurableSet (limsup events atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat']
    exact MeasurableSet.iInter (fun n => MeasurableSet.iUnion fun i => events_measurable (i + n))
  have hae : ∀ᵐ x ∂P, x ∈ limsup events atTop := (mem_ae_iff_prob_eq_one hms).mpr hm
  change ∀ᵐ x ∂P.map sample, x ∈ (good 0)ᶜ
  apply (ae_map_iff sample_measurable.aemeasurable (good_measurable 0).compl).mpr
  filter_upwards [hae, ae_mem_lp] with x hx hs
  intro ht
  change Tendsto (fun n : ℕ => (sample x (n, 0) / rootV (n, 0)) ^ 2) atTop (𝓝 0) at ht
  have ht' : Tendsto (fun n : ℕ => (x (n, 0) / rootV (n, 0)) ^ 2) atTop (𝓝 0) := by
    simpa only [sample_eq hs] using ht
  have hf : ∃ᶠ n in atTop, 1 < x (n, 0) / rootV (n, 0) :=
    mem_limsup_iff_frequently_mem.mp hx
  apply hf
  filter_upwards [ht' (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
  change (x (n, 0) / rootV (n, 0)) ^ 2 < 1 at hn
  intro h
  nlinarith [sq_nonneg (x (n, 0) / rootV (n, 0) - 1)]


def τ : I ≃ I := Equiv.prodCongr (Equiv.refl ℕ) (Equiv.swap 0 1)

lemma τ_zero (n : ℕ) : τ (n, 0) = (n, 1) := by simp [τ]

lemma τ_one (n : ℕ) : τ (n, 1) = (n, 0) := by simp [τ]

lemma τ_inv (i : I) : τ (τ i) = i := by
  obtain ⟨n, j⟩ := i
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> simp [τ_zero, τ_one]

noncomputable def swapLp (x : H) : H :=
  ⟨fun i => x (τ i), (ae_mem _).mpr (τ.summable_iff.mpr ((ae_mem _).mp (lp.memℓp x)))⟩

lemma swapLp_def (x : H) (i : I) : swapLp x i = x (τ i) := rfl

lemma swapLp_inv (x : H) : swapLp (swapLp x) = x := by
  ext i
  simp only [swapLp_def, τ_inv]

noncomputable def Swap : H ≃ₗᵢ[ℝ] H where
  toLinearEquiv :=
    { toFun := swapLp
      invFun := swapLp
      left_inv := swapLp_inv
      right_inv := swapLp_inv
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }
  norm_map' x := by
    change ‖swapLp x‖ = ‖x‖
    have h : ‖swapLp x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [lp.inner_eq_tsum, swapLp_def]
      exact τ.tsum_eq (fun i : I => inner ℝ (x i) (x i))
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma Swap_def (x : H) (i : I) : Swap x i = x (τ i) := rfl

lemma Swap_a (i : I) : Swap (a i) = a (τ i) := by
  rw [a_def, a_def]
  ext j
  simp only [Swap_def, lp.single_apply, Pi.single_apply]
  have ht : τ j = i ↔ j = τ i := by
    constructor
    · intro h
      rw [← h, τ_inv]
    · intro h
      rw [h, τ_inv]
  simp only [ht]

lemma Swap_b (i : I) : Swap (b i) = if i.2 = 0 then b i else -b i := by
  obtain ⟨n, j⟩ := i
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · rw [show (n, (0 : Fin 2)).2 = 0 from rfl, if_pos rfl, b_def, rot_zero, map_smul,
      map_add, Swap_a, Swap_a, τ_zero, τ_one, add_comm]
  · rw [show (n, (1 : Fin 2)).2 = 1 from rfl, if_neg (by decide : (1 : Fin 2) ≠ 0),
      b_def, rot_one, map_smul, map_sub, Swap_a, Swap_a, τ_zero, τ_one]
    rw [← smul_neg, neg_sub]

lemma char_map_liniso (p : Measure H) (T : H ≃ₗᵢ[ℝ] H) (y : H) :
    charFun (p.map T) y = charFun p (T.symm y) := by
  change (∫ x, integrand y x ∂p.map T) = ∫ x, integrand (T.symm y) x ∂p
  rw [integral_map T.continuous.measurable.aemeasurable
    (integrand_continuous y).measurable.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun x => by
    change integrand y (T x) = integrand (T.symm y) x
    rw [integrand, integrand, liniso_inner_left])

lemma char_μ_tsum (y : H) : charFun μ y = phase (∑' i, (v i : ℝ) * y i ^ 2) := by
  rw [char_μ, (diag_inner (fun i => (v i : ℝ)) v_norm y).tsum_eq]
  rfl

/-- Swapping the coordinates fixes the sum directions and negates the difference directions. -/
lemma perm_cov_symmetry (σ : Equiv.Perm I) (R : H ≃ₗᵢ[ℝ] H)
    (hR : ∀ i, R (b i) = b (σ i)) :
    (ν.map R.symm).map Swap = ν.map R.symm := by
  apply Measure.ext_of_charFun
  funext y
  simp only [char_map_liniso, ν, LinearIsometryEquiv.symm_symm, char_μ_tsum]
  congr 1
  apply tsum_congr
  intro i
  have hr : R.symm (b i) = b (σ.symm i) := by
    apply R.injective
    rw [R.apply_symm_apply, hR, σ.apply_symm_apply]
  have h (z : H) : U.symm (R z) i = ⟪b (σ.symm i), z⟫ := by
    change b.repr (R z) i = _
    rw [b.repr_apply_apply, liniso_inner_right, hr]
  rw [h, h, ← liniso_inner_left Swap, Swap_b]
  split_ifs <;> simp

lemma good_swap (x : H) : Swap x ∈ good 1 ↔ x ∈ good 0 := by
  change Tendsto (fun n : ℕ => (Swap x (n, 1) / rootV (n, 0)) ^ 2) atTop (𝓝 0) ↔ _
  simp only [Swap_def, τ_one, good, Set.mem_ofPred_eq]

lemma no_perm_ac : ¬ ∃ (σ : Equiv.Perm I) (R : H ≃ₗᵢ[ℝ] H),
    (∀ i, R (b i) = b (σ i)) ∧ ν.map R.symm ≪ μ := by
  rintro ⟨σ, R, hR, hac⟩
  let p := ν.map R.symm
  have : IsProbabilityMeasure p := Measure.isProbabilityMeasure_map R.symm.continuous.measurable.aemeasurable
  have hg : ∀ᵐ x ∂p, x ∈ good 1 := hac.ae_le μ_good_one
  have hb : ∀ᵐ x ∂p, x ∉ good 0 := hac.ae_le μ_bad_zero
  have hp : p.map Swap = p := perm_cov_symmetry σ R hR
  have hgs : ∀ᵐ x ∂p, Swap x ∈ good 1 := by
    apply ae_of_ae_map Swap.continuous.measurable.aemeasurable
    rw [hp]
    exact hg
  have hf : ∀ᵐ _ : H ∂p, False := by
    filter_upwards [hb, hgs] with x hx hy
    exact hx ((good_swap x).mp hy)
  exact hf.exists.choose_spec

end OMA.X_mo_162758

open OMA.X_mo_162758

theorem OMA.solution : type_of% @OMA.S_mo_162758.main := by
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    μ, ν, I, a, b, (fun i => (v i : ℝ)), Q, μ_centered, ν_centered, Q_pos, Q_sq,
    a_eigen, b_eigen, b_range_Q, no_perm_ac⟩
