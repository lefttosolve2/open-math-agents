import OMAStatements.S_mo_381292
import Mathlib

namespace OMA.X_mo_381292

open OMA.S_mo_381292 MeasureTheory ProbabilityTheory Set Filter Finset
open scoped unitInterval Topology

noncomputable def factor (a b z : ℝ) : ℝ :=
  if z = 0 then 0 else (b - Real.log z) ^ (-a)

lemma factor_cont {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (factor a b) (Icc 0 1) := by
  intro z hz
  by_cases h : z = 0
  · subst z
    apply continuousWithinAt_sdiff_self.mp
    have hs : Icc (0 : ℝ) 1 \ ({0} : Set ℝ) ⊆ Ioi 0 := by
      intro x hx
      exact lt_of_le_of_ne hx.1.1 (by simpa using Ne.symm hx.2)
    have ht : Tendsto (fun x : ℝ => b - Real.log x) (𝓝[>] 0) atTop := by
      simpa [Function.comp_def, sub_eq_add_neg] using
        tendsto_atTop_add_const_left _ b (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have he := ((tendsto_rpow_neg_atTop ha).comp ht).mono_left (nhdsWithin_mono _ hs)
    change Tendsto (factor a b) (𝓝[Icc 0 1 \ {0}] 0) (𝓝 (factor a b 0))
    rw [show factor a b 0 = 0 by simp [factor]]
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := by simpa using hx.2
    simp [factor, hx']
  · have hn : 0 < b - Real.log z := sub_pos.mpr
      ((Real.log_nonpos hz.1 hz.2).trans_lt hb)
    have hc : ContinuousAt (fun x : ℝ => (b - Real.log x) ^ (-a)) z :=
      (continuousAt_const.sub (Real.continuousAt_log h)).rpow_const (Or.inl hn.ne')
    have he : factor a b =ᶠ[𝓝 z] fun x => (b - Real.log x) ^ (-a) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({0} : Set ℝ)ᶜ from h)] with x hx
      have hh : x ≠ 0 := hx
      simp [factor, hh]
    exact (hc.congr he.symm).continuousWithinAt

lemma transformed_cont {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ContinuousOn (transformed a b) (Icc 0 1) := by
  change ContinuousOn (fun z => ∏ i, factor (a i) (b i) z) (Icc 0 1)
  exact continuousOn_finsetProd _ (fun i _ => factor_cont (ha i) (hb i))

lemma transformed_mono {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    MonotoneOn (transformed a b) (Icc 0 1) := by
  intro u hu v hv huv
  change (∏ i, factor (a i) (b i) u) ≤ ∏ i, factor (a i) (b i) v
  have hn (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (i : Fin m) : 0 ≤ factor (a i) (b i) z := by
    unfold factor
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (sub_nonneg.mpr ((Real.log_nonpos hz.1 hz.2).trans (hb i).le)) _
  apply Finset.prod_le_prod (fun i _ => hn u hu i)
  intro i _
  by_cases h0 : u = 0
  · rw [h0, show factor (a i) (b i) 0 = 0 by simp [factor]]
    exact hn v hv i
  have hup : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm h0)
  have hvp := hup.trans_le huv
  have hlog := Real.log_le_log hup huv
  have hbase : 0 < b i - Real.log v := sub_pos.mpr
    ((Real.log_nonpos hv.1 hv.2).trans_lt (hb i))
  simp only [factor, if_neg h0, if_neg hvp.ne']
  exact Real.rpow_le_rpow_of_nonpos hbase (sub_le_sub_left hlog _) (neg_nonpos.mpr (ha i).le)

lemma gamma_ae_nonneg (a r : ℝ) : ∀ᵐ x ∂gammaMeasure a r, 0 ≤ x := by
  apply ae_iff.mpr
  change gammaMeasure a r {x | ¬ 0 ≤ x} = 0
  have he : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
  rw [he, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

lemma gamma_pdf_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, gammaPDFReal a r x) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (gammaPDFReal_nonneg ha hr))
    (stronglyMeasurable_gammaPDFReal _ _).aestronglyMeasurable]
  change (∫⁻ x, gammaPDF a r x).toReal = 1
  rw [lintegral_gammaPDF_eq_one ha hr, ENNReal.toReal_one]

lemma gamma_laplace {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 ≤ t) :
    (∫ x, Real.exp (-(t * x)) ∂gammaMeasure a r) = (r / (r + t)) ^ a := by
  have hrs := add_pos_of_pos_of_nonneg hr ht
  unfold gammaMeasure
  have hmeas : Measurable (gammaPDF a r) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  have hfin : ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF a r x < ⊤ :=
    Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfin]
  have he (x : ℝ) : (gammaPDF a r x).toReal • Real.exp (-(t * x)) =
      (r / (r + t)) ^ a * gammaPDFReal a (r + t) x := by
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x), smul_eq_mul]
    by_cases hx : 0 ≤ x
    · simp only [gammaPDFReal, if_pos hx, Real.div_rpow hr.le hrs.le]
      rw [show -((r + t) * x) = -(r * x) + -(t * x) by ring, Real.exp_add]
      have hp : (r + t) ^ a ≠ 0 := (Real.rpow_pos_of_pos hrs _).ne'
      field_simp
    · simp [gammaPDFReal, hx]
  simp_rw [he, integral_const_mul, gamma_pdf_one ha hrs, mul_one]

lemma gamma_laplace_scale {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    (∫ x, Real.exp (-(t * x)) ∂gammaMeasure a b⁻¹) = (1 + b * t) ^ (-a) := by
  rw [gamma_laplace ha (inv_pos.mpr hb) ht, Real.rpow_neg (by positivity)]
  have he : b⁻¹ / (b⁻¹ + t) = (1 + b * t)⁻¹ := by
    have h1 : b⁻¹ + t ≠ 0 := (add_pos_of_pos_of_nonneg (inv_pos.mpr hb) ht).ne'
    have h2 : 1 + b * t ≠ 0 := (by positivity : 0 < 1 + b * t).ne'
    field_simp
  rw [he, Real.inv_rpow (by positivity : 0 ≤ 1 + b * t)]

noncomputable def gammaProd {n : ℕ} (a b : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => gammaMeasure (a i) (b i)⁻¹)

lemma gammaProd_prob {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    IsProbabilityMeasure (gammaProd a b) := by
  let _ : ∀ i : Fin n, IsProbabilityMeasure (gammaMeasure (a i) (b i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) (inv_pos.mpr (hb i))
  unfold gammaProd
  infer_instance

lemma gammaProd_ae {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∀ᵐ x ∂gammaProd a b, ∀ i, 0 ≤ x i := by
  let _ : ∀ i : Fin n, IsProbabilityMeasure (gammaMeasure (a i) (b i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) (inv_pos.mpr (hb i))
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun i => gammaMeasure (a i) (b i)⁻¹) i).quasiMeasurePreserving.ae
    (gamma_ae_nonneg _ _)

noncomputable def toInterval {n : ℕ} (x : Fin n → ℝ) : I :=
  ⟨min 1 (Real.exp (-∑ i, x i)), ⟨le_min zero_le_one (Real.exp_pos _).le, min_le_left _ _⟩⟩

lemma interval_meas (n : ℕ) : Measurable (@toInterval n) := by
  apply Measurable.subtype_mk
  fun_prop

lemma interval_val {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (toInterval x : ℝ) = Real.exp (-∑ i, x i) :=
  min_eq_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun i _ => hx i)))

noncomputable def intervalLaw {n : ℕ} (a b : Fin n → ℝ) : Measure I :=
  (gammaProd a b).map toInterval

lemma intervalLaw_prob {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    IsProbabilityMeasure (intervalLaw a b) := by
  let _ := gammaProd_prob a b ha hb
  exact Measure.isProbabilityMeasure_map (interval_meas n).aemeasurable

lemma integral_interval_power {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (k : ℕ) :
    (∫ z : I, (z : ℝ) ^ k ∂intervalLaw a b) = ∏ i, (1 + b i * (k : ℝ)) ^ (-a i) := by
  have hm : Measurable (fun z : I => (z : ℝ) ^ k) := by fun_prop
  rw [intervalLaw, integral_map (interval_meas n).aemeasurable hm.aestronglyMeasurable]
  have he : (fun x : Fin n → ℝ => (toInterval x : ℝ) ^ k) =ᵐ[gammaProd a b]
      (fun x => ∏ i, Real.exp (-((k : ℝ) * x i))) := by
    filter_upwards [gammaProd_ae a b ha hb] with x hx
    rw [interval_val hx, ← Real.exp_nat_mul, ← Real.exp_sum]
    congr 1
    rw [mul_neg, mul_sum, sum_neg_distrib]
  rw [integral_congr_ae he]
  let _ : ∀ i : Fin n, IsProbabilityMeasure (gammaMeasure (a i) (b i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) (inv_pos.mpr (hb i))
  unfold gammaProd
  rw [integral_fintype_prod_eq_prod (fun _ (x : ℝ) => Real.exp (-((k : ℝ) * x)))]
  exact prod_congr rfl fun i _ => gamma_laplace_scale (ha i) (hb i) (by positivity)

noncomputable def transformedMap {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) : C(I, ℝ) :=
  ⟨fun z => transformed a b z, (transformed_cont a b ha hb).domRestrict⟩

lemma integrable_cm (ρ : Measure I) [IsFiniteMeasure ρ] (f : C(I, ℝ)) :
    Integrable f ρ :=
  Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
    (Eventually.of_forall f.norm_coe_le_norm)

noncomputable def mean (ρ : Measure I) (f : C(I, ℝ)) : ℝ := ∫ z, f z ∂ρ

lemma mean_abs_bound (ρ : Measure I) [IsProbabilityMeasure ρ] (f g : C(I, ℝ)) (e : ℝ)
    (h : ∀ z, |f z - g z| ≤ e) : |mean ρ f - mean ρ g| ≤ e := by
  rw [mean, mean, ← integral_sub (integrable_cm ρ f) (integrable_cm ρ g), ← Real.norm_eq_abs]
  have h' : ∀ᵐ z ∂ρ, ‖f z - g z‖ ≤ e :=
    Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using h z)
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const h'

lemma mean_cont (ρ : Measure I) [IsProbabilityMeasure ρ] :
    Continuous (mean ρ) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro f g
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  exact mean_abs_bound ρ f g (dist f g) fun z => by
    simpa only [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) z

lemma transformed_integral {m n : ℕ} (a b : Fin m → ℝ) (α β : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    mean (intervalLaw α β) (transformedMap a b ha hb) =
      ∫ x : Fin n → ℝ, ∏ j, (b j + ∑ i, x i) ^ (-a j) ∂gammaProd α β := by
  rw [mean, intervalLaw, integral_map (interval_meas n).aemeasurable
    (transformedMap a b ha hb).continuous.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [gammaProd_ae α β hα hβ] with x hx
  change transformed a b (toInterval x : ℝ) = _
  rw [interval_val hx]
  simp [transformed, Real.exp_ne_zero, Real.log_exp, sub_neg_eq_add]

lemma integral_poly {n : ℕ} (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (p : Polynomial ℝ) :
    (∫ z : I, p.eval (z : ℝ) ∂intervalLaw α β) =
      p.sum fun k c => c * ∏ i, (1 + β i * (k : ℝ)) ^ (-α i) := by
  let ρ := intervalLaw α β
  let _ : IsProbabilityMeasure ρ := intervalLaw_prob α β hα hβ
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [integral_const_mul, integral_interval_power α β hα hβ]
  · intro k hk
    let f : C(I, ℝ) := ⟨fun z => (z : ℝ) ^ k, by fun_prop⟩
    exact (integrable_cm ρ f).const_mul (p.coeff k)

lemma bernstein_eval {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (N : ℕ) (z : I) :
    (approximationPoly a b N).eval (z : ℝ) = bernsteinApproximation N (transformedMap a b ha hb) z := by
  simp only [approximationPoly, Polynomial.eval_finsetSum, Polynomial.eval_C_mul,
    bernsteinApproximation.apply, smul_eq_mul]
  apply sum_congr rfl
  intro k _
  change transformed a b ((k : ℝ) / N) * (bernsteinPolynomial ℝ N k).eval (z : ℝ) =
    (bernsteinPolynomial ℝ N k).eval (z : ℝ) * transformed a b ((k : ℝ) / N)
  exact mul_comm _ _

lemma approx_mean {m n : ℕ} (a b : Fin m → ℝ) (α β : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (N : ℕ) :
    mean (intervalLaw α β) (bernsteinApproximation N (transformedMap a b ha hb)) =
      approximation a b α β N := by
  unfold mean approximation
  simp_rw [← bernstein_eval a b ha hb N]
  exact integral_poly α β hα hβ _

lemma monomial_bound {c u z v : ℝ} (hu : 0 ≤ u) (huz : u ≤ z) (hzv : z ≤ v) (d : ℕ) :
    min (c * u ^ d) (c * v ^ d) ≤ c * z ^ d ∧
      c * z ^ d ≤ max (c * u ^ d) (c * v ^ d) := by
  have h1 := pow_le_pow_left₀ hu huz d
  have h2 := pow_le_pow_left₀ (hu.trans huz) hzv d
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hc),
      (mul_le_mul_of_nonneg_left h2 hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hc),
      (mul_le_mul_of_nonpos_left h1 hc).trans (le_max_left _ _)⟩

lemma polynomial_bound (p : Polynomial ℝ) {u z v : ℝ} (hu : 0 ≤ u) (huz : u ≤ z)
    (hzv : z ≤ v) : polyLo p u v ≤ p.eval (z : ℝ) ∧ p.eval (z : ℝ) ≤ polyHi p u v := by
  rw [Polynomial.eval_eq_sum]
  unfold polyLo polyHi Polynomial.sum
  exact ⟨sum_le_sum (fun i _ => (monomial_bound hu huz hzv i).1),
    sum_le_sum (fun i _ => (monomial_bound hu huz hzv i).2)⟩

lemma mesh {K : ℕ} (hK : 0 < K) (z : I) : ∃ j : Fin K,
    (j : ℝ) / K ≤ (z : ℝ) ∧ (z : ℝ) ≤ ((j : ℝ) + 1) / K := by
  have hK' : (0 : ℝ) < K := by positivity
  by_cases hz : (z : ℝ) = 1
  · let j : Fin K := ⟨K - 1, by omega⟩
    refine ⟨j, ?_, ?_⟩
    · rw [hz, div_le_one hK']
      exact_mod_cast (show j.val ≤ K by have := j.isLt; omega)
    · rw [hz, le_div_iff₀ hK', one_mul]
      exact_mod_cast (show K ≤ j.val + 1 by dsimp [j]; omega)
  · have hlt : (z : ℝ) < 1 := lt_of_le_of_ne z.property.2 hz
    have hlt' : (z : ℝ) * K < K := by nlinarith only [mul_lt_mul_of_pos_right hlt hK']
    let j : Fin K := ⟨⌊(z : ℝ) * K⌋₊, Nat.floor_lt (mul_nonneg z.property.1 hK'.le) |>.mpr hlt'⟩
    refine ⟨j, ?_, ?_⟩
    · rw [div_le_iff₀ hK']
      exact Nat.floor_le (mul_nonneg z.property.1 hK'.le)
    · rw [le_div_iff₀ hK']
      exact (Nat.lt_floor_add_one ((z : ℝ) * K)).le

lemma mesh_endpoints {K : ℕ} (hK : 0 < K) (j : Fin K) :
    (j : ℝ) / K ∈ Icc (0 : ℝ) 1 ∧ ((j : ℝ) + 1) / K ∈ Icc (0 : ℝ) 1 := by
  have hK' : (0 : ℝ) < K := by positivity
  have h : (j : ℝ) + 1 ≤ K := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  exact ⟨⟨by positivity, (div_le_one hK').mpr (by linarith)⟩,
    ⟨by positivity, (div_le_one hK').mpr h⟩⟩

lemma certified_uniform {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) {N K : ℕ} {e : ℝ} (hc : certified a b N K e) (z : I) :
    |(approximationPoly a b N).eval (z : ℝ) - transformed a b z| ≤ e := by
  obtain ⟨j, hj, hj'⟩ := mesh hc.1 z
  have ht := mesh_endpoints hc.1 j
  have hp := polynomial_bound (approximationPoly a b N) ht.1.1 hj hj'
  have h1 := transformed_mono a b ha hb ht.1 z.property hj
  have h2 := transformed_mono a b ha hb z.property ht.2 hj'
  have he := hc.2 j
  dsimp only at he
  exact abs_le.mpr ⟨by linarith [he.2], by linarith [he.1]⟩

end OMA.X_mo_381292

open OMA.S_mo_381292 OMA.X_mo_381292 Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_381292.main := by
  intro m n a b α β ha hb hα hβ
  dsimp only
  let ρ := intervalLaw α β
  let _ : IsProbabilityMeasure ρ := intervalLaw_prob α β hα hβ
  let f := transformedMap a b ha hb
  have hE := transformed_integral a b α β ha hb hα hβ
  change mean ρ f = _ at hE
  unfold gammaProd at hE
  rw [← hE]
  have happrox (N : ℕ) : mean ρ (bernsteinApproximation N f) = approximation a b α β N :=
    approx_mean a b α β ha hb hα hβ N
  refine ⟨?_, ?_⟩
  · have hfun : approximation a b α β = fun N => mean ρ (bernsteinApproximation N f) :=
      funext fun N => (happrox N).symm
    rw [hfun]
    exact ((mean_cont ρ).continuousAt (x := f)).tendsto.comp (bernsteinApproximation_uniform f)
  · intro N K e hcert
    rw [← happrox N]
    apply mean_abs_bound ρ _ _ _
    intro z
    rw [← bernstein_eval a b ha hb N]
    exact certified_uniform a b ha hb hcert z
