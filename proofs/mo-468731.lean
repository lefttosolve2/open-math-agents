import OMAStatements.S_mo_468731


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace ExponentialBarrier

private theorem lintegral_fin_prod {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∫⁻ z : ℝ × (Fin n → ℝ), f 0 z.1 * ∏ i, f i.succ (z.2 i)
          ∂(μ 0).prod (Measure.pi (fun i : Fin n ↦ μ i.succ)) := by
        simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.zero_succAbove, cast_eq, Fin.cons_zero] using
          ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_map_equiv
            (fun x : Fin (n+1) → ℝ ↦ ∏ i, f i (x i))
      _ = (∫⁻ y, f 0 y ∂μ 0) * ∏ i : Fin n, ∫⁻ y, f i.succ y ∂μ i.succ := by
        have hm : Measurable (fun x : Fin n → ℝ ↦ ∏ i, f i.succ (x i)) :=
          Finset.measurable_prod _ fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i)
        rw [lintegral_prod_mul (g := fun x : Fin n → ℝ ↦ ∏ i, f i.succ (x i))
          (hf 0).aemeasurable hm.aemeasurable]
        rw [ih (fun i : Fin n ↦ μ i.succ) (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
      _ = _ := (Fin.prod_univ_succ (fun i ↦ ∫⁻ y, f i y ∂μ i)).symm

private theorem density_of_product {n : ℕ} (μ ν : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (h : ∀ i, (μ i).withDensity (f i) = ν i) :
    (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) = Measure.pi ν := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi, lintegral_fin_prod _ _ hf]
  apply Finset.prod_congr rfl
  intro i _
  rw [← h i, withDensity_apply _ (hs i)]

private theorem exp_tilt (r : ℝ) (hr : 0 < r) :
    (expMeasure r⁻¹).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (Real.log r - (1-r⁻¹)*x))) =
      expMeasure 1 := by
  change (volume.withDensity (exponentialPDF r⁻¹)).withDensity _ = volume.withDensity (exponentialPDF 1)
  have hm : Measurable (exponentialPDF r⁻¹) := ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal _)
  rw [← withDensity_mul _ hm (by fun_prop)]
  congr 1
  funext x
  by_cases hx : 0 ≤ x
  · rw [Pi.mul_apply, exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show Real.log r - (1-r⁻¹)*x = Real.log r + (-(1-r⁻¹)*x) by ring,
      Real.exp_add, Real.exp_log hr]
    rw [show r⁻¹ * Real.exp (-(r⁻¹*x)) * (r * Real.exp (-(1-r⁻¹)*x)) =
      (r⁻¹*r) * (Real.exp (-(r⁻¹*x)) * Real.exp (-(1-r⁻¹)*x)) by ring,
      inv_mul_cancel₀ hr.ne', ← Real.exp_add]
    simp only [one_mul]
    congr 1
    ring
  · simp [exponentialPDF_of_neg (lt_of_not_ge hx)]

/-- The unit-rate product law is an explicit change of density from the
    product law whose coordinate means are the positive numbers rᵢ. -/
theorem product_change_of_measure {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    (Measure.pi (fun i ↦ expMeasure (r i)⁻¹)).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (∑ i, (Real.log (r i) - (1-(r i)⁻¹)*x i)))) =
    Measure.pi (fun _ : Fin n ↦ expMeasure 1) := by
  let : ∀ i, IsProbabilityMeasure (expMeasure (r i)⁻¹) :=
    fun i ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr (hr i))
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let g (i : Fin n) (x : ℝ) := ENNReal.ofReal (Real.exp (Real.log (r i) - (1-(r i)⁻¹)*x))
  have hm (i : Fin n) : Measurable (g i) := by dsimp [g]; fun_prop
  have h := density_of_product (fun i ↦ expMeasure (r i)⁻¹) (fun _ ↦ expMeasure 1) g hm
    (fun i ↦ exp_tilt _ (hr i))
  convert h using 2
  funext x
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]

private theorem unit_product_density {n : ℕ} :
    (volume : Measure (Fin n → ℝ)).withDensity (fun x ↦ ∏ j, exponentialPDF 1 (x j)) =
      Measure.pi (fun _ : Fin n ↦ expMeasure 1) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact density_of_product (fun _ ↦ (volume : Measure ℝ)) (fun _ ↦ expMeasure 1)
    (fun _ ↦ exponentialPDF 1)
    (fun _ ↦ ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal _))
    (fun _ ↦ rfl)

private theorem density_translate {n : ℕ} (i : Fin n) (δ : ℝ) (hδ : 0 ≤ δ)
    (x : Fin n → ℝ) (hx : 0 ≤ x i) :
    (∏ j, exponentialPDF 1 ((x + (Pi.single i δ : Fin n → ℝ)) j)) =
      ENNReal.ofReal (Real.exp (-δ)) * ∏ j, exponentialPDF 1 (x j) := by
  classical
  have equiv (j : Fin n) :
      exponentialPDF 1 ((x + (Pi.single i δ : Fin n → ℝ)) j) =
        (if j = i then ENNReal.ofReal (Real.exp (-δ)) else 1) * exponentialPDF 1 (x j) := by
    by_cases he : j = i
    · subst j
      simp only [Pi.add_apply, Pi.single_eq_same, if_true, exponentialPDF_of_nonneg (add_nonneg hx hδ),
        exponentialPDF_of_nonneg hx, one_mul]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    · simp [he]
  rw [Finset.prod_congr rfl (fun j _ ↦ equiv j), Finset.prod_mul_distrib]
  simp

/-- Translating one nonnegative coordinate of a measurable event multiplies
    its unit-rate product probability by the exponential survival factor. -/
theorem product_shift_coordinate {n : ℕ} (i : Fin n) (δ : ℝ) (hδ : 0 ≤ δ)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (hpos : ∀ x ∈ A, 0 ≤ x i) :
    (Measure.pi (fun _ : Fin n ↦ expMeasure 1))
      ((fun x ↦ Function.update x i (x i + δ)) '' A) =
      ENNReal.ofReal (Real.exp (-δ)) * (Measure.pi (fun _ : Fin n ↦ expMeasure 1)) A := by
  classical
  have heq : (fun x : Fin n → ℝ ↦ Function.update x i (x i + δ)) = (· + Pi.single i δ) := by
    funext x j
    by_cases he : j = i
    · subst j; simp
    · simp [Function.update_of_ne he, Pi.single_eq_of_ne he]
  rw [heq, ← unit_product_density, withDensity_apply _ ((measurableEmbedding_addRight _).measurableSet_image' hA),
    withDensity_apply _ hA]
  rw [← (measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (Pi.single i δ)).setLIntegral_comp_emb
    (measurableEmbedding_addRight _) (fun x ↦ ∏ j, exponentialPDF 1 (x j)) A]
  calc
    _ = ∫⁻ x in A, ENNReal.ofReal (Real.exp (-δ)) * ∏ j, exponentialPDF 1 (x j) :=
        setLIntegral_congr_fun hA fun x hx ↦ density_translate i δ hδ x (hpos x hx)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end ExponentialBarrier

/-! Kolmogorov's maximal inequality for a finite product of centered increments,
proved by conditioning on the first increment and retaining the starting height. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace ExponentialBarrier

/-- Includes time zero and all the partial sums of the centered coordinates. -/
def crosses : {n : ℕ} → (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ) → Prop
  | 0, _, x, δ, _ => δ ≤ |x|
  | n + 1, r, x, δ, w => δ ≤ |x| ∨
      crosses (fun i : Fin n ↦ r i.succ) (x + (w 0 - r 0)) δ (fun i ↦ w i.succ)

lemma measurableSet_crosses {α : Type*} [MeasurableSpace α] {n : ℕ}
    (r : Fin n → ℝ) (δ : ℝ) (x : α → ℝ) (w : α → Fin n → ℝ)
    (hx : Measurable x) (hw : ∀ i, Measurable (fun a ↦ w a i)) :
    MeasurableSet {a | crosses r (x a) δ (w a)} := by
  induction n generalizing x with
  | zero => exact measurableSet_le measurable_const hx.abs
  | succ n ih =>
    exact (measurableSet_le measurable_const hx.abs).union
      (ih (fun i ↦ r i.succ) (fun a ↦ x a + (w a 0 - r 0))
        (fun a i ↦ w a i.succ) (hx.add ((hw 0).sub measurable_const)) (fun i ↦ hw i.succ))

/-- Quantitative maximal bound, including the starting position. The moment
identity is the one-coordinate mean and variance, written in shifted form. -/
theorem kolmogorov_product {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (r v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hmom : ∀ i x, Integrable (fun y : ℝ ↦ (x + (y - r i))^2) (μ i) ∧
      (∫ y : ℝ, (x + (y - r i))^2 ∂μ i) = x^2 + v i) (x δ : ℝ) (hδ : 0 < δ) :
    Measure.pi μ {w | crosses r x δ w} ≤ ENNReal.ofReal ((x^2 + ∑ i, v i) / δ^2) := by
  have hbase {m : ℕ} (μ' : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ' i)]
      (v' : Fin m → ℝ) (hv' : ∀ i, 0 ≤ v' i) (z : ℝ) (hz : δ ≤ |z|)
      (A : Set (Fin m → ℝ)) :
      Measure.pi μ' A ≤ ENNReal.ofReal ((z^2 + ∑ i, v' i) / δ^2) := by
    apply (prob_le_one).trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (sq_pos_of_pos hδ)).2
    have h := mul_self_le_mul_self hδ.le hz
    rw [abs_mul_abs_self] at h
    have hs : 0 ≤ ∑ i, v' i := Finset.sum_nonneg (fun i _ ↦ hv' i)
    nlinarith
  induction n generalizing x with
  | zero =>
    by_cases hx : δ ≤ |x|
    · exact hbase μ v hv x hx _
    · simp [crosses, hx]
  | succ n ih =>
    by_cases hx : δ ≤ |x|
    · exact hbase μ v hv x hx _
    let ν := fun i : Fin n ↦ μ i.succ
    let s := fun i : Fin n ↦ r i.succ
    let q := fun i : Fin n ↦ v i.succ
    let (i : Fin n) : IsProbabilityMeasure (ν i) := inferInstanceAs (IsProbabilityMeasure (μ i.succ))
    have hbound (y : ℝ) :
        Measure.pi ν {w | crosses s (x + (y - r 0)) δ w} ≤
          ENNReal.ofReal (((x + (y - r 0))^2 + ∑ i, q i) / δ^2) := by
      apply ih ν s q (fun i ↦ hv i.succ) (fun i ↦ hmom i.succ)
    have he : Measure.pi μ {w | crosses r x δ w} = (μ 0).prod (Measure.pi ν)
        {p : ℝ × (Fin n → ℝ) | crosses s (x + (p.1 - r 0)) δ p.2} := by
      rw [← (measurePreserving_piFinSuccAbove μ 0).symm.measure_preimage_equiv]
      congr 1
      ext p
      simp [crosses, hx, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        s]
    rw [he, Measure.prod_apply (measurableSet_crosses s δ (fun p : ℝ × (Fin n → ℝ) ↦ x + (p.1 - r 0)) Prod.snd (by fun_prop)
      (fun i ↦ (measurable_pi_apply i).comp measurable_snd))]
    calc
      _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (((x + (y - r 0))^2 + ∑ i, q i) / δ^2) ∂μ 0 :=
        lintegral_mono (fun y ↦ hbound y)
      _ = ENNReal.ofReal ((x^2 + ∑ i, v i) / δ^2) := by
        have H := hmom 0 x
        rw [← ofReal_integral_eq_lintegral_ofReal
          (f := fun y : ℝ ↦ ((x + (y-r 0))^2 + ∑ i, q i) / δ^2)
          ((H.1.add (integrable_const (∑ i, q i))).div_const (δ^2))
          (Filter.Eventually.of_forall (fun y ↦ div_nonneg
            (add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ ↦ hv i.succ))) (sq_nonneg _)))]
        congr 1
        rw [integral_div, integral_add H.1 (integrable_const _), H.2, integral_const,
          Fin.sum_univ_succ]
        simp [q, add_assoc]

private lemma exp_raw_moment {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∫ y : ℝ, y^k ∂expMeasure a) = (k.factorial : ℝ) / a^k := by
  change (∫ y : ℝ, y^k ∂volume.withDensity (exponentialPDF a)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := exponentialPDF a) (show Measurable (exponentialPDF a) from
      ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal a))
    (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  have coeff (y : ℝ) : (exponentialPDF a y).toReal • y^k =
      (Ici (0 : ℝ)).indicator (fun t ↦ a * (t^k * Real.exp (-(a*t)))) y := by
    by_cases hy : 0 ≤ y
    · rw [indicator_of_mem (show y ∈ Ici (0 : ℝ) from hy), exponentialPDF_of_nonneg hy,
        ENNReal.toReal_ofReal (by positivity)]
      simp only [smul_eq_mul]
      ring
    · rw [indicator_of_notMem (show y ∉ Ici (0 : ℝ) from hy), exponentialPDF_of_neg (lt_of_not_ge hy)]
      simp
  simp_rw [coeff]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) ha
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ,
    Real.rpow_natCast] at h
  simp only [Real.rpow_natCast] at h
  rw [h, pow_succ, one_div, inv_pow]
  field_simp

private lemma exp_shift_moment {r : ℝ} (hr : 0 < r) (z : ℝ) :
    Integrable (fun y : ℝ ↦ (z + (y-r))^2) (expMeasure r⁻¹) ∧
    (∫ y : ℝ, (z + (y-r))^2 ∂expMeasure r⁻¹) = z^2 + r^2 := by
  let Q := expMeasure r⁻¹
  let : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure (inv_pos.mpr hr)
  have h₁ : (∫ y : ℝ, y ∂Q) = r := by
    simpa [Q] using exp_raw_moment (inv_pos.mpr hr) 1
  have h₂ : (∫ y : ℝ, y^2 ∂Q) = 2*r^2 := by
    simpa [Q, div_eq_mul_inv] using exp_raw_moment (inv_pos.mpr hr) 2
  have I₁ : Integrable (fun y : ℝ ↦ y) Q := Integrable.of_integral_ne_zero (h₁.trans_ne hr.ne')
  have I₂ : Integrable (fun y : ℝ ↦ y^2) Q :=
    Integrable.of_integral_ne_zero (h₂.trans_ne (by positivity))
  have e : (fun y : ℝ ↦ (z + (y-r))^2) =
      (fun y : ℝ ↦ (y^2 + (2*(z-r))*y) + (z-r)^2) := by funext y; ring
  rw [e]
  constructor
  · exact (I₂.add (I₁.const_mul _)).add (integrable_const _)
  · change (∫ y : ℝ, y^2 + (2*(z-r))*y + (z-r)^2 ∂Q) = _
    rw [integral_add (f := fun y : ℝ ↦ y^2 + (2*(z-r))*y) (g := fun _ ↦ (z-r)^2)
        (I₂.add (I₁.const_mul _)) (integrable_const _),
      integral_add I₂ (I₁.const_mul (2*(z-r))), integral_const_mul, h₁, h₂, integral_const]
    simp
    ring

/-- Both tails are included at every prefix, under the actual exponential product law. -/
theorem exponential_crosses_bound {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (δ : ℝ) (hδ : 0 < δ) :
    (Measure.pi (fun i ↦ expMeasure (r i)⁻¹)) {w | crosses r 0 δ w} ≤
      ENNReal.ofReal ((∑ i, (r i)^2) / δ^2) := by
  let (i : Fin n) : IsProbabilityMeasure (expMeasure (r i)⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr (hr i))
  simpa using kolmogorov_product (fun i ↦ expMeasure (r i)⁻¹) r (fun i ↦ (r i)^2)
    (fun i ↦ sq_nonneg _) (fun i ↦ exp_shift_moment (hr i)) 0 δ hδ


private lemma crosses_of_start {n : ℕ} (r : Fin n → ℝ) (x δ : ℝ) (w : Fin n → ℝ)
    (h : δ ≤ |x|) : crosses r x δ w := by cases n <;> simp [crosses, h]

private lemma crosses_of_prefix {n : ℕ} (r w : Fin n → ℝ) (x δ : ℝ) :
    ∀ k : Fin n,
      δ ≤ |x + ∑ i : Fin n, (if i ≤ k then w i - r i else 0)| → crosses r x δ w := by
  induction n generalizing x with
  | zero => exact fun k ↦ k.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun k ↦ ?_)
    · intro h
      right
      apply crosses_of_start
      simpa [Fin.sum_univ_succ] using h
    · intro h
      right
      apply ih (fun i ↦ r i.succ) (fun i ↦ w i.succ) (x + (w 0 - r 0)) k
      simpa [Fin.sum_univ_succ, add_assoc] using h

/-- At radius δ with δ² ≥ 2∑rᵢ² the entire path lies in the closed tube
with probability at least one half. The expression for the tube uses inclusive prefixes. -/
theorem exponential_tube_half {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    {δ : ℝ} (hδ : 0 < δ) (hV : 2 * ∑ i, (r i)^2 ≤ δ^2) :
    (1 / 2 : ℝ≥0∞) ≤ (Measure.pi (fun i ↦ expMeasure (r i)⁻¹))
      {w | ∀ k : Fin n, |∑ i ∈ Finset.Iic k, (w i - r i)| ≤ δ} := by
  let Q := Measure.pi (fun i ↦ expMeasure (r i)⁻¹)
  let (i : Fin n) : IsProbabilityMeasure (expMeasure (r i)⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr (hr i))
  let : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let A : Set (Fin n → ℝ) := {w | crosses r 0 δ w}
  have H : Q A ≤ 1/2 := by
    refine (exponential_crosses_bound r hr δ hδ).trans ?_
    have hR : (∑ i, (r i)^2) / δ^2 ≤ 1/2 := (div_le_iff₀ (sq_pos_of_pos hδ)).2 (by linarith)
    exact (ENNReal.ofReal_le_ofReal hR).trans (by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
      norm_num)
  have hm : MeasurableSet A := measurableSet_crosses r δ (fun _ ↦ 0) id measurable_const
    (fun i ↦ measurable_pi_apply i)
  calc
    (1/2 : ℝ≥0∞) = 1 - 1/2 := by norm_num
    _ ≤ 1 - Q A := tsub_le_tsub_left H _
    _ = Q Aᶜ := by rw [measure_compl hm (measure_ne_top _ _), measure_univ]
    _ ≤ _ := by
      apply measure_mono
      intro w hw k
      by_contra! hk
      apply hw
      apply crosses_of_prefix r w 0 δ k
      have F : Finset.Iic k = Finset.univ.filter (fun i : Fin n ↦ i ≤ k) := by ext; simp
      simpa only [F, Finset.sum_filter, zero_add] using hk.le

/-- Kolmogorov's two-sided maximal inequality for the concrete centered exponential
partial sums (all positive times, including the terminal sum). -/
theorem exponential_prefix_maximal {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (δ : ℝ) (hδ : 0 < δ) :
    (Measure.pi (fun i ↦ expMeasure (r i)⁻¹))
      {w | ∃ k : Fin n, δ ≤ |∑ i ∈ Finset.Iic k, (w i - r i)|} ≤
      ENNReal.ofReal ((∑ i, (r i)^2) / δ^2) := by
  apply le_trans (measure_mono ?_) (exponential_crosses_bound r hr δ hδ)
  rintro w ⟨k,hk⟩
  apply crosses_of_prefix r w 0 δ k
  have F : Finset.Iic k = Finset.univ.filter (fun i : Fin n ↦ i ≤ k) := by ext; simp
  simpa only [F, Finset.sum_filter, zero_add] using hk


end ExponentialBarrier

end

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal BigOperators

namespace ExponentialBarrier

noncomputable section

def drift {N : ℕ} (r x : Fin N → ℝ) (k : Fin N) : ℝ :=
  ∑ i ∈ Finset.Iic k, (x i - r i)

def pathEvent {N : ℕ} (r : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {x | ∀ k, 0 ≤ drift r x k}

def tubeEvent {N : ℕ} (r : Fin N → ℝ) (δ : ℝ) : Set (Fin N → ℝ) :=
  {x | ∀ k, |drift r x k| ≤ δ}

def action {N : ℕ} (r : Fin N → ℝ) : ℝ := ∑ i, (r i-1-Real.log (r i))

private def tiltWeight {N : ℕ} (r : Fin N → ℝ) (i : Fin N) := 1 - (r i)⁻¹
private def weightedDrift {N : ℕ} (r x : Fin N → ℝ) :=
  ∑ i, tiltWeight r i * (x i-r i)

theorem pathEvent_measurable {N : ℕ} (r : Fin N → ℝ) : MeasurableSet (pathEvent r) := by
  simp only [pathEvent, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (by unfold drift; fun_prop)

theorem tubeEvent_measurable {N : ℕ} (r : Fin N → ℝ) (δ : ℝ) : MeasurableSet (tubeEvent r δ) := by
  simp only [tubeEvent, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (by unfold drift; fun_prop) measurable_const

/-- Decreasing nonnegative weights preserve the lower bound zero for a
    weighted sum whenever all ordinary prefix sums are nonnegative. -/
private theorem weighted_nonneg {N : ℕ} (w y : Fin N → ℝ) (hw : Antitone w)
    (hw0 : ∀ i, 0 ≤ w i) (hy : ∀ k, 0 ≤ ∑ i ∈ Finset.Iic k, y i) :
    0 ≤ ∑ i, w i*y i := by
  induction N with
  | zero => simp
  | succ n ih =>
    let last := Fin.last n
    have hr (k : Fin n) : 0 ≤ ∑ i ∈ Finset.Iic k, y i.castSucc := by
      have := hy k.castSucc
      simpa only [← Fin.map_castSuccEmb_Iic, sum_map, Fin.castSuccEmb_apply] using this
    have first := ih (fun i ↦ w i.castSucc - w last) (fun i ↦ y i.castSucc)
      (fun i j hij ↦ sub_le_sub_right (hw (Fin.castSucc_le_castSucc_iff.mpr hij)) _)
      (fun i ↦ sub_nonneg.mpr (hw (Fin.le_last i.castSucc))) hr
    have total : 0 ≤ ∑ i, y i := by
      simpa only [show Finset.Iic last = Finset.univ from by ext i; simp [last, Fin.le_last]] using hy last
    have finalTerm := mul_nonneg (hw0 last) total
    rw [Fin.sum_univ_castSucc] at finalTerm ⊢
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum] at first
    dsimp [last] at *
    linarith

private theorem weighted_bounds {n : ℕ} (r x : Fin (n+1) → ℝ)
    (hr : ∀ i, 1 ≤ r i) (hanti : Antitone r) :
    (x ∈ pathEvent r → 0 ≤ weightedDrift r x) ∧
    (∀ δ, 0 ≤ δ → x ∈ tubeEvent r δ → weightedDrift r x ≤ δ) := by
  have rp (i : Fin (n+1)) : 0 < r i := lt_of_lt_of_le zero_lt_one (hr i)
  have wn (i : Fin (n+1)) : 0 ≤ tiltWeight r i :=
    sub_nonneg.mpr ((inv_le_one₀ (rp i)).2 (hr i))
  have wa : Antitone (tiltWeight r) := fun i j hij ↦ by
    unfold tiltWeight
    exact sub_le_sub_left ((inv_le_inv₀ (rp _) (rp _)).2 (hanti hij)) _
  constructor
  · exact fun h ↦ weighted_nonneg _ _ wa wn h
  · intro δ hδ hx
    have hp (k : Fin (n+1)) : 0 ≤ ∑ i ∈ Finset.Iic k,
        ((if i = 0 then δ else 0) - (x i-r i)) := by
      rw [sum_sub_distrib]
      simp only [sum_ite_eq', Finset.mem_Iic, Fin.zero_le, if_true]
      exact sub_nonneg.mpr ((abs_le.mp (hx k)).2)
    have h := weighted_nonneg (tiltWeight r)
      (fun i ↦ (if i = 0 then δ else 0) - (x i-r i)) wa wn hp
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', Finset.mem_univ, if_true] at h
    have wle : tiltWeight r 0 ≤ 1 := sub_le_self _ (inv_nonneg.mpr (rp _).le)
    simpa [weightedDrift, mul_sub, sum_sub_distrib] using
      (sub_nonneg.mp h).trans (by simpa using mul_le_mul_of_nonneg_right wle hδ)

private theorem log_density {N : ℕ} (r x : Fin N → ℝ) (hr : ∀ i, 0 < r i) :
    (∑ i, (Real.log (r i) - (1-(r i)⁻¹)*x i)) = -action r - weightedDrift r x := by
  unfold action weightedDrift tiltWeight
  rw [← sum_neg_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  field_simp [(hr i).ne']
  ring

private theorem unit_nonneg_ae {N : ℕ} (i : Fin N) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin N ↦ expMeasure 1)), 0 ≤ x i := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hx : ∀ᵐ t ∂expMeasure 1, 0 ≤ t := by
    rw [ae_iff]
    simp only [not_le]
    change (volume.withDensity (exponentialPDF 1)) (Set.Iio 0) = 0
    rw [withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  exact (measurePreserving_eval (fun _ : Fin N ↦ expMeasure 1) i).quasiMeasurePreserving.ae hx

private theorem shift_subset {n : ℕ} (r : Fin (n+1) → ℝ) (δ : ℝ) :
    (fun x ↦ Function.update x 0 (x 0 + δ)) '' tubeEvent r δ ⊆ pathEvent r := by
  rintro _ ⟨x,hx,rfl⟩ k
  have addSingle (j : Fin (n+1)) :
      Function.update x 0 (x 0 + δ) j - r j =
        (x j-r j) + (if j = 0 then δ else 0) := by
    by_cases hj : j = 0
    · subst j; simp; ring
    · simp [hj]
  unfold drift
  simp_rw [addSingle]
  rw [sum_add_distrib]
  simp only [sum_ite_eq', Finset.mem_Iic, Fin.zero_le, if_true]
  have := (abs_le.mp (hx k)).1
  unfold drift at this
  linarith

/-- Finite-dimensional path probability estimate for an arbitrary decreasing
    sequence of exponential means. The probability premise is under the tilted law. -/
theorem finite_barrier_probability {n : ℕ} (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 1 ≤ r i) (hanti : Antitone r) (δ : ℝ) (hδ : 0 ≤ δ)
    (htube : (2:ℝ≥0∞)⁻¹ ≤ (Measure.pi (fun i ↦ expMeasure (r i)⁻¹)) (tubeEvent r δ)) :
    let p := ((Measure.pi (fun _ : Fin (n+1) ↦ expMeasure 1)) (pathEvent r)).toReal
    action r ≤ -Real.log p ∧ -Real.log p ≤ action r + 2*δ + Real.log 2 := by
  let P := Measure.pi (fun _ : Fin (n+1) ↦ expMeasure 1)
  let Q := Measure.pi (fun i ↦ expMeasure (r i)⁻¹)
  let E := pathEvent r
  let B := tubeEvent r δ
  have rp (i) : 0 < r i := lt_of_lt_of_le zero_lt_one (hr i)
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let : ∀ i, IsProbabilityMeasure (expMeasure (r i)⁻¹) :=
    fun i ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr (rp i))
  have hE : MeasurableSet E := pathEvent_measurable _
  have hB : MeasurableSet B := tubeEvent_measurable _ _
  have law (A : Set (Fin (n+1) → ℝ)) (hA : MeasurableSet A) :
      P A = ∫⁻ x in A, ENNReal.ofReal (Real.exp (-action r - weightedDrift r x)) ∂Q := by
    dsimp only [P, Q]
    rw [← product_change_of_measure r rp, withDensity_apply _ hA]
    simp only [log_density r _ rp]
  have upper : P E ≤ ENNReal.ofReal (Real.exp (-action r)) := calc
    P E = _ := law E hE
    _ ≤ ∫⁻ _ in E, ENNReal.ofReal (Real.exp (-action r)) ∂Q := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hE] with x hx
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (sub_le_self _ ((weighted_bounds r x hr hanti).1 hx)))
    _ = ENNReal.ofReal (Real.exp (-action r)) * Q E := by simp
    _ ≤ _ := by simpa using mul_le_mul_right (prob_le_one (μ := Q) (s := E))
                  (ENNReal.ofReal (Real.exp (-action r)))
  have tube_lower : ENNReal.ofReal (Real.exp (-action r - δ)) * Q B ≤ P B := by
    rw [law B hB, ← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hB] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (sub_le_sub_left ((weighted_bounds r x hr hanti).2 δ hδ hx) _))
  let Bpos : Set (Fin (n+1) → ℝ) := B ∩ {x | 0 ≤ x 0}
  have hBp : MeasurableSet Bpos := hB.inter (measurableSet_le measurable_const (measurable_pi_apply 0))
  have same : P Bpos = P B := by
    apply measure_congr
    filter_upwards [unit_nonneg_ae (N := n+1) 0] with x hx
    exact propext ⟨fun h ↦ h.1, fun h ↦ ⟨h,hx⟩⟩
  have shift : ENNReal.ofReal (Real.exp (-δ)) * P B ≤ P E := by
    rw [← same, ← product_shift_coordinate 0 δ hδ Bpos hBp (fun _ hx ↦ hx.2)]
    exact measure_mono ((Set.image_mono (Set.inter_subset_left)).trans (shift_subset r δ))
  have lower : ENNReal.ofReal (Real.exp (-action r-2*δ)) * (2:ℝ≥0∞)⁻¹ ≤ P E := calc
    _ = ENNReal.ofReal (Real.exp (-δ)) * (ENNReal.ofReal (Real.exp (-action r-δ)) * (2:ℝ≥0∞)⁻¹) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      ring
    _ ≤ _ := (mul_le_mul_right ((mul_le_mul_right htube _).trans tube_lower) _).trans shift
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top upper
  have hl := ENNReal.toReal_mono (measure_ne_top P E) lower
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hu hl
  have pos : 0 < (P E).toReal := lt_of_lt_of_le (by positivity) hl
  have hi := Real.log_le_log pos hu
  have lo := Real.log_le_log (by positivity) hl
  rw [Real.log_exp] at hi
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp, Real.log_inv] at lo
  change action r ≤ -Real.log (P E).toReal ∧ -Real.log (P E).toReal ≤ _
  constructor <;> linarith

/-- Without a probability premise, any δ that is at least the square root of
    twice the sum of coordinate variances gives the same logarithmic bounds. -/
theorem finite_barrier_of_variance {n : ℕ} (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 1 ≤ r i) (hanti : Antitone r) (δ : ℝ) (hδ : 0 < δ)
    (hV : 2 * ∑ i, (r i)^2 ≤ δ^2) :
    let p := ((Measure.pi (fun _ : Fin (n+1) ↦ expMeasure 1)) (pathEvent r)).toReal
    action r ≤ -Real.log p ∧ -Real.log p ≤ action r + 2*δ + Real.log 2 := by
  apply finite_barrier_probability r hr hanti δ hδ.le
  simpa only [one_div, tubeEvent, drift] using
    exponential_tube_half r (fun i ↦ lt_of_lt_of_le zero_lt_one (hr i)) hδ hV


end
end ExponentialBarrier

/-! Deterministic estimates for the exponential square-root barrier. -/
noncomputable section
open Finset Real Filter Set
open scoped BigOperators Topology

namespace ExponentialBarrier

def meanStep (n k : ℕ) : ℝ :=
  1 + Real.sqrt n * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k)

lemma step_den_pos (k : ℕ) : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt k := by positivity

theorem meanStep_eq (n k : ℕ) : meanStep n k =
    1 + Real.sqrt n / (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k) := by
  unfold meanStep
  congr 1
  apply (eq_div_iff (step_den_pos k).ne').2
  have h := Real.sq_sqrt (show 0 ≤ (k : ℝ) + 1 by positivity)
  have j := Real.sq_sqrt (show 0 ≤ (k : ℝ) by positivity)
  linear_combination Real.sqrt n * h - Real.sqrt n * j

theorem meanStep_ge_one (n k : ℕ) : 1 ≤ meanStep n k := by
  rw [meanStep_eq]
  exact le_add_of_nonneg_right (by positivity)

theorem meanStep_antitone (n : ℕ) : Antitone (meanStep n) := by
  intro a b hab
  rw [meanStep_eq, meanStep_eq]
  gcongr

theorem sum_meanStep (n k : ℕ) : ∑ j ∈ range k, meanStep n j =
    (k : ℝ) + Real.sqrt n * Real.sqrt k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, meanStep, Nat.cast_succ]; ring

theorem sum_meanStep_sq_bound (n : ℕ) : ∑ j ∈ range n, (meanStep n j)^2 ≤
    (1 + Real.sqrt n) * (2 * (n : ℝ)) := by
  have hmax (j : ℕ) : meanStep n j ≤ 1 + Real.sqrt n := by
    simpa [meanStep] using (meanStep_antitone n (Nat.zero_le j))
  calc
    _ ≤ ∑ j ∈ range n, (1 + Real.sqrt n) * meanStep n j := by
      apply sum_le_sum; intro j _
      rw [sq]; exact mul_le_mul_of_nonneg_right (hmax j) (by linarith [meanStep_ge_one n j])
    _ = _ := by rw [← mul_sum, sum_meanStep, Real.mul_self_sqrt (by positivity)]; ring

/-- The log of the instantaneous mean, and its primitive on normalized time. -/
def slopeLog (t : ℝ) := Real.log (1 + 1 / (2 * Real.sqrt t))
def primitive (t : ℝ) := t * slopeLog t + Real.sqrt t / 2 - Real.log (1 + 2 * Real.sqrt t) / 4
def intervalLog (a b : ℝ) := Real.log (1 + 1 / (Real.sqrt b + Real.sqrt a))

lemma slopeLog_nonneg (t : ℝ) : 0 ≤ slopeLog t := by
  apply Real.log_nonneg; exact le_add_of_nonneg_right (by positivity)

lemma slopeLog_antitone {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : slopeLog t ≤ slopeLog s := by
  unfold slopeLog
  apply Real.log_le_log (by positivity)
  gcongr

lemma slopeLog_bound {t : ℝ} (ht : 0 < t) : t * slopeLog t ≤ Real.sqrt t / 2 := by
  have h : slopeLog t ≤ 1 / (2 * Real.sqrt t) := by
    unfold slopeLog
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (2 * Real.sqrt t) by positivity)]
  calc
    _ ≤ t * (1 / (2 * Real.sqrt t)) := mul_le_mul_of_nonneg_left h ht.le
    _ = _ := by field_simp; nlinarith [Real.sq_sqrt ht.le]

lemma primitive_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ primitive t := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * Real.sqrt t by positivity)
  unfold primitive
  linarith [mul_nonneg ht.le (slopeLog_nonneg t)]

lemma primitive_le_sqrt {t : ℝ} (ht : 0 < t) : primitive t ≤ Real.sqrt t := by
  have h := Real.log_nonneg (show 1 ≤ 1 + 2 * Real.sqrt t by linarith [Real.sqrt_nonneg t])
  unfold primitive
  linarith [slopeLog_bound ht]

lemma hasDerivAt_primitive {t : ℝ} (ht : 0 < t) : HasDerivAt primitive (slopeLog t) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hA : 0 < 1 + 1 / (2 * Real.sqrt t) := by positivity
  have hB : 0 < 1 + 2 * Real.sqrt t := by positivity
  have hden : 2 * Real.sqrt t ≠ 0 := by positivity
  have hlog := (((hasDerivAt_const t (1 : ℝ)).div (hs.const_mul 2) hden).const_add 1).log hA.ne'
  have hlog2 := ((hs.const_mul 2).const_add 1).log hB.ne'
  unfold primitive slopeLog
  apply ((((hasDerivAt_id t).mul hlog).add (hs.div_const 2)).sub (hlog2.div_const 4)).congr_deriv
  simp only [Pi.div_apply, id_eq, zero_mul, one_mul, zero_sub]
  field_simp [hst.ne', hA.ne', hB.ne']
  nlinarith [Real.sq_sqrt ht.le]

lemma intervalLog_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    slopeLog b ≤ intervalLog a b ∧ intervalLog a b ≤ slopeLog a := by
  have hs := Real.sqrt_le_sqrt hab.le
  have hsa := Real.sqrt_pos.2 ha
  have hsb := Real.sqrt_pos.2 (ha.trans hab)
  unfold intervalLog slopeLog
  constructor <;> apply Real.log_le_log (by positivity) <;> apply add_le_add_right
  · exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  · exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)

lemma primitive_slope_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b-a)*slopeLog b ≤ primitive b - primitive a ∧
      primitive b - primitive a ≤ (b-a)*slopeLog a := by
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope primitive slopeLog hab
    (fun t ht => (hasDerivAt_primitive (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_primitive (ha.trans ht.1))
  have hl := slopeLog_antitone (ha.trans hc.1) hc.2.le
  have hu := slopeLog_antitone ha hc.1.le
  have hh := (eq_div_iff (sub_pos.2 hab).ne').1 h
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hl (sub_pos.2 hab).le]
  · nlinarith [mul_le_mul_of_nonneg_right hu (sub_pos.2 hab).le]

lemma interval_error {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    |(b-a)*intervalLog a b - (primitive b - primitive a)| ≤
      (b-a)*(slopeLog a - slopeLog b) := by
  have h := intervalLog_bounds ha hab
  have g := primitive_slope_bounds ha hab
  apply abs_le.2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h.1 (sub_pos.2 hab).le, g.2]
  · nlinarith [mul_le_mul_of_nonneg_left h.2 (sub_pos.2 hab).le, g.1]

def gridLog (h : ℝ) (m : ℕ) :=
  ∑ k ∈ range m, h * intervalLog ((k : ℝ)*h) (((k : ℝ)+1)*h)

lemma first_interval {h : ℝ} (hh : 0 < h) :
    |h * intervalLog 0 h - primitive h| ≤ Real.sqrt h := by
  have hs := Real.sqrt_pos.2 hh
  have hl : 0 ≤ intervalLog 0 h := by
    apply Real.log_nonneg; exact le_add_of_nonneg_right (by positivity)
  have hu : intervalLog 0 h ≤ 1 / Real.sqrt h := by
    simpa [intervalLog] using
      (Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / Real.sqrt h by positivity))
  have he : h * (1/Real.sqrt h) = Real.sqrt h := by
    field_simp; nlinarith [Real.sq_sqrt hh.le]
  apply abs_le.2
  constructor
  · linarith [mul_nonneg hh.le hl, primitive_le_sqrt hh]
  · linarith [mul_le_mul_of_nonneg_left hu hh.le, primitive_nonneg hh]

lemma grid_error_aux {h : ℝ} (hh : 0 < h) (m : ℕ) :
    |gridLog h (m+1) - primitive (((m:ℝ)+1)*h)| ≤
      Real.sqrt h + h*(slopeLog h - slopeLog (((m:ℝ)+1)*h)) := by
  induction m with
  | zero => simpa [gridLog] using first_interval hh
  | succ m ih =>
    let a : ℝ := ((m:ℝ)+1)*h
    let b : ℝ := (((m:ℝ)+1)+1)*h
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : b - a = h := by dsimp [a,b]; ring
    have hab : a < b := by linarith
    have e := interval_error ha hab
    rw [hb] at e
    have he : gridLog h (m+1+1) = gridLog h (m+1) + h * intervalLog a b := by
      unfold gridLog; rw [sum_range_succ]; simp [a,b]
    have ht := abs_add_le (gridLog h (m+1) - primitive a)
      (h*intervalLog a b - (primitive b - primitive a))
    have hre : gridLog h (m+1) - primitive a + (h*intervalLog a b - (primitive b - primitive a)) =
        gridLog h (m+1+1) - primitive b := by rw [he]; ring
    rw [hre] at ht
    change |gridLog h (m+1) - primitive a| ≤ Real.sqrt h + h*(slopeLog h - slopeLog a) at ih
    simp only [Nat.cast_succ]
    change |gridLog h (m+1+1) - primitive b| ≤ Real.sqrt h + h*(slopeLog h - slopeLog b)
    linarith [add_le_add ih e, ht]

lemma grid_error {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    |gridLog h n - primitive ((n:ℝ)*h)| ≤ (3/2 : ℝ)*Real.sqrt h := by
  cases n with
  | zero => omega
  | succ m =>
    have z := grid_error_aux hh m
    rw [Nat.cast_succ]
    nlinarith [slopeLog_bound hh, mul_nonneg hh.le (slopeLog_nonneg (((m:ℝ)+1)*h))]

lemma grid_mean {n : ℕ} (hn : 0 < n) (k : ℕ) :
    intervalLog ((k : ℝ) * (n:ℝ)⁻¹) (((k:ℝ)+1) * (n:ℝ)⁻¹) = Real.log (meanStep n k) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [intervalLog, meanStep_eq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv]
  rw [← add_mul]
  congr 2
  field_simp [hs.ne', (step_den_pos k).ne']

theorem log_sum_estimate {n : ℕ} (hn : 0 < n) :
    |(∑ j ∈ range n, Real.log (meanStep n j))/(n:ℝ) - primitive 1| ≤
      (3/2 : ℝ)*Real.sqrt (1/(n:ℝ)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he := grid_error (inv_pos.mpr hp) hn
  have rr : gridLog (n:ℝ)⁻¹ n = (∑ j ∈ range n, Real.log (meanStep n j))/(n:ℝ) := by
    unfold gridLog
    simp_rw [grid_mean hn]
    rw [← mul_sum]; ring
  simpa [rr, hp.ne', one_div] using he

def rateConstant := (1/2 : ℝ) - Real.log (3/2) + Real.log 3/4

theorem rateConstant_eq : rateConstant = 1 - primitive 1 := by
  norm_num [rateConstant, primitive, slopeLog]
  ring

theorem rateConstant_pos : 0 < rateConstant := by
  unfold rateConstant
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (3/2 : ℝ))
  have hp := Real.log_pos (by norm_num : 1 < (3:ℝ))
  linarith

def stepAction (n : ℕ) := ∑ j ∈ range n, (meanStep n j - 1 - Real.log (meanStep n j))
def stepVariance (n : ℕ) := ∑ j ∈ range n, (meanStep n j)^2
def stepRadius (n : ℕ) := Real.sqrt (2 * stepVariance n)

lemma stepAction_eq (n : ℕ) : stepAction n = n - ∑ j ∈ range n, Real.log (meanStep n j) := by
  unfold stepAction
  rw [sum_sub_distrib, sum_sub_distrib, sum_meanStep, Real.mul_self_sqrt (by positivity)]
  simp

theorem normalized_action_tendsto :
    Tendsto (fun n : ℕ => stepAction n/(n:ℝ)) atTop (𝓝 rateConstant) := by
  apply (tendsto_iff_dist_tendsto_zero).2
  have hs : Tendsto (fun n : ℕ => Real.sqrt (1/(n:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : Tendsto (fun n : ℕ => (3/2 : ℝ)*Real.sqrt (1/(n:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hs.const_mul (3/2 : ℝ)
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Real.dist_eq, stepAction_eq, sub_div, div_self hp, rateConstant_eq]
  convert log_sum_estimate hn using 1
  rw [← abs_neg]; congr 1; ring

theorem normalized_radius_tendsto :
    Tendsto (fun n : ℕ => stepRadius n/(n:ℝ)) atTop (𝓝 0) := by
  have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hs : Tendsto (fun n : ℕ => Real.sqrt (1/(n:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hinv
  have hbound : Tendsto (fun n : ℕ => Real.sqrt (4*(1/(n:ℝ)+Real.sqrt (1/(n:ℝ))))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero, mul_zero, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (4*(0+0))).comp ((hinv.add hs).const_mul 4)
  apply squeeze_zero' (Eventually.of_forall (fun n => div_nonneg (Real.sqrt_nonneg _) (by positivity))) _ hbound
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hp
  have hV := sum_meanStep_sq_bound n
  have hratio : (1 + Real.sqrt n) / (n:ℝ) = 1/(n:ℝ) + Real.sqrt (1/(n:ℝ)) := by
    rw [add_div, one_div, Real.sqrt_inv, Real.sqrt_div_self', one_div]
  have hpos : 0 ≤ 2 * stepVariance n := by unfold stepVariance; positivity
  calc
    _ = Real.sqrt (2 * stepVariance n / (n:ℝ)^2) := by rw [Real.sqrt_div hpos, Real.sqrt_sq hp.le]
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      rw [← hratio]
      calc
        _ ≤ 2*((1+Real.sqrt n)*(2*(n:ℝ)))/(n:ℝ)^2 := by gcongr; exact hV
        _ = _ := by field_simp; ring

end ExponentialBarrier

end

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology BigOperators

namespace ExponentialBarrier

theorem squareRootEvent_eq (n : ℕ) : OMA.S_mo_468731.barrierEvent n =
    pathEvent (fun i : Fin n => meanStep n i.val) := by
  have hs (k : Fin n) : ∑ i ∈ Iic k, meanStep n i.val =
      (k.val+1 : ℝ) + Real.sqrt n * Real.sqrt (k.val+1 : ℝ) := by
    have hm := sum_meanStep n (k.val+1)
    rw [Nat.range_succ_eq_Iic, ← Fin.map_valEmbedding_Iic k, sum_map] at hm
    simpa using hm
  ext x
  simp only [OMA.S_mo_468731.barrierEvent, pathEvent, drift, Set.mem_ofPred_eq,
    sum_sub_distrib, hs, sub_nonneg]

theorem finite_squareRoot_estimate {n : ℕ} (hn : 0 < n) :
    stepAction n ≤ -Real.log (OMA.S_mo_468731.barrierProbability n) ∧
    -Real.log (OMA.S_mo_468731.barrierProbability n) ≤ stepAction n + 2*stepRadius n + Real.log 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let r : Fin (k+1) → ℝ := fun i => meanStep (k+1) i.val
  have hr (i : Fin (k+1)) : 1 ≤ r i := meanStep_ge_one _ _
  have hanti : Antitone r := fun _ _ hab => meanStep_antitone _ hab
  have hv : (∑ i, (r i)^2) = stepVariance (k+1) := by
    exact Fin.sum_univ_eq_sum_range (fun j => (meanStep (k+1) j)^2) _
  have ha : action r = stepAction (k+1) := by
    exact Fin.sum_univ_eq_sum_range (fun j => meanStep (k+1) j - 1 - Real.log (meanStep (k+1) j)) _
  have hvpos : 0 < stepVariance (k+1) := by
    rw [← hv]
    exact sum_pos (fun i _ => sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (hr i))) univ_nonempty
  have rad : 0 < stepRadius (k+1) := Real.sqrt_pos.2 (by positivity)
  have sqrad : 2 * ∑ i, (r i)^2 ≤ stepRadius (k+1)^2 := by
    rw [hv, stepRadius, Real.sq_sqrt (by positivity)]
  have h := finite_barrier_of_variance r hr hanti (stepRadius (k+1)) rad sqrad
  simpa only [ha, OMA.S_mo_468731.barrierProbability, squareRootEvent_eq, Measure.real, r] using h

theorem exact_squareRoot_limit :
    Tendsto (fun n : ℕ ↦ Real.log (OMA.S_mo_468731.barrierProbability n) / (n : ℝ)) atTop
      (𝓝 (-(1/2 : ℝ) + Real.log (3/2) - Real.log 3/4)) := by
  have upper : Tendsto (fun n : ℕ => stepAction n/(n:ℝ) + 2*(stepRadius n/(n:ℝ)) + Real.log 2/(n:ℝ))
      atTop (𝓝 rateConstant) := by
    simpa only [mul_zero, add_zero] using (normalized_action_tendsto.add
      (normalized_radius_tendsto.const_mul 2)).add (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
  have lim : Tendsto (fun n : ℕ => -Real.log (OMA.S_mo_468731.barrierProbability n)/(n:ℝ))
      atTop (𝓝 rateConstant) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' normalized_action_tendsto upper
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_le_div_of_nonneg_right (finite_squareRoot_estimate hn).1 (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hh := div_le_div_of_nonneg_right (finite_squareRoot_estimate hn).2 (show 0 ≤ (n:ℝ) by positivity)
      convert hh using 1; ring
  have val : -rateConstant = -(1/2:ℝ) + Real.log (3/2) - Real.log 3/4 := by unfold rateConstant; ring
  simpa only [neg_div, neg_neg, val] using lim.neg

end ExponentialBarrier

theorem OMA.solution : type_of% @OMA.S_mo_468731.main :=
  ExponentialBarrier.exact_squareRoot_limit
