import OMAStatements.S_mo_397019
import Mathlib

open MeasureTheory ProbabilityTheory
open OMA.S_mo_397019

namespace OMA.X_mo_397019

theorem weight_prod {m : ℕ} (δ : ℝ) (S : Mask m) :
    weight δ S = ∏ i, (if i ∈ S then δ else 1 - δ) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, weight]
  congr 2
  · congr 1; ext i; simp
  · rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    congr 1
    have : Finset.filter (fun i => i ∈ S) Finset.univ = S := by ext i; simp
    rw [this]

theorem sum_sup {m : ℕ} (δ : ℝ) (C : Finset (Fin m)) :
    ∑ S : Mask m, (if C ⊆ S then weight δ S else 0) = δ ^ C.card := by
  classical
  have key := Finset.prod_add (fun _ : Fin m => δ)
    (fun i => if i ∈ C then (0 : ℝ) else 1 - δ) (Finset.univ : Finset (Fin m))
  rw [Finset.powerset_univ] at key
  have lhs : ∏ i : Fin m, (δ + if i ∈ C then (0 : ℝ) else 1 - δ) = δ ^ C.card := by
    have : ∀ i : Fin m, (δ + if i ∈ C then (0 : ℝ) else 1 - δ) = if i ∈ C then δ else 1 := by
      intro i; split_ifs <;> ring
    simp_rw [this]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [← lhs, key]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Finset.prod_const, weight]
  split_ifs with hC
  · congr 1
    rw [Finset.prod_congr rfl (g := fun _ => 1 - δ)]
    · rw [Finset.prod_const, Finset.card_univ_sdiff, Fintype.card_fin]
    · intro i hi
      have : i ∉ C := fun h => (Finset.mem_sdiff.mp hi).2 (hC h)
      rw [if_neg this]
  · rw [Finset.not_subset] at hC
    obtain ⟨i, hiC, hiS⟩ := hC
    rw [Finset.prod_eq_zero (i := i) (by simp [hiS]) (by simp [hiC]), mul_zero]

theorem weight_nonneg {m : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (S : Mask m) : 0 ≤ weight δ S := by
  unfold weight; have : 0 ≤ 1 - δ := by linarith
  positivity

theorem sum_weight {m : ℕ} (δ : ℝ) : ∑ S : Mask m, weight δ S = 1 := by
  have := sum_sup (m := m) δ ∅
  simpa using this

noncomputable def Bm (m : ℕ) (δ : ℝ) : Measure (Mask m) :=
  ∑ S : Mask m, ENNReal.ofReal (weight δ S) • Measure.dirac S

theorem Bm_single {m : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (S : Mask m) :
    Bm m δ {S} = ENNReal.ofReal (weight δ S) := by
  classical
  unfold Bm
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hT
    simp only [Measure.dirac_apply' _ (measurableSet_singleton S), Set.indicator,
      Set.mem_singleton_iff, hT, if_false, mul_zero]
  · simp

theorem Bm_prob {m : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : IsProbabilityMeasure (Bm m δ) := by
  constructor
  classical
  unfold Bm
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => weight_nonneg h0 h1 S), sum_weight]
  simp

/-- Fubini over the mask measure. -/
theorem integral_row {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : Measure (Mask m)) [IsProbabilityMeasure B] (P : Measure (Vec m)) [IsProbabilityMeasure P]
    (g : Row m → E) (hg : Integrable g (B.prod P)) :
    ∫ z, g z ∂(B.prod P) = ∑ S : Mask m, B.real {S} • ∫ x, g (S, x) ∂P := by
  rw [integral_prod g hg, integral_fintype]
  exact Integrable.of_finite


noncomputable def coef {m : ℕ} (δ : ℝ) (i j : Fin m) (S : Mask m) : ℝ :=
  if coords i j ⊆ S then (δ ^ (coords i j).card)⁻¹ else 0

theorem entry_eq {m : ℕ} (δ : ℝ) (z : Row m) (i j : Fin m) :
    entry δ z i j = coef δ i j z.1 * (z.2 i * z.2 j) := rfl

theorem sum_coef {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (i j : Fin m) :
    ∑ S : Mask m, weight δ S * coef δ i j S = 1 := by
  have : ∀ S : Mask m, weight δ S * coef δ i j S =
      (if coords i j ⊆ S then weight δ S else 0) * (δ ^ (coords i j).card)⁻¹ := by
    intro S; unfold coef; split_ifs <;> simp
  simp_rw [this]
  rw [← Finset.sum_mul, sum_sup]
  exact mul_inv_cancel₀ (pow_ne_zero _ hδ.ne')

theorem sum_coef2 {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (i j k l : Fin m) :
    ∑ S : Mask m, weight δ S * (coef δ i j S * coef δ k l S) =
      (δ ^ (coords i j ∩ coords k l).card)⁻¹ := by
  classical
  have : ∀ S : Mask m, weight δ S * (coef δ i j S * coef δ k l S) =
      (if coords i j ∪ coords k l ⊆ S then weight δ S else 0) *
        ((δ ^ (coords i j).card)⁻¹ * (δ ^ (coords k l).card)⁻¹) := by
    intro S; unfold coef
    by_cases h1 : coords i j ⊆ S <;> by_cases h2 : coords k l ⊆ S <;>
      simp [h1, h2, Finset.union_subset_iff]
  simp_rw [this]
  rw [← Finset.sum_mul, sum_sup]
  have hc := Finset.card_union_add_card_inter (coords i j) (coords k l)
  have hd : δ ≠ 0 := hδ.ne'
  rw [← inv_pow, ← inv_pow, ← inv_pow, ← pow_add, ← hc, pow_add, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hd, one_pow, one_mul]

theorem coef_meas {m : ℕ} (δ : ℝ) (i j : Fin m) : Measurable (coef (m := m) δ i j) :=
  measurable_of_countable _

theorem row_mean {m : ℕ} {δ : ℝ} (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P] (hB : ∀ S, B.real {S} = weight δ S)
    (c : Mask m → ℝ) (h : Vec m → ℝ) (hh : Integrable h P) :
    ∫ z, c z.1 * h z.2 ∂(B.prod P) = (∑ S, weight δ S * c S) * ∫ x, h x ∂P := by
  rw [integral_row B P _ ((Integrable.of_finite (f := c)).mul_prod hh)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [hB]
  show weight δ S • ∫ x, c S * h x ∂P = _
  rw [integral_const_mul, smul_eq_mul, mul_assoc]


theorem probe_est {m n : ℕ} (δ : ℝ) (H : Mat m) (r : Fin n → Row m) :
    probe H (estimate δ r) = ∑ t, probe H (entry δ (r t)) / n := by
  unfold probe estimate
  simp only [Finset.sum_div, mul_div_assoc', Finset.mul_sum]
  have h1 : ∀ i : Fin m, (∑ j : Fin m, ∑ t : Fin n, H i j * entry δ (r t) i j / (n : ℝ)) =
      ∑ t : Fin n, ∑ j : Fin m, H i j * entry δ (r t) i j / (n : ℝ) := fun i => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  exact Finset.sum_comm

theorem phase_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    phase (∑ t ∈ s, a t) = ∏ t ∈ s, phase (a t) := by
  unfold phase
  push_cast
  rw [Finset.sum_mul, Complex.exp_sum]

theorem meas_probe {m : ℕ} (δ : ℝ) (H : Mat m) (c : ℝ) :
    Measurable fun z : Row m => probe H (entry δ z) / c := by
  unfold probe
  apply Measurable.div_const
  refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))
  simp only [entry_eq]
  exact measurable_const.mul (((coef_meas δ i j).comp measurable_fst).mul
    (((measurable_pi_apply i).comp measurable_snd).mul ((measurable_pi_apply j).comp measurable_snd)))

theorem cont_phase : Continuous phase := by
  unfold phase
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

theorem norm_phase (s : ℝ) : ‖phase s‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp_ofReal_mul_I]

theorem charfun {m n : ℕ} (δ : ℝ) (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P] (hB : ∀ S, B.real {S} = weight δ S)
    (H : Mat m) :
    (∫ r, phase (probe H (estimate δ r)) ∂(Measure.pi fun _ : Fin n => B.prod P)) =
      (∑ S : Mask m, (weight δ S : ℂ) * ∫ x, phase (probe H (entry δ (S, x)) / (n : ℝ)) ∂P) ^ n := by
  have e1 : ∀ r : Fin n → Row m, phase (probe H (estimate δ r)) =
      ∏ t, phase (probe H (entry δ (r t)) / n) := by
    intro r; rw [probe_est, phase_sum]
  simp_rw [e1]
  rw [integral_fintype_prod_eq_prod (fun _ z => phase (probe H (entry δ z) / n)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hint : Integrable (fun z : Row m => phase (probe H (entry δ z) / n)) (B.prod P) := by
    refine Integrable.of_bound ((cont_phase.measurable.comp (meas_probe δ H n)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall (fun z => (norm_phase _).le))
  rw [integral_row B P _ hint]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [hB, Complex.real_smul]


theorem meas_entry {m : ℕ} (δ : ℝ) (i j : Fin m) : Measurable fun z : Row m => entry δ z i j := by
  simp only [entry_eq]
  exact ((coef_meas δ i j).comp measurable_fst).mul
    (((measurable_pi_apply i).comp measurable_snd).mul ((measurable_pi_apply j).comp measurable_snd))

theorem eval_int {m n : ℕ} (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P] (f : Row m → ℝ)
    (hf : AEStronglyMeasurable f (B.prod P)) (t : Fin n) :
    ∫ r, f (r t) ∂(Measure.pi fun _ : Fin n => B.prod P) = ∫ z, f z ∂(B.prod P) := by
  have hmp := measurePreserving_eval (fun _ : Fin n => B.prod P) t
  have hf' : AEStronglyMeasurable f
      ((Measure.pi fun _ : Fin n => B.prod P).map (Function.eval t)) := by rw [hmp.map_eq]; exact hf
  calc ∫ r, f (r t) ∂(Measure.pi fun _ : Fin n => B.prod P)
      = ∫ z, f z ∂((Measure.pi fun _ : Fin n => B.prod P).map (Function.eval t)) :=
        (integral_map (measurable_pi_apply t).aemeasurable hf').symm
    _ = ∫ z, f z ∂(B.prod P) := by rw [hmp.map_eq]

theorem eval_integrable {m n : ℕ} (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P] (f : Row m → ℝ)
    (hf : Integrable f (B.prod P)) (t : Fin n) :
    Integrable (fun r : Fin n → Row m => f (r t)) (Measure.pi fun _ : Fin n => B.prod P) :=
  ((measurePreserving_eval (fun _ : Fin n => B.prod P) t).integrable_comp hf.1).mpr hf

theorem entry_integrable {m : ℕ} (δ : ℝ) (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P] (i j : Fin m)
    (h : Integrable (fun x : Vec m => x i * x j) P) :
    Integrable (fun z : Row m => entry δ z i j) (B.prod P) :=
  (Integrable.of_finite (f := coef δ i j)).mul_prod h

theorem mean_part {m n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (B : Measure (Mask m))
    [IsProbabilityMeasure B] (P : Measure (Vec m)) [IsProbabilityMeasure P]
    (hB : ∀ S, B.real {S} = weight δ S) (i j : Fin m)
    (h : Integrable (fun x : Vec m => x i * x j) P) :
    (∫ r, estimate δ r i j ∂(Measure.pi fun _ : Fin n => B.prod P)) = ∫ x, x i * x j ∂P := by
  have hY := entry_integrable δ B P i j h
  unfold estimate
  rw [integral_div, integral_finsetSum _ (fun t _ => eval_integrable B P _ hY t)]
  simp_rw [eval_int B P _ hY.aestronglyMeasurable]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_div_cancel_left₀ _ hnr]
  simp only [entry_eq]
  rw [row_mean B P hB (coef δ i j) (fun x => x i * x j) h, sum_coef hδ, one_mul]


theorem entry_memLp {m : ℕ} (δ : ℝ) (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P] (i j : Fin m)
    (h : MemLp (fun x : Vec m => x i * x j) 2 P) :
    MemLp (fun z : Row m => entry δ z i j) 2 (B.prod P) := by
  set K : ℝ := ∑ S : Mask m, |coef δ i j S|
  have hK : ∀ S, |coef δ i j S| ≤ K := fun S =>
    Finset.single_le_sum (f := fun S => |coef δ i j S|) (fun _ _ => abs_nonneg _) (Finset.mem_univ S)
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hg : MemLp (fun z : Row m => K * (z.2 i * z.2 j)) 2 (B.prod P) :=
    (h.comp_measurePreserving measurePreserving_snd).const_mul K
  refine hg.of_le (meas_entry δ i j).aestronglyMeasurable (Filter.Eventually.of_forall (fun z => ?_))
  simp only [entry_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
  exact mul_le_mul_of_nonneg_right (hK z.1) (by positivity)

theorem cov_part {m n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (B : Measure (Mask m))
    [IsProbabilityMeasure B] (P : Measure (Vec m)) [IsProbabilityMeasure P]
    (hB : ∀ S, B.real {S} = weight δ S) (i j k l : Fin m)
    (h1 : MemLp (fun x : Vec m => x i * x j) 2 P) (h2 : MemLp (fun x : Vec m => x k * x l) 2 P) :
    covariance (fun r => estimate δ r i j) (fun r => estimate δ r k l)
        (Measure.pi fun _ : Fin n => B.prod P) =
      ((δ ^ (coords i j ∩ coords k l).card)⁻¹ * (∫ x, (x i * x j) * (x k * x l) ∂P) -
        (∫ x, x i * x j ∂P) * (∫ x, x k * x l ∂P)) / (n : ℝ) := by
  set Q := Measure.pi fun _ : Fin n => B.prod P
  set Y0 : Row m → ℝ := fun z => entry δ z i j
  set Z0 : Row m → ℝ := fun z => entry δ z k l
  have mY0 : MemLp Y0 2 (B.prod P) := entry_memLp δ B P i j h1
  have mZ0 : MemLp Z0 2 (B.prod P) := entry_memLp δ B P k l h2
  set Y : Fin n → (Fin n → Row m) → ℝ := fun t r => Y0 (r t)
  set Z : Fin n → (Fin n → Row m) → ℝ := fun t r => Z0 (r t)
  have mY : ∀ t, MemLp (Y t) 2 Q := fun t =>
    mY0.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => B.prod P) t)
  have mZ : ∀ t, MemLp (Z t) 2 Q := fun t =>
    mZ0.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => B.prod P) t)
  have eY : (fun r => estimate δ r i j) = fun r => (n : ℝ)⁻¹ * (∑ t, Y t) r := by
    funext r; simp only [estimate, Finset.sum_apply, Y, Y0]; rw [div_eq_inv_mul]
  have eZ : (fun r => estimate δ r k l) = fun r => (n : ℝ)⁻¹ * (∑ t, Z t) r := by
    funext r; simp only [estimate, Finset.sum_apply, Z, Z0]; rw [div_eq_inv_mul]
  have mSY : MemLp (∑ t, Y t) 2 Q := memLp_finsetSum' _ (fun t _ => mY t)
  have mSZ : MemLp (∑ t, Z t) 2 Q := memLp_finsetSum' _ (fun t _ => mZ t)
  have hind : iIndepFun (fun t (r : Fin n → Row m) => r t) Q :=
    iIndepFun_pi (X := fun _ (z : Row m) => z) (fun _ => aemeasurable_id)
  have hsingle : ∀ t, covariance (Y t) (Z t) Q = covariance Y0 Z0 (B.prod P) := by
    intro t
    have hmp := measurePreserving_eval (fun _ : Fin n => B.prod P) t
    rw [← hmp.map_eq, covariance_map]
    · rfl
    · rw [hmp.map_eq]; exact mY0.1
    · rw [hmp.map_eq]; exact mZ0.1
    · exact (measurable_pi_apply t).aemeasurable
  have hcross : ∀ t s, t ≠ s → covariance (Y t) (Z s) Q = 0 := by
    intro t s hts
    have := (hind.indepFun hts).comp (meas_entry δ i j) (meas_entry δ k l)
    exact this.covariance_eq_zero (mY t) (mZ s)
  rw [eY, eZ, covariance_const_mul_left, covariance_comm, covariance_const_mul_left,
    covariance_comm, covariance_sum_left mY mSZ]
  simp_rw [covariance_sum_right mZ (mY _)]
  have hsum : ∀ t, ∑ s, covariance (Y t) (Z s) Q = covariance Y0 Z0 (B.prod P) := by
    intro t
    rw [Finset.sum_eq_single t (fun s _ hst => hcross t s (Ne.symm hst)) (by simp), hsingle]
  simp_rw [hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [covariance_eq_sub mY0 mZ0]
  have eYZ : ∫ z, (Y0 * Z0) z ∂(B.prod P) =
      (δ ^ (coords i j ∩ coords k l).card)⁻¹ * ∫ x, (x i * x j) * (x k * x l) ∂P := by
    have : (Y0 * Z0) = fun z : Row m => (coef δ i j z.1 * coef δ k l z.1) *
        ((z.2 i * z.2 j) * (z.2 k * z.2 l)) := by
      funext z; simp only [Pi.mul_apply, Y0, Z0, entry_eq]; ring
    have hi : Integrable (fun x : Vec m => (x i * x j) * (x k * x l)) P := h1.integrable_mul h2
    rw [this, row_mean B P hB (fun S => coef δ i j S * coef δ k l S)
      (fun x => (x i * x j) * (x k * x l)) hi, sum_coef2 hδ]
  have eY0 : ∫ z, Y0 z ∂(B.prod P) = ∫ x, x i * x j ∂P := by
    simp only [Y0, entry_eq]
    rw [row_mean B P hB _ _ (h1.integrable (by norm_num)), sum_coef hδ, one_mul]
  have eZ0 : ∫ z, Z0 z ∂(B.prod P) = ∫ x, x k * x l ∂P := by
    simp only [Z0, entry_eq]
    rw [row_mean B P hB _ _ (h2.integrable (by norm_num)), sum_coef hδ, one_mul]
  rw [eYZ, eY0, eZ0]
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem gauss_int (v : NNReal) (a : ℝ) (ha : 0 ≤ a) :
    ∫ y, Real.exp (-a * y ^ 2) ∂(gaussianReal 0 v) = (Real.sqrt (1 + 2 * (v : ℝ) * a))⁻¹ := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var, integral_dirac]
    simp
  · rw [integral_gaussianReal_eq_integral_smul hv]
    have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
    have e : ∀ y : ℝ, gaussianPDFReal 0 v y • Real.exp (-a * y ^ 2) =
        (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(a + 1 / (2 * v)) * y ^ 2) := by
      intro y
      rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
      congr 2
      field_simp
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_gaussian]
    have hb : 0 < a + 1 / (2 * v) := by positivity
    have h1 : Real.pi / (a + 1 / (2 * v)) = (2 * Real.pi * v) / (1 + 2 * v * a) := by
      field_simp
      ring
    rw [h1, Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ 1 + 2 * v * a)]
    have hs : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp

theorem coef_jj {m : ℕ} (δ : ℝ) (j : Fin m) (S : Mask m) :
    coef δ j j S = if j ∈ S then δ⁻¹ else 0 := by
  unfold coef coords
  rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self j)]
  simp [Finset.singleton_subset_iff]

theorem lap_part {m n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (B : Measure (Mask m))
    [IsProbabilityMeasure B] (P : Measure (Vec m)) [IsProbabilityMeasure P]
    (hB : ∀ S, B.real {S} = weight δ S) (j : Fin m) (v : NNReal)
    (hP : P.map (fun x => x j) = gaussianReal 0 v) (t : ℝ) (ht : 0 ≤ t) :
    (∫ r, Real.exp (-t * estimate δ r j j) ∂(Measure.pi fun _ : Fin n => B.prod P)) =
      (1 - δ + δ * (Real.sqrt (1 + 2 * (v : ℝ) * t / (δ * n)))⁻¹) ^ n := by
  have e1 : ∀ r : Fin n → Row m, Real.exp (-t * estimate δ r j j) =
      ∏ s, Real.exp (-t * (entry δ (r s) j j / n)) := by
    intro r
    rw [← Real.exp_sum, ← Finset.mul_sum, ← Finset.sum_div]
    rfl
  simp_rw [e1]
  rw [integral_fintype_prod_eq_prod (fun _ z => Real.exp (-t * (entry δ z j j / n))),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hmeas : Measurable fun z : Row m => Real.exp (-t * (entry δ z j j / n)) :=
    Real.measurable_exp.comp (measurable_const.mul ((meas_entry δ j j).div_const _))
  have hbound : ∀ z : Row m, ‖Real.exp (-t * (entry δ z j j / n))‖ ≤ 1 := by
    intro z
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hc : 0 ≤ coef δ j j z.1 := by rw [coef_jj]; split_ifs <;> positivity
    have : 0 ≤ entry δ z j j := by rw [entry_eq]; exact mul_nonneg hc (mul_self_nonneg _)
    have : 0 ≤ t * (entry δ z j j / n) := by positivity
    linarith
  have hint : Integrable (fun z : Row m => Real.exp (-t * (entry δ z j j / n))) (B.prod P) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbound)
  rw [integral_row B P _ hint]
  set G := (Real.sqrt (1 + 2 * (v : ℝ) * t / (δ * n)))⁻¹
  have hS : ∀ S : Mask m, ∫ x, Real.exp (-t * (entry δ (S, x) j j / n)) ∂P =
      if j ∈ S then G else 1 := by
    intro S
    simp only [entry_eq, coef_jj]
    split_ifs with hj
    · have e2 : ∀ x : Vec m, Real.exp (-t * (δ⁻¹ * (x j * x j) / n)) =
          (fun y : ℝ => Real.exp (-(t / (δ * n)) * y ^ 2)) (x j) := by
        intro x; congr 1; field_simp
      simp_rw [e2]
      have hgm : AEStronglyMeasurable (fun y : ℝ => Real.exp (-(t / (δ * n)) * y ^ 2))
          (P.map (fun x => x j)) :=
        (Real.measurable_exp.comp (measurable_const.mul (measurable_id.pow_const 2))).aestronglyMeasurable
      rw [show (∫ x, Real.exp (-(t / (δ * n)) * x j ^ 2) ∂P) =
          ∫ y, Real.exp (-(t / (δ * n)) * y ^ 2) ∂(P.map (fun x => x j)) from
          (integral_map (μ := P) (φ := fun x : Vec m => x j)
            (f := fun y : ℝ => Real.exp (-(t / (δ * n)) * y ^ 2))
            (measurable_pi_apply j).aemeasurable hgm).symm]
      rw [hP, gauss_int v _ (by positivity)]
      congr 2
      field_simp
    · simp
  simp_rw [hS, hB]
  have hsplit : ∀ S : Mask m, weight δ S • (if j ∈ S then G else 1) =
      (if {j} ⊆ S then weight δ S else 0) * G + (weight δ S - if {j} ⊆ S then weight δ S else 0) := by
    intro S
    simp only [Finset.singleton_subset_iff, smul_eq_mul]
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, sum_sup, sum_weight]
  simp only [Finset.card_singleton, pow_one]
  ring

end OMA.X_mo_397019

open OMA.X_mo_397019 in
theorem OMA.solution : type_of% @OMA.S_mo_397019.main := by
  intro m n hn δ hδ hδ₁
  refine ⟨⟨Bm m δ, Bm_prob hδ.le hδ₁, fun S => ?_⟩, ?_⟩
  · rw [measureReal_def, Bm_single hδ.le hδ₁, ENNReal.toReal_ofReal (weight_nonneg hδ.le hδ₁ S)]
  · intro B _ P _ hB Q
    exact ⟨fun H => charfun δ B P hB H, fun i j h => mean_part hn hδ B P hB i j h,
      fun i j k l h1 h2 => cov_part hn hδ B P hB i j k l h1 h2,
      fun j v hP t ht => lap_part hδ hδ₁ B P hB j v hP t ht⟩
