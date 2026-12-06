import OMAStatements.S_mo_66845

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Interval

namespace OMA.S_mo_66845

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

theorem angleLength_pos : 0 < angleLength := by
  unfold angleLength
  positivity

theorem continuous_spin : Continuous spin := Complex.continuous_re.comp continuous_subtype_val

theorem continuous_weight : Continuous weight := by
  unfold weight
  exact continuous_const.add (continuous_spin.div_const _)

theorem abs_spin_le (z : Circle) : |spin z| ≤ 1 := by
  exact (Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)

theorem weight_pos (z : Circle) : 0 < weight z := by
  have h := (abs_le.mp (abs_spin_le z)).1
  unfold weight
  linarith

theorem exp_potential (x : Config) : Real.exp (potential x) = weight (x 0) :=
  Real.exp_log (weight_pos _)

private theorem oneHalf_le_weight (z : Circle) : 1 / 2 ≤ weight z := by
  have h := (abs_le.mp (abs_spin_le z)).1
  unfold weight
  linarith

private theorem log_sub_le (u v : ℝ) (hv : 1 / 2 ≤ v) (hvu : v ≤ u) :
    Real.log u - Real.log v ≤ 2 * (u - v) := by
  have hv' : 0 < v := by linarith
  have hu' : 0 < u := hv'.trans_le hvu
  rw [← Real.log_div hu'.ne' hv'.ne']
  calc
    Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu' hv')
    _ = (u - v) / v := by field_simp [hv'.ne']
    _ ≤ 2 * (u - v) := (div_le_iff₀ hv').mpr (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr hv)])

private theorem weightLog_lip (x y : Circle) :
    |Real.log (weight x) - Real.log (weight y)| ≤ dist x y := by
  have hspin (x y : Circle) : |spin x - spin y| ≤ dist x y := by
    rw [show spin x - spin y = ((x : ℂ) - (y : ℂ)).re by simp [spin] ]
    change |((x : ℂ) - (y : ℂ)).re| ≤ dist (x : ℂ) (y : ℂ)
    rw [dist_eq_norm]
    exact Complex.abs_re_le_norm _
  have hle (x y : Circle) (hxy : weight y ≤ weight x) :
      |Real.log (weight x) - Real.log (weight y)| ≤ dist x y := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (weight_pos y) hxy))]
    refine (log_sub_le _ _ (oneHalf_le_weight y) hxy).trans ?_
    have h := le_abs_self (spin x - spin y) |>.trans (hspin x y)
    unfold weight
    linarith
  rcases le_total (weight y) (weight x) with h | h
  · exact hle x y h
  · rw [abs_sub_comm, dist_comm]
    exact hle y x h

/-- Lipschitz for the usual countable product metric made from geometrically capped
coordinate distances. The chordal metric is used on each factor. -/
theorem potential_lipschitz :
    letI : MetricSpace Config := PiCountable.metricSpace
    LipschitzWith 2 potential := by
  let : MetricSpace Config := PiCountable.metricSpace
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h : dist (x 0) (y 0) ≤ 2 := by
    change dist (↑(x 0) : ℂ) (↑(y 0) : ℂ) ≤ _
    calc
      _ ≤ dist (↑(x 0) : ℂ) 0 + dist 0 (↑(y 0) : ℂ) := dist_triangle _ _ _
      _ = 2 := by
        rw [dist_zero_right, dist_zero_left, Circle.norm_coe, Circle.norm_coe]
        norm_num
  have h0 := PiCountable.min_dist_le_dist_pi x y 0
  have henc : Encodable.encode (0 : ℕ) = 0 := rfl
  rw [henc, pow_zero] at h0
  have hmin : dist (x 0) (y 0) ≤ 2 * min 1 (dist (x 0) (y 0)) := by
    rcases le_total 1 (dist (x 0) (y 0)) with hl | hl
    · simpa [min_eq_left hl] using h
    · rw [min_eq_right hl]
      linarith [dist_nonneg (α := Circle) (x := x 0) (y := y 0)]
  change |Real.log (weight (x 0)) - Real.log (weight (y 0))| ≤ 2 * dist x y
  exact (weightLog_lip _ _).trans (hmin.trans (mul_le_mul_of_nonneg_left h0 (by norm_num)))

theorem spin_exp (t : ℝ) : spin (Circle.exp t) = Real.cos t := by
  simp [spin, Complex.exp_re]

instance uniform_probability : IsProbabilityMeasure uniform := by
  constructor
  rw [uniform, Measure.smul_apply, Measure.map_apply Circle.exp.continuous.measurable MeasurableSet.univ]
  simp only [Set.preimage_univ, angles, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  exact ENNReal.inv_mul_cancel (by simpa using angleLength_pos) ENNReal.ofReal_ne_top

theorem integral_uniform (f : Circle → ℝ) (hf : Continuous f) :
    (∫ z, f z ∂uniform) = (∫ t in 0..angleLength, f (Circle.exp t)) / angleLength := by
  rw [uniform, integral_smul_measure, integral_map (by fun_prop) hf.aestronglyMeasurable]
  rw [intervalIntegral.integral_of_le angleLength_pos.le]
  simp [angles, ENNReal.toReal_inv, ENNReal.toReal_ofReal angleLength_pos.le, div_eq_inv_mul]

theorem uniform_spin : (∫ z, spin z ∂uniform) = 0 := by
  rw [integral_uniform spin continuous_spin]
  simp [spin_exp, angleLength, integral_cos]

theorem uniform_spin_sq : (∫ z, spin z ^ 2 ∂uniform) = 1 / 2 := by
  rw [integral_uniform (fun z => spin z ^ 2) (continuous_spin.pow 2)]
  have hcalc : (∫ t in 0..angleLength, Real.cos t ^ 2) = angleLength / 2 := by
    simp [angleLength, integral_cos_sq]
  simp only [spin_exp, hcalc]
  field_simp [angleLength_pos.ne']

theorem integral_tilted (f : Circle → ℝ) :
    (∫ z, f z ∂tilted) = ∫ z, weight z * f z ∂uniform := by
  rw [tilted, integral_withDensity_eq_integral_smul (continuous_weight.measurable.real_toNNReal)]
  congr 1
  funext z
  change (Real.toNNReal (weight z) : ℝ) * f z = weight z * f z
  rw [Real.coe_toNNReal _ (weight_pos z).le]

theorem uniform_weight : (∫ z, weight z ∂uniform) = 1 := by
  have hspin : Integrable spin uniform := continuous_spin.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  unfold weight
  rw [integral_add (integrable_const _) (hspin.div_const _), integral_div, uniform_spin]
  simp

instance tilted_probability : IsProbabilityMeasure tilted := by
  constructor
  have hf : Measurable (fun z => (Real.toNNReal (weight z) : ℝ≥0∞)) :=
    continuous_weight.measurable.real_toNNReal.coe_nnreal_ennreal
  rw [tilted, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h : (fun z => (Real.toNNReal (weight z) : ℝ≥0∞)) = fun z => ENNReal.ofReal (weight z) := rfl
  rw [h, ← ofReal_integral_eq_lintegral_ofReal
    (continuous_weight.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun z => (weight_pos z).le), uniform_weight]
  simp

theorem tilted_spin : (∫ z, spin z ∂tilted) = 1 / 4 := by
  rw [integral_tilted]
  have hspin : Integrable spin uniform := continuous_spin.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hsq : Integrable (fun z => spin z ^ 2) uniform := (continuous_spin.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h : (fun z => weight z * spin z) = fun z => spin z + spin z ^ 2 / 2 := by
    ext z
    unfold weight
    ring
  rw [h, integral_add hspin (hsq.div_const _), integral_div, uniform_spin, uniform_spin_sq]
  norm_num

end
end OMA.S_mo_66845


open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GibbsProductDraft

open OMA.S_mo_66845 (splice insertFirst)

noncomputable section

variable {X : Type*} [MeasurableSpace X]

abbrev Config (X : Type*) := ℕ → X

theorem measurable_splice (s : Finset ℕ) :
    Measurable (fun p : Config X × Config X => splice s p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i ∈ s
  · simpa [splice, h, Function.comp_def] using
      (measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : Config X × Config X → Config X))
  · simpa [splice, h, Function.comp_def] using
      (measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : Config X × Config X → Config X))

theorem splice_product (s : Finset ℕ) (a b : ℕ → Measure X)
    [∀ i, IsProbabilityMeasure (a i)] [∀ i, IsProbabilityMeasure (b i)] :
    ((Measure.infinitePi a).prod (Measure.infinitePi b)).map
        (fun p => splice s p.1 p.2) =
      Measure.infinitePi (fun i => if i ∈ s then a i else b i) := by
  classical
  let (i : ℕ) : IsProbabilityMeasure (if i ∈ s then a i else b i) := by
    split_ifs <;> infer_instance
  apply Measure.eq_infinitePi
  intro t v hv
  have hpre : (fun p : Config X × Config X => splice s p.1 p.2) ⁻¹' Set.pi (↑t) v =
      (Set.pi (↑(t ∩ s)) v) ×ˢ (Set.pi (↑(t \ s)) v) := by
    ext p
    change (∀ i ∈ t, splice s p.1 p.2 i ∈ v i) ↔
      ((∀ i ∈ t ∩ s, p.1 i ∈ v i) ∧ (∀ i ∈ t \ s, p.2 i ∈ v i))
    constructor
    · intro h
      constructor
      · intro i hi
        obtain ⟨hit, his⟩ := Finset.mem_inter.mp hi
        simpa [splice, his] using h i hit
      · intro i hi
        obtain ⟨hit, his⟩ := Finset.mem_sdiff.mp hi
        simpa [splice, his] using h i hit
    · rintro ⟨hleft, hright⟩ i hi
      by_cases his : i ∈ s
      · simpa [splice, his] using hleft i (Finset.mem_inter.mpr ⟨hi, his⟩)
      · simpa [splice, his] using hright i (Finset.mem_sdiff.mpr ⟨hi, his⟩)
  rw [Measure.map_apply (measurable_splice s) (.pi (Finset.countable_toSet _) fun i _ => hv i),
    hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => hv i),
    Measure.infinitePi_pi _ (fun i _ => hv i)]
  rw [← Finset.prod_filter_mul_prod_filter_not t (fun i => i ∈ s)]
  congr 1
  · rw [← Finset.filter_mem_eq_inter]
    exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
  · rw [← Finset.filter_notMem_eq_sdiff]
    exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]

def resample (a : ℕ → Measure X) (s : Finset ℕ) (ν : Measure (Config X)) : Measure (Config X) :=
  ((Measure.infinitePi a).prod ν).map (fun p => splice s p.1 p.2)

/-- The product distribution is fixed by every finite-region Gibbs update. -/
theorem resample_infinitePi (a : ℕ → Measure X) [∀ i, IsProbabilityMeasure (a i)] (s : Finset ℕ) :
    resample a s (Measure.infinitePi a) = Measure.infinitePi a := by
  rw [resample, splice_product]
  simp

/-- The finite-region Gibbs updates determine the entire countable product distribution. -/
theorem eq_product_of_resample (a : ℕ → Measure X) [∀ i, IsProbabilityMeasure (a i)]
    (ν : Measure (Config X)) [IsProbabilityMeasure ν]
    (h : ∀ s, resample a s ν = ν) : ν = Measure.infinitePi a := by
  classical
  apply Measure.eq_infinitePi a
  intro s t ht
  have hpre : (fun p : Config X × Config X => splice s p.1 p.2) ⁻¹' Set.pi (↑s) t =
      Set.pi (↑s) t ×ˢ Set.univ := by
    ext p
    change (∀ i ∈ s, splice s p.1 p.2 i ∈ t i) ↔
      ((∀ i ∈ s, p.1 i ∈ t i) ∧ p.2 ∈ Set.univ)
    simp only [Set.mem_univ, and_true]
    exact forall_congr' fun i => imp_congr_right fun hi => by simp [splice, hi]
  rw [← h s, resample, Measure.map_apply (measurable_splice s)
    (.pi (Finset.countable_toSet _) fun i _ => ht i), hpre, Measure.prod_prod,
    measure_univ, mul_one, Measure.infinitePi_pi _ (fun i _ => ht i)]

instance insertFirst_probability (a : Measure X) (b : ℕ → Measure X)
    [IsProbabilityMeasure a] [∀ i, IsProbabilityMeasure (b i)] (i : ℕ) :
    IsProbabilityMeasure (insertFirst a b i) := by
  cases i with
  | zero => change IsProbabilityMeasure a; infer_instance
  | succ i => change IsProbabilityMeasure (b i); infer_instance

theorem measurable_insertFirst : Measurable (fun p : X × Config X => insertFirst p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

/-- The dual of the normalized Ruelle operator with a one-site density inserts a fresh spin. -/
def ruelleDual (a : Measure X) (ν : Measure (Config X)) : Measure (Config X) :=
  (a.prod ν).map (fun p => insertFirst p.1 p.2)

theorem eval_ruelleDual_zero (a : Measure X) (ν : Measure (Config X))
    [IsProbabilityMeasure ν] [SigmaFinite a] : (ruelleDual a ν).map (fun x => x 0) = a := by
  rw [ruelleDual, Measure.map_map (measurable_pi_apply _) measurable_insertFirst]
  simpa [Function.comp_def, insertFirst] using (Measure.map_fst_prod (μ := a) (ν := ν))

theorem eval_ruelleDual_succ (a : Measure X) (ν : Measure (Config X))
    [IsProbabilityMeasure a] [SigmaFinite ν] (n : ℕ) :
    (ruelleDual a ν).map (fun x => x (n + 1)) = ν.map (fun x => x n) := by
  rw [ruelleDual, Measure.map_map (measurable_pi_apply _) measurable_insertFirst]
  change (a.prod ν).map ((fun x : Config X => x n) ∘ Prod.snd) = _
  rw [← Measure.map_map (measurable_pi_apply _) measurable_snd, Measure.map_snd_prod]
  simp

theorem eval_ruelleFixed (a : Measure X) (ν : Measure (Config X))
    [IsProbabilityMeasure a] [IsProbabilityMeasure ν] (h : ruelleDual a ν = ν) (n : ℕ) :
    ν.map (fun x => x n) = a := by
  induction n with
  | zero => rw [← h, eval_ruelleDual_zero]
  | succ n ih => simpa only [h] using (eval_ruelleDual_succ a ν n).trans ih

/-- The law of a product sequence with an independent letter prepended. -/
theorem ruelleDual_infinitePi (a : Measure X) (b : ℕ → Measure X)
    [IsProbabilityMeasure a] [∀ i, IsProbabilityMeasure (b i)] :
    ruelleDual a (Measure.infinitePi b) = Measure.infinitePi (insertFirst a b) := by
  classical
  apply Measure.eq_infinitePi
  intro s v hv
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  let s' := s.preimage Nat.succ Nat.succ_injective.injOn
  let u := if 0 ∈ s then v 0 else Set.univ
  have hprev (i : ℕ) : i ∈ s' ↔ Nat.succ i ∈ s := Finset.mem_preimage
  have hsets : s'.map e = s.erase 0 := by
    ext i
    cases i with
    | zero => simp [s', e]
    | succ i =>
      rw [Finset.mem_map, Finset.mem_erase]
      constructor
      · rintro ⟨j, hj, hji⟩
        have : j = i := Nat.succ.inj hji
        subst j
        exact ⟨Nat.succ_ne_zero _, (hprev i).mp hj⟩
      · rintro ⟨_, hi⟩
        exact ⟨i, (hprev i).mpr hi, rfl⟩
  have hpre : (fun p : X × Config X => insertFirst p.1 p.2) ⁻¹' Set.pi (↑s) v =
      u ×ˢ Set.pi (↑s') (fun i => v (i + 1)) := by
    ext p
    change (∀ i ∈ s, insertFirst p.1 p.2 i ∈ v i) ↔
      (p.1 ∈ u ∧ ∀ i ∈ s', p.2 i ∈ v (i + 1))
    constructor
    · intro h
      refine ⟨?_, fun i hi => h (i + 1) ((hprev i).mp hi)⟩
      by_cases h0 : 0 ∈ s
      · simpa [u, h0, insertFirst] using h 0 h0
      · simp [u, h0]
    · rintro ⟨hl, hr⟩ i hi
      cases i with
      | zero => simpa [u, hi, insertFirst] using hl
      | succ i => exact hr i ((hprev i).mpr hi)
  rw [ruelleDual, Measure.map_apply measurable_insertFirst
    (.pi (Finset.countable_toSet _) fun i _ => hv i), hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ => hv (i + 1))]
  have hprod : (∏ i ∈ s', b i (v (i + 1))) = ∏ i ∈ s.erase 0, insertFirst a b i (v i) := by
    rw [← hsets, Finset.prod_map]
    rfl
  rw [hprod]
  by_cases h0 : 0 ∈ s
  · simp only [u, h0, if_true]
    exact Finset.mul_prod_erase s (fun i => insertFirst a b i (v i)) h0
  · simp [u, h0]

end
end GibbsProductDraft


namespace OMA.S_mo_66845

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

open GibbsProductDraft

instance : IsProbabilityMeasure angularProduct := by unfold angularProduct; infer_instance
instance : IsProbabilityMeasure target := by unfold target; infer_instance
instance (i : ℕ) : IsProbabilityMeasure (cutMarginal i) := by unfold cutMarginal; infer_instance
instance : IsProbabilityMeasure cutLaw := by unfold cutLaw; infer_instance

private theorem tilted_def : tilted = uniform.withDensity (fun z => ENNReal.ofReal (weight z)) := rfl

private theorem measurable_density : Measurable (fun z => ENNReal.ofReal (weight z)) :=
  continuous_weight.measurable.ennreal_ofReal

private theorem product_tilt : angularProduct.withDensity (fun y => ENNReal.ofReal (weight (y 0))) = cutLaw := by
  have hprod : ruelleDual uniform angularProduct = angularProduct := by
    rw [angularProduct, ruelleDual_infinitePi]
    congr 1
    funext i
    cases i <;> rfl
  have hcut : ruelleDual tilted angularProduct = cutLaw := ruelleDual_infinitePi _ _
  rw [← hcut]
  nth_rewrite 1 [← hprod]
  -- The density on configurations is obtained by transporting the density of the first letter.
  unfold ruelleDual
  rw [tilted_def, prod_withDensity_left measurable_density]
  ext E hE
  have hd : Measurable (fun y : Config => ENNReal.ofReal (weight (y 0))) :=
    measurable_density.comp (measurable_pi_apply 0)
  rw [withDensity_apply _ hE, Measure.map_apply measurable_insertFirst hE,
    withDensity_apply _ (measurable_insertFirst hE),
    setLIntegral_map hE hd measurable_insertFirst]
  rfl

private theorem measurable_splice_left (s : Finset ℕ) (x : Config) :
    Measurable (fun y => splice s y x) :=
  (measurable_splice s).comp (measurable_id.prodMk measurable_const)

private theorem cut_ignored_first (s : Finset ℕ) (h : 0 ∉ s) (x : Config) :
    angularProduct.map (fun y => splice s y x) = cutLaw.map (fun y => splice s y x) := by
  have hm := measurable_splice_left s x
  have hprod : ruelleDual uniform angularProduct = angularProduct := by
    rw [angularProduct, ruelleDual_infinitePi]
    congr 1
    funext i
    cases i <;> rfl
  have hcut : ruelleDual tilted angularProduct = cutLaw := ruelleDual_infinitePi _ _
  nth_rewrite 1 [← hprod]
  rw [← hcut]
  unfold ruelleDual
  rw [Measure.map_map hm measurable_insertFirst, Measure.map_map hm measurable_insertFirst]
  let F : Config → Config := fun z => splice s (insertFirst 1 z) x
  have hF : Measurable F := hm.comp (measurable_insertFirst.comp (measurable_const.prodMk measurable_id))
  have hc : (fun y => splice s y x) ∘ (fun p : Circle × Config => insertFirst p.1 p.2) =
      F ∘ Prod.snd := by
    funext p i
    cases i with
    | zero => simp [F, splice, h]
    | succ i => simp [F, splice, insertFirst]
  rw [hc, ← Measure.map_map hF measurable_snd, ← Measure.map_map hF measurable_snd]
  simp only [Measure.map_snd_prod, measure_univ, one_smul]

theorem gibbsKernel_eq (n : ℕ) (hn : 0 < n) (frozen : Config) (s : Finset ℕ) (x : Config) :
    gibbsKernel n frozen s x = cutLaw.map (fun y => splice s y x) := by
  have hn' : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  by_cases h : 0 ∈ s
  · have hnd : ¬ Disjoint s (Finset.range n) := fun hd => Finset.disjoint_left.mp hd h hn'
    have he : gibbsSample n frozen s x = cutLaw := by
      unfold gibbsSample
      convert product_tilt using 2
      ext y
      simp [energy, hnd, potential, replacedTail, splice, hn', h, weight_pos,
        Real.exp_log]
    simp [gibbsKernel, he]
  · have he : gibbsSample n frozen s x =
        ENNReal.ofReal (Real.exp (-energy n frozen s x)) • angularProduct := by
      unfold gibbsSample
      rw [← withDensity_const]
      congr 1
      funext y
      simp [energy, potential, replacedTail, splice, hn', h]
    have hc : ENNReal.ofReal (Real.exp (-energy n frozen s x)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    simpa [gibbsKernel, he, Measure.map_smul, smul_smul,
      ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top] using cut_ignored_first s h x

theorem gibbsLaw_iff (n : ℕ) (hn : 0 < n) (frozen : Config) (ν : Measure Config) [IsProbabilityMeasure ν] :
    GibbsLaw n frozen ν ↔ ν = cutLaw := by
  have hk (s : Finset ℕ) (E : Set Config) (hE : MeasurableSet E) :
      (∫⁻ x, gibbsKernel n frozen s x E ∂ν) = resample cutMarginal s ν E := by
    rw [resample, Measure.map_apply (measurable_splice s) hE,
      Measure.prod_apply_symm ((measurable_splice s) hE)]
    apply lintegral_congr
    intro x
    rw [gibbsKernel_eq _ hn, Measure.map_apply (measurable_splice_left s x) hE]
    rfl
  constructor
  · intro h
    apply eq_product_of_resample cutMarginal ν
    intro s
    ext E hE
    rw [← hk s E hE, h s E hE]
  · rintro rfl s E hE
    rw [hk s E hE]
    exact congrArg (fun η : Measure Config => η E) (resample_infinitePi cutMarginal s)

theorem ruelleLaw_iff_fixed (ν : Measure Config) [IsProbabilityMeasure ν] :
    RuelleLaw ν ↔ ruelleDual tilted ν = ν := by
  have hk (E : Set Config) (hE : MeasurableSet E) :
      (∫⁻ x, ruelle (E.indicator fun _ => 1) x ∂ν) = ruelleDual tilted ν E := by
    rw [ruelleDual, Measure.map_apply measurable_insertFirst hE,
      Measure.prod_apply_symm (measurable_insertFirst hE)]
    apply lintegral_congr
    intro x
    have hu : Measurable (fun z : Circle => insertFirst z x) :=
      measurable_insertFirst.comp (measurable_id.prodMk measurable_const)
    have hm : Measurable (fun z : Circle => (E.indicator fun _ => (1 : ℝ≥0∞)) (insertFirst z x)) :=
      (measurable_const.indicator hE).comp hu
    unfold ruelle
    simp_rw [exp_potential]
    change (∫⁻ z, ENNReal.ofReal (weight z) * (E.indicator (fun _ => (1 : ℝ≥0∞))) (insertFirst z x) ∂uniform) = _
    calc
      _ = ∫⁻ z, (E.indicator fun _ => (1 : ℝ≥0∞)) (insertFirst z x) ∂tilted :=
        (lintegral_withDensity_eq_lintegral_mul uniform measurable_density hm).symm
      _ = _ := by
        change (∫⁻ z, (E.indicator fun _ => (1 : ℝ≥0∞)) (insertFirst z x) ∂tilted) =
          tilted ((fun z => insertFirst z x) ⁻¹' E)
        rw [← lintegral_indicator_one (hu hE)]
        apply lintegral_congr
        intro z
        by_cases hz : insertFirst z x ∈ E <;> simp [hz]
  constructor
  · intro h
    ext E hE
    rw [← hk E hE, h E hE]
  · intro h E hE
    rw [hk E hE, h]

theorem ruelle_target : RuelleLaw target := by
  apply (ruelleLaw_iff_fixed target).mpr
  rw [target, ruelleDual_infinitePi]
  congr 1
  funext i
  cases i <;> rfl

def secondSpin : C(Config, ℝ) := ⟨fun x => spin (x 1), continuous_spin.comp (continuous_apply 1)⟩

theorem cut_moment : (∫ x, secondSpin x ∂cutLaw) = 0 := by
  have hm := integral_map (μ := cutLaw) ((measurable_pi_apply 1).aemeasurable)
    (f := spin) continuous_spin.aestronglyMeasurable
  change (∫ x, spin (x 1) ∂cutLaw) = 0
  rw [← hm, cutLaw, Measure.infinitePi_map_eval]
  exact uniform_spin

theorem target_moment : (∫ x, secondSpin x ∂target) = 1 / 4 := by
  have hm := integral_map (μ := target) ((measurable_pi_apply 1).aemeasurable)
    (f := spin) continuous_spin.aestronglyMeasurable
  change (∫ x, spin (x 1) ∂target) = 1 / 4
  rw [← hm, target, Measure.infinitePi_map_eval]
  exact tilted_spin

/-- For this potential the proposed truncated laws are unique and fail to converge weakly
to a Gibbs measure for its Ruelle transfer operator, for every choice of frozen tail. -/
theorem truncation_counterexample (frozen : Config) :
    RuelleLaw target ∧
    (∀ n : ℕ, GibbsLaw (n + 1) frozen cutLaw) ∧
    ¬ (∀ f : C(Config, ℝ), Tendsto (fun _ : ℕ => ∫ x, f x ∂cutLaw) atTop (𝓝 (∫ x, f x ∂target))) := by
  refine ⟨ruelle_target, fun n => (gibbsLaw_iff _ (Nat.succ_pos n) frozen cutLaw).mpr rfl, ?_⟩
  intro h
  have htest := h secondSpin
  rw [cut_moment, target_moment] at htest
  have heq := tendsto_nhds_unique tendsto_const_nhds htest
  norm_num at heq

end
end OMA.S_mo_66845


open OMA.S_mo_66845

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_66845.main := by
  refine ⟨potential_lipschitz, inferInstance, ruelle_target, ?_⟩
  intro frozen
  obtain ⟨_, hcut, hnon⟩ := truncation_counterexample frozen
  refine ⟨inferInstance, hcut, ?_⟩
  intro ν hprob hlaw hweak
  have heq (n : ℕ) : ν n = cutLaw := by
    let : IsProbabilityMeasure (ν n) := hprob n
    exact (gibbsLaw_iff _ (Nat.succ_pos n) frozen (ν n)).mp (hlaw n)
  apply hnon
  intro f
  simpa only [heq] using hweak f

end
