import OMAStatements.S_mo_65867

open OMA.S_mo_65867 MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal

namespace Counter65867
universe u

abbrev D := WithTopology (ℕ ⊕ ULift.{u} ℝ) (⊥ : TopologicalSpace (ℕ ⊕ ULift.{u} ℝ))
instance : DiscreteTopology D.{u} := ⟨rfl⟩
abbrev X := OnePoint D.{u}
abbrev K := OnePoint ℕ
instance : MeasurableSpace K := borel K
instance : BorelSpace K := ⟨rfl⟩

lemma nonmetric : ¬ MetrizableSpace X.{u} := by
  intro h
  have : SecondCountableTopology D.{u} :=
    (OnePoint.isOpenEmbedding_coe (X := D.{u})).isEmbedding.secondCountableTopology
  have : Countable D.{u} := (separableSpace_iff_countable (α := D.{u})).mp inferInstance
  have hi : Function.Injective (fun r : ℝ => (WithTopology.toTopology ⊥ (Sum.inr (ULift.up r)) : D.{u})) :=
    fun _ _ h => congrArg ULift.down (Sum.inr.inj (WithTopology.toTopology_injective _ h))
  exact not_countable hi.countable

noncomputable def x (n : ℕ) : X.{u} := OnePoint.some (WithTopology.toTopology (⊥ : TopologicalSpace (ℕ ⊕ ULift.{u} ℝ)) (Sum.inl n))

lemma x_inj : Function.Injective (x : ℕ → X.{u}) := fun _ _ h =>
  Sum.inl.inj (WithTopology.toTopology_injective _ (OnePoint.coe_injective h))

noncomputable def d {Y : Type*} [TopologicalSpace Y] (y : Y) : MeasureDual Y :=
  StrongDual.toWeakDual (ContinuousMap.evalCLM ℝ y)

@[simp] lemma d_apply {Y : Type*} [TopologicalSpace Y] (y : Y) (f : C(Y, ℝ)) : d y f = f y := rfl

lemma d_prob {Y : Type*} [TopologicalSpace Y] (y : Y) : d y ∈ probabilitySet Y :=
  ⟨rfl, fun _ hf => hf y⟩

lemma d_cont {Y : Type*} [TopologicalSpace Y] : Continuous (d : Y → MeasureDual Y) :=
  WeakDual.continuous_of_continuous_eval (fun f => f.continuous)

noncomputable def vseq (n : ℕ) : ℝ := (1/2)^n
noncomputable def w (n : ℕ) : ℝ := (1/4)^n
lemma v_pos (n : ℕ) : 0 < vseq n := pow_pos (by norm_num) _
lemma w_pos (n : ℕ) : 0 < w n := pow_pos (by norm_num) _
lemma w_le (n : ℕ) : w n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma w_eq (n : ℕ) : w n = vseq n * vseq n := by
  unfold w vseq
  rw [← mul_pow]
  norm_num
lemma v_tend : Tendsto vseq atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma w_tend : Tendsto w atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

noncomputable def kernel : K → MeasureDual X.{u} := OnePoint.rec (d OnePoint.infty)
  (fun n => w n • d (x n) + (1 - w n) • d OnePoint.infty)

@[simp] lemma kernel_inf : kernel.{u} OnePoint.infty = d OnePoint.infty := rfl

lemma kernel_norm (z : K) (f : C(X.{u}, ℝ)) : ‖kernel z f‖ ≤ ‖f‖ := by
  cases z with
  | none => exact ContinuousMap.norm_coe_le_norm f _
  | some n =>
    change ‖w n * f (x n) + (1 - w n) * f OnePoint.infty‖ ≤ ‖f‖
    calc
      _ ≤ ‖w n * f (x n)‖ + ‖(1 - w n) * f OnePoint.infty‖ := norm_add_le ..
      _ ≤ w n * ‖f‖ + (1 - w n) * ‖f‖ := by
        simp only [norm_mul, Real.norm_of_nonneg (w_pos n).le, Real.norm_of_nonneg (sub_nonneg.mpr (w_le n))]
        exact add_le_add (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _) (w_pos n).le)
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _) (sub_nonneg.mpr (w_le n)))
      _ = _ := by ring

lemma kernel_prob (z : K) : kernel.{u} z ∈ probabilitySet X.{u} := by
  cases z with
  | none => exact d_prob _
  | some n =>
    constructor
    · change w n * 1 + (1 - w n) * 1 = 1
      ring
    · intro f hf
      change 0 ≤ w n * f (x n) + (1 - w n) * f OnePoint.infty
      exact add_nonneg (mul_nonneg (w_pos n).le (hf _)) (mul_nonneg (sub_nonneg.mpr (w_le n)) (hf _))

lemma kernel_cont : Continuous (kernel : K → MeasureDual X.{u}) := by
  apply WeakDual.continuous_of_continuous_eval
  intro f
  apply (OnePoint.continuous_iff_from_nat _).2
  change Tendsto (fun n => w n * f (x n) + (1 - w n) * f OnePoint.infty) atTop (𝓝 (f OnePoint.infty))
  have hz : Tendsto (fun n => w n * f (x n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => w n * ‖f‖)
    · intro n
      rw [norm_mul, Real.norm_of_nonneg (w_pos n).le]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _) (w_pos n).le
    · simpa using w_tend.mul_const ‖f‖
  have h₁ : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using hz.add ((h₁.sub w_tend).mul_const (f OnePoint.infty))

lemma intC (m : Measure K) [IsFiniteMeasure m] {f : K → ℝ} (hf : Continuous f) : Integrable f m :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

noncomputable def A (m : Measure K) [IsFiniteMeasure m] : MeasureDual X.{u} :=
  StrongDual.toWeakDual (LinearMap.mkContinuous
    { toFun := fun f => ∫ z, kernel z f ∂m
      map_add' := fun f g => by
        simp only [map_add]
        exact integral_add (intC m ((WeakDual.eval_continuous f).comp kernel_cont))
          (intC m ((WeakDual.eval_continuous g).comp kernel_cont))
      map_smul' := fun a f => by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul a _ }
    ((m Set.univ).toReal) (fun f => by
      change ‖∫ z, kernel z f ∂m‖ ≤ _
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ (fun z => kernel_norm z f))))

lemma A_apply (m : Measure K) [IsFiniteMeasure m] (f : C(X.{u}, ℝ)) :
    A m f = ∫ z, kernel z f ∂m := rfl

lemma A_dirac (z : K) : A.{u} (Measure.dirac z) = kernel z := by
  apply DFunLike.ext
  intro f
  rw [A_apply, integral_dirac]

lemma A_prob (m : Measure K) [IsProbabilityMeasure m] : A.{u} m ∈ probabilitySet X.{u} := by
  constructor
  · change (∫ z, kernel z (ContinuousMap.const X 1) ∂m) = 1
    simp only [funext (fun z => (kernel_prob z).1), integral_const, probReal_univ, one_smul]
  · intro f hf
    exact integral_nonneg (fun z => (kernel_prob z).2 f hf)

lemma A_cont : Continuous (fun m : ProbabilityMeasure K => A.{u} (m : Measure K)) := by
  apply WeakDual.continuous_of_continuous_eval
  intro f
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun z => kernel z f, (WeakDual.eval_continuous f).comp kernel_cont⟩ : C(K, ℝ))

noncomputable def test (n : ℕ) : C(X.{u}, ℝ) :=
  ⟨({x n} : Set X.{u}).indicator (fun _ => 1),
    (show IsClopen ({x n} : Set X.{u}) from ⟨isClosed_singleton, by
      unfold x
      rw [← image_singleton]
      exact OnePoint.isOpenMap_coe _ (isOpen_discrete _)⟩).continuous_indicator continuous_const⟩

lemma test_apply (n : ℕ) (y : X.{u}) : (test n) y = ({x n} : Set X.{u}).indicator (fun _ => (1 : ℝ)) y := rfl

lemma kernel_test (n : ℕ) : (fun z : K => kernel.{u} z (test n)) =
    ({OnePoint.some n} : Set K).indicator (fun _ => w n) := by
  classical
  funext z
  have hx : (OnePoint.infty : X.{u}) ≠ x n := OnePoint.infty_ne_coe _
  have hzero : (test n) (OnePoint.infty : X.{u}) = 0 := by
    rw [test_apply, indicator_of_notMem (by simpa using hx)]
  refine OnePoint.rec ?_ (fun j => ?_) z
  · rw [kernel_inf, d_apply, hzero, indicator_of_notMem (by simp)]
  · change w j * (test n) (x j) + (1 - w j) * (test n) OnePoint.infty = _
    rw [hzero, mul_zero, add_zero, test_apply]
    by_cases h : j = n
    · subst j
      rw [indicator_of_mem (mem_singleton _), mul_one, indicator_of_mem (mem_singleton _)]
    · have hxj : (x j : X.{u}) ∉ ({x n} : Set X.{u}) := by simpa using x_inj.{u}.ne h
      rw [indicator_of_notMem hxj, mul_zero, indicator_of_notMem (by simpa using h)]

lemma A_test (m : Measure K) [IsFiniteMeasure m] (n : ℕ) :
    A.{u} m (test n) = (m {OnePoint.some n}).toReal * w n := by
  rw [A_apply, kernel_test, integral_indicator (measurableSet_singleton _), setIntegral_const]
  rfl

lemma A_inj : Function.Injective (fun m : ProbabilityMeasure K => A.{u} (m : Measure K)) := by
  intro p q hpq
  have hnat (n : ℕ) : (p : Measure K) {OnePoint.some n} = (q : Measure K) {OnePoint.some n} := by
    have h := congrArg (fun μ : MeasureDual X.{u} => μ (test n)) hpq
    simp only [A_test] at h
    have ht := mul_right_cancel₀ (w_pos n).ne' h
    simpa [ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal ht
  have hc : (p : Measure K) ({OnePoint.infty}ᶜ) = (q : Measure K) ({OnePoint.infty}ᶜ) := by
    rw [OnePoint.compl_infty, show Set.range (OnePoint.some : ℕ → K) = ⋃ n, {OnePoint.some n} by ext; simp]
    have hd : Pairwise (fun i j : ℕ => Disjoint ({OnePoint.some i} : Set K) {OnePoint.some j}) :=
      fun i j hij => Set.disjoint_singleton.2 (OnePoint.coe_injective.ne hij)
    rw [measure_iUnion hd (fun n => measurableSet_singleton _), measure_iUnion hd (fun n => measurableSet_singleton _)]
    simp only [hnat]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_singleton
  intro z
  refine OnePoint.rec ?_ hnat z
  have hm := measurableSet_singleton (OnePoint.infty : K)
  rw [← compl_compl ({OnePoint.infty} : Set K), measure_compl hm.compl (measure_ne_top _ _),
    measure_compl hm.compl (measure_ne_top _ _), measure_univ, measure_univ, hc]

noncomputable def mix (p q : ProbabilityMeasure K) (a b : ℝ≥0) (h : a + b = 1) : ProbabilityMeasure K :=
  ⟨a • (p : Measure K) + b • (q : Measure K), ⟨by
    simp [Measure.add_apply, Measure.smul_apply, h, ← ENNReal.coe_add]⟩⟩

lemma mix_apply (p q : ProbabilityMeasure K) (a b : ℝ≥0) (h : a + b = 1) (s : Set K) :
    (mix p q a b h : Measure K) s = (a : ℝ≥0∞) * (p : Measure K) s + (b : ℝ≥0∞) * (q : Measure K) s := by
  simp [mix, Measure.add_apply, Measure.smul_apply]

lemma integral_mix (p q : ProbabilityMeasure K) (a b : ℝ≥0) (h : a + b = 1) {f : K → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂(mix p q a b h : Measure K)) = a * (∫ z, f z ∂(p : Measure K)) + b * (∫ z, f z ∂(q : Measure K)) := by
  change (∫ z, f z ∂(a • (p : Measure K) + b • (q : Measure K))) = _
  rw [integral_add_measure (intC _ hf) (intC _ hf)]
  simp [integral_smul_nnreal_measure, smul_eq_mul, NNReal.smul_def]

lemma A_mix (p q : ProbabilityMeasure K) (a b : ℝ≥0) (h : a + b = 1) :
    A.{u} (mix p q a b h : Measure K) = (a : ℝ) • A (p : Measure K) + (b : ℝ) • A (q : Measure K) := by
  apply DFunLike.ext
  intro f
  exact integral_mix p q a b h ((WeakDual.eval_continuous f).comp kernel_cont)

noncomputable def point (z : K) : ProbabilityMeasure K := ⟨Measure.dirac z, inferInstance⟩

lemma A_point (z : K) : A.{u} (point z : Measure K) = kernel z := A_dirac z

lemma point_mass (z y : K) : (point z : Measure K) {y} = ({y} : Set K).indicator (1 : K → ℝ≥0∞) z :=
  Measure.dirac_apply' _ (measurableSet_singleton y)

lemma point_inj : Function.Injective point := by
  intro z y h
  by_contra hz
  have he := congrArg (fun p : ProbabilityMeasure K => (p : Measure K) {y}) h
  simp [point_mass, hz] at he

lemma point_of_mass (p : ProbabilityMeasure K) (z : K) (h : (p : Measure K) {z} = 1) : p = point z := by
  apply ProbabilityMeasure.toMeasure_injective
  have he : (p : Measure K) ({z}ᶜ) = 0 := by
    rw [measure_compl (measurableSet_singleton z) (measure_ne_top _ _), measure_univ, h, tsub_self]
  apply Measure.ext_of_singleton
  intro y
  rw [point_mass]
  by_cases hy : y = z
  · subst y
    simpa using h
  · rw [indicator_of_notMem (by simpa using Ne.symm hy)]
    have hs : ({y} : Set K) ⊆ {z}ᶜ := by simpa using Ne.symm hy
    exact le_antisymm ((measure_mono hs).trans_eq he) bot_le

noncomputable def normRestr (p : ProbabilityMeasure K) (s : Set K) (h : (p : Measure K) s ≠ 0) : ProbabilityMeasure K :=
  ⟨((p : Measure K) s)⁻¹ • (p : Measure K).restrict s, ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)⟩⟩

lemma split (p : ProbabilityMeasure K) (z : K) (h0 : (p : Measure K) {z} ≠ 0)
    (h1 : (p : Measure K) {z} ≠ 1) :
    ∃ (q : ProbabilityMeasure K) (a b : ℝ≥0) (h : a + b = 1),
      0 < a ∧ 0 < b ∧ p = mix (point z) q a b h := by
  let s : Set K := {z}
  let m : Measure K := p
  have hs : MeasurableSet s := measurableSet_singleton _
  have hmass : m s + m sᶜ = 1 := by
    calc
      _ = (m.restrict s + m.restrict sᶜ) univ := by simp [Measure.add_apply, Measure.restrict_apply]
      _ = 1 := by rw [Measure.restrict_add_restrict_compl hs, measure_univ]
  have hss : m sᶜ ≠ 0 := by
    intro he
    rw [he, add_zero] at hmass
    exact h1 hmass
  let a := (m s).toNNReal
  let b := (m sᶜ).toNNReal
  have ha : (a : ℝ≥0∞) = m s := ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hb : (b : ℝ≥0∞) = m sᶜ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hab : a + b = 1 := by exact_mod_cast (show (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 by rw [ha, hb, hmass])
  refine ⟨normRestr p sᶜ hss, a, b, hab, ?_, ?_, ?_⟩
  · by_contra! hh
    have : a = 0 := le_antisymm hh bot_le
    exact h0 (by simpa [this] using ha.symm)
  · by_contra! hh
    have : b = 0 := le_antisymm hh bot_le
    exact hss (by simpa [this] using hb.symm)
  · apply ProbabilityMeasure.toMeasure_injective
    change m = (a : ℝ≥0∞) • Measure.dirac z + (b : ℝ≥0∞) • ((m sᶜ)⁻¹ • m.restrict sᶜ)
    rw [ha, hb, smul_smul, ENNReal.mul_inv_cancel hss (measure_ne_top _ _), one_smul,
      ← Measure.restrict_singleton, Measure.restrict_add_restrict_compl hs]

lemma mix_point (p q : ProbabilityMeasure K) (a b : ℝ≥0) (ha : 0 < a) (h : a + b = 1) (z : K)
    (he : mix p q a b h = point z) : p = point z := by
  have he' := congrArg (fun r : ProbabilityMeasure K => (r : Measure K) ({z}ᶜ)) he
  change (mix p q a b h : Measure K) ({z}ᶜ) = Measure.dirac z ({z}ᶜ) at he'
  rw [mix_apply, Measure.dirac_apply' _ (measurableSet_singleton z).compl] at he'
  have hh : (p : Measure K) ({z}ᶜ) = 0 := by
    have hz : (a : ℝ≥0∞) * (p : Measure K) ({z}ᶜ) + (b : ℝ≥0∞) * (q : Measure K) ({z}ᶜ) = 0 := by
      simpa using he'
    exact (mul_eq_zero.mp (add_eq_zero.mp hz).1).resolve_left (by simpa using ha.ne')
  apply point_of_mass
  have he'' := Measure.restrict_add_restrict_compl (μ := (p : Measure K)) (measurableSet_singleton z)
  have hval := congrArg (fun m : Measure K => m univ) he''
  simpa [Measure.add_apply, Measure.restrict_apply, hh] using hval

noncomputable def S : Set (MeasureDual X.{u}) := Set.range (fun m : ProbabilityMeasure K => A (m : Measure K))

lemma S_compact : IsCompact S.{u} := isCompact_range A_cont

lemma S_prob : S.{u} ⊆ probabilitySet X.{u} := by
  rintro _ ⟨m, rfl⟩
  exact A_prob _

lemma S_convex : Convex ℝ S.{u} := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb hab
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Subtype.ext hab
  exact ⟨mix p q a' b' hab', A_mix p q a' b' hab'⟩

lemma kernel_mem (z : K) : kernel.{u} z ∈ S.{u} := ⟨point z, A_point z⟩

lemma kernel_inj : Function.Injective (kernel : K → MeasureDual X.{u}) := by
  intro z y h
  apply point_inj
  exact A_inj.{u} ((A_point z).trans (h.trans (A_point y).symm))

lemma extreme_eq : S.{u}.extremePoints ℝ = Set.range (kernel : K → MeasureDual X.{u}) := by
  classical
  ext μ
  constructor
  · intro hm
    obtain ⟨p, rfl⟩ := (mem_extremePoints_iff_left.mp hm).1
    have hex : ∃ z : K, (p : Measure K) {z} ≠ 0 := by
      by_contra! h
      have hp : (p : Measure K) = 0 := Measure.ext_of_singleton (by simpa using h)
      have hh := congrArg (fun m : Measure K => m univ) hp
      simp at hh
    obtain ⟨z, hz⟩ := hex
    by_cases h : (p : Measure K) {z} = 1
    · exact ⟨z, by rw [point_of_mass p z h]; exact (A_point z).symm⟩
    · obtain ⟨q, a, b, hab, ha, hb, he⟩ := split p z hz h
      have hs : A.{u} (p : Measure K) ∈ openSegment ℝ (kernel z) (A (q : Measure K)) := by
        refine ⟨a, b, ha, hb, congrArg NNReal.toReal hab, ?_⟩
        calc
          _ = (a : ℝ) • A (point z : Measure K) + (b : ℝ) • A (q : Measure K) := by rw [A_point]
          _ = A (mix (point z) q a b hab : Measure K) := (A_mix (point z) q a b hab).symm
          _ = _ := congrArg (fun p : ProbabilityMeasure K => A (p : Measure K)) he.symm
      have hh := (mem_extremePoints_iff_left.mp hm).2 _ (kernel_mem z) _ ⟨q, rfl⟩ hs
      have hp : point z = p := A_inj ((A_point z).trans hh)
      exfalso
      apply h
      rw [← hp, point_mass, indicator_of_mem (mem_singleton _)]
      rfl
  · rintro ⟨z, rfl⟩
    apply mem_extremePoints_iff_left.mpr
    refine ⟨kernel_mem z, ?_⟩
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ ⟨a, b, ha, hb, hab, hh⟩
    let a' : ℝ≥0 := ⟨a, ha.le⟩
    let b' : ℝ≥0 := ⟨b, hb.le⟩
    have hab' : a' + b' = 1 := Subtype.ext hab
    have he : mix p q a' b' hab' = point z := A_inj (by
      change A (mix p q a' b' hab' : Measure K) = A (point z : Measure K)
      rw [A_mix, A_point]
      exact hh)
    rw [mix_point p q a' b' ha hab' z he]
    exact A_point z

noncomputable def emb (z : K) : ↥(S.{u}.extremePoints ℝ) :=
  ⟨kernel z, extreme_eq.symm ▸ mem_range_self z⟩

noncomputable def Ehomeo : K ≃ₜ ↥(S.{u}.extremePoints ℝ) :=
  (kernel_cont.subtype_mk _).homeoOfEquivCompactToT2 (f := Equiv.ofBijective emb
    ⟨fun _ _ h => kernel_inj (congrArg Subtype.val h), by
      rintro ⟨y, hy⟩
      have he : y ∈ Set.range (kernel : K → MeasureDual X.{u}) := by simpa only [extreme_eq] using hy
      obtain ⟨z, hz⟩ := he
      exact ⟨z, Subtype.ext hz⟩⟩)

lemma S_bauer : IsBauerSimplex S.{u} := by
  refine ⟨S_compact, S_convex, extreme_eq.symm ▸ isCompact_range kernel_cont, ?_⟩
  let E := ↥(S.{u}.extremePoints ℝ)
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let e : K ≃ₜ E := Ehomeo
  let P := {η : ProbabilityMeasure E // (η : Measure E).InnerRegular}
  let m (η : P) : ProbabilityMeasure K := η.val.map e.symm.continuous.measurable.aemeasurable
  change ∃ r : P → S.{u}, Function.Injective r ∧ ∀ η f, (r η).val f = ∫ ν : E, ν.val f ∂(η.val : Measure E)
  refine ⟨fun η => ⟨A (m η : Measure K), ⟨m η, rfl⟩⟩, ?_, ?_⟩
  · intro η θ h
    apply Subtype.ext
    apply ProbabilityMeasure.toMeasure_injective
    apply e.symm.measurableEmbedding.map_injective
    exact congrArg ProbabilityMeasure.toMeasure (A_inj (congrArg Subtype.val h))
  · intro η f
    have hc : Continuous (fun z : K => kernel.{u} z f) := (WeakDual.eval_continuous f).comp kernel_cont
    change A (m η : Measure K) f = _
    rw [A_apply, show (m η : Measure K) = Measure.map e.symm (η.val : Measure E) from rfl]
    calc
      _ = (∫ ν : E, kernel (e.symm ν) f ∂(η.val : Measure E)) :=
        integral_map e.symm.continuous.measurable.aemeasurable hc.aestronglyMeasurable
      _ = _ := by
        congr 1
        funext ν
        exact congrArg (fun y : E => y.val f) (e.apply_symm_apply ν)

noncomputable def Shomeo : ProbabilityMeasure K ≃ₜ S.{u} :=
  (A_cont.subtype_mk (fun m => mem_range_self m)).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun m => ⟨A (m : Measure K), mem_range_self m⟩)
      ⟨fun _ _ h => A_inj (congrArg Subtype.val h), by
        rintro ⟨y, p, rfl⟩
        exact ⟨p, rfl⟩⟩)

noncomputable def ψ : C(K, ℝ) := OnePoint.continuousMapMkNat vseq 0 v_tend

noncomputable def F : C(S.{u}, ℝ) :=
  ⟨fun μ => ∫ z, ψ z ∂(Shomeo.symm μ : Measure K),
    (ProbabilityMeasure.continuous_integral_continuousMap ψ).comp Shomeo.symm.continuous⟩

lemma F_affine : AffineOn S.{u} F := by
  intro μ ν a b ha hb hab h
  let p : ProbabilityMeasure K := Shomeo.symm μ
  let q : ProbabilityMeasure K := Shomeo.symm ν
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Subtype.ext hab
  have hp : Shomeo.{u} p = μ := Shomeo.apply_symm_apply μ
  have hq : Shomeo.{u} q = ν := Shomeo.apply_symm_apply ν
  have hm : Shomeo.{u} (mix p q a' b' hab') = ⟨a • μ.val + b • ν.val, h⟩ := by
    apply Subtype.ext
    calc
      _ = (a : ℝ) • (Shomeo.{u} p).val + (b : ℝ) • (Shomeo.{u} q).val := A_mix p q a' b' hab'
      _ = _ := by rw [hp, hq]
  change (∫ z, ψ z ∂(Shomeo.symm ⟨_, h⟩ : Measure K)) = a * (∫ z, ψ z ∂(p : Measure K)) + b * (∫ z, ψ z ∂(q : Measure K))
  rw [← hm, Shomeo.symm_apply_apply]
  exact integral_mix p q a' b' hab' ψ.continuous

lemma F_kernel (z : K) : F.{u} ⟨kernel z, kernel_mem z⟩ = ψ z := by
  have hz : Shomeo.{u} (point z) = ⟨kernel z, kernel_mem z⟩ := Subtype.ext (A_point z)
  change (∫ y, ψ y ∂(Shomeo.symm ⟨_, kernel_mem z⟩ : Measure K)) = ψ z
  rw [← hz, Shomeo.symm_apply_apply]
  exact integral_dirac _ _

lemma no_extension (G : C(probabilitySet X.{u}, ℝ)) (hG : AffineOn (probabilitySet X.{u}) G)
    (h : ∀ μ : S.{u}, G ⟨μ.val, S_prob μ.property⟩ = F μ) : False := by
  let g (y : X.{u}) : ℝ := G ⟨d y, d_prob y⟩
  have hg : Continuous g := G.continuous.comp (d_cont.subtype_mk d_prob)
  obtain ⟨M, hM⟩ := (isCompact_range hg).bddAbove
  have hzinf : g OnePoint.infty = 0 := (h ⟨kernel OnePoint.infty, kernel_mem OnePoint.infty⟩).trans (F_kernel _)
  have hn (n : ℕ) : vseq n = w n * g (x n) := by
    have h₁ := (h ⟨kernel (OnePoint.some n), kernel_mem (OnePoint.some n)⟩).trans (F_kernel _)
    have h₂ := hG ⟨d (x n), d_prob _⟩ ⟨d OnePoint.infty, d_prob _⟩ (w n) (1 - w n)
      (w_pos n).le (sub_nonneg.mpr (w_le n)) (by ring)
      (show kernel (OnePoint.some n) ∈ probabilitySet X.{u} from kernel_prob _)
    change G ⟨kernel (OnePoint.some n), kernel_prob _⟩ = vseq n at h₁
    change G ⟨kernel (OnePoint.some n), kernel_prob _⟩ = w n * g (x n) + (1 - w n) * g OnePoint.infty at h₂
    rw [hzinf, mul_zero, add_zero] at h₂
    exact h₁.symm.trans h₂
  have hh (n : ℕ) : (1 : ℝ) ≤ vseq n * M := by
    have he : 1 = vseq n * g (x n) := by
      apply mul_left_cancel₀ (v_pos n).ne'
      simpa only [mul_one, ← mul_assoc, ← w_eq] using hn n
    calc
      1 = vseq n * g (x n) := he
      _ ≤ vseq n * M := mul_le_mul_of_nonneg_left (hM (mem_range_self (x n))) (v_pos n).le
  have ht : Tendsto (fun n => -(vseq n * M)) atTop (𝓝 0) := by simpa using (v_tend.mul_const M).neg
  have hbad : (0 : ℝ) ≤ -1 := le_of_tendsto' ht (fun n => neg_le_neg (hh n))
  linarith

end Counter65867

theorem OMA.solution : type_of% @OMA.S_mo_65867.main := by
  intro h
  obtain ⟨G, hG, he⟩ := h Counter65867.X Counter65867.nonmetric Counter65867.S Counter65867.S_prob
    Counter65867.S_bauer Counter65867.F Counter65867.F_affine
  exact Counter65867.no_extension G hG he
