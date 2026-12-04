import OMAStatements.S_mo_13866

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_13866

open OMA.S_mo_13866

noncomputable section

abbrev Segment := Set.Icc (0 : ℝ) 1

abbrev E := C(Segment, ℝ)

abbrev Z := E × E

local instance : MeasurableSpace Z := borel Z

local instance : BorelSpace Z := ⟨rfl⟩

def base : Segment := ⟨0, by norm_num⟩

def eval : E →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ base

def a : Z := (1, 0)

def b : Z := (0, 1)

def response : Z →L[ℝ] ℝ := eval.comp (ContinuousLinearMap.fst ℝ E E)

def predictor : Z →L[ℝ] ℝ := eval.comp (ContinuousLinearMap.snd ℝ E E)

theorem a_ball : a ∈ Metric.closedBall (0 : Z) 1 := by
  let : Nonempty Segment := ⟨base⟩
  simp [a, Metric.mem_closedBall, dist_zero_right, Prod.norm_def]

theorem b_ball : b ∈ Metric.closedBall (0 : Z) 1 := by
  let : Nonempty Segment := ⟨base⟩
  simp [b, Metric.mem_closedBall, dist_zero_right, Prod.norm_def]

theorem response_a : response a = 1 := rfl

theorem predictor_a : predictor a = 0 := rfl

theorem predictor_b : predictor b = 1 := rfl

theorem eval_bounded (z : Z) :
    ‖response z‖ ≤ ‖z‖ ∧ ‖predictor z‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  exact ⟨(ContinuousMap.norm_coe_le_norm z.1 base).trans (le_max_left _ _),
    (ContinuousMap.norm_coe_le_norm z.2 base).trans (le_max_right _ _)⟩

def pairAtom (z : Z) : Measure Z :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac z + Measure.dirac (-z))

def inputLaw (d : ℕ → Z) : Measure Z :=
  Measure.sum (fun n => (2 : ℝ≥0∞)⁻¹ ^ (n + 1) • pairAtom (d n))

theorem input_prob (d : ℕ → Z) : IsProbabilityMeasure (inputLaw d) := by
  constructor
  rw [inputLaw, Measure.sum_apply _ MeasurableSet.univ]
  have h : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  simp only [pairAtom, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, one_add_one_eq_two, h, mul_one]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv, h]

theorem input_symm (d : ℕ → Z) : (inputLaw d).map (fun z => -z) = inputLaw d := by
  have hneg : Measurable (fun z : Z => -z) := continuous_neg.measurable
  rw [inputLaw, Measure.map_sum hneg.aemeasurable]
  congr 1
  funext n
  simp only [Measure.map_smul, pairAtom, Measure.map_add _ _ hneg, Measure.map_dirac, neg_neg, add_comm]

theorem atom_pos (d : ℕ → Z) (n : ℕ) {U : Set Z}
    (h : d n ∈ U ∨ -d n ∈ U) : 0 < inputLaw d U := by
  apply lt_of_lt_of_le _ (Measure.le_sum (fun n => (2 : ℝ≥0∞)⁻¹ ^ (n + 1) • pairAtom (d n)) n U)
  have hw : 0 < (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := ENNReal.pow_pos (by norm_num) _
  simp only [Measure.smul_apply, pairAtom, Measure.add_apply, smul_eq_mul]
  apply ENNReal.mul_pos hw.ne' (ENNReal.mul_pos (by norm_num) ?_).ne'
  rcases h with h | h
  · rw [Measure.dirac_apply_of_mem h]
    simp
  · rw [Measure.dirac_apply_of_mem h]
    simp

theorem input_bounded (d : ℕ → Z) (hd : ∀ n, ‖d n‖ ≤ 1) :
    ∀ᵐ z ∂inputLaw d, ‖z‖ ≤ 1 := by
  rw [ae_iff]
  simp only [not_le]
  rw [inputLaw, Measure.sum_apply _ (isOpen_lt continuous_const continuous_norm).measurableSet]
  have hzero (n : ℕ) :
      ((2 : ℝ≥0∞)⁻¹ ^ (n + 1) • pairAtom (d n)) {z : Z | 1 < ‖z‖} = 0 := by
    have h₁ : d n ∉ {z : Z | 1 < ‖z‖} := not_lt_of_ge (hd n)
    have h₂ : -d n ∉ {z : Z | 1 < ‖z‖} := by
      change ¬ 1 < ‖-d n‖
      rw [norm_neg]
      exact not_lt_of_ge (hd n)
    simp only [Measure.smul_apply, pairAtom, Measure.add_apply,
      Measure.dirac_apply' _ (isOpen_lt continuous_const continuous_norm).measurableSet,
      indicator_of_notMem h₁, indicator_of_notMem h₂, add_zero, smul_zero]
  simp only [hzero, tsum_zero]

/-- Bounded and symmetric source law which also charges any open set meeting the unit ball. -/
theorem exists_input : ∃ d : ℕ → Z, d 0 = a ∧ (∀ n, ‖d n‖ ≤ 1) ∧
    ∀ U : Set Z, IsOpen U → (U ∩ Metric.closedBall 0 1).Nonempty → 0 < inputLaw d U := by
  let B : Set Z := Metric.closedBall 0 1
  let : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq B
  let d : ℕ → Z
    | 0 => a
    | n + 1 => e n
  refine ⟨d, rfl, ?_, ?_⟩
  · intro n
    have h : d n ∈ B := by
      rcases n with _ | n
      · exact a_ball
      · exact (e n).property
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using h
  · intro U hU hne
    obtain ⟨w, hw⟩ := hne
    obtain ⟨n, hn⟩ := he.exists_mem_open (hU.preimage continuous_subtype_val)
      ⟨⟨w, hw.2⟩, hw.1⟩
    exact atom_pos d (n + 1) (Or.inl hn)

theorem obs_snd : secondSigma E E ≤ MeasurableSpace.comap (Prod.snd : Z → E) (borel E) := by
  apply iSup_le
  intro φ
  have hφ : @Measurable E ℝ (borel E) (borel ℝ) φ := φ.continuous.borel_measurable
  exact MeasurableSpace.comap_comp ▸ MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hφ)

theorem obs_borel : secondSigma E E ≤ borel Z :=
  obs_snd.trans (measurable_iff_comap_le.mp (continuous_snd.borel_measurable :
    @Measurable Z E (borel Z) (borel E) Prod.snd))

theorem predictor_obs : @Measurable Z ℝ (secondSigma E E) (borel ℝ) predictor := by
  apply measurable_iff_comap_le.mpr
  exact le_iSup (fun φ : E →L[ℝ] ℝ =>
    MeasurableSpace.comap (fun z : Z => φ z.2) (borel ℝ)) eval

theorem obs_const_on_fibers {g : Z → ℝ}
    (hg : @Measurable Z ℝ (secondSigma E E) (borel ℝ) g) {x y : Z} (h : x.2 = y.2) :
    g x = g y := by
  have hU : @MeasurableSet Z (secondSigma E E) (g ⁻¹' {g x}) :=
    (measurableSet_singleton (g x)).preimage hg
  obtain ⟨U, _, hUeq⟩ := obs_snd _ hU
  have hx : x ∈ g ⁻¹' {g x} := rfl
  have hy : y ∈ g ⁻¹' {g x} := by rwa [← hUeq, mem_preimage, ← h, ← mem_preimage, hUeq]
  exact (mem_singleton_iff.mp hy).symm

theorem ae_at_atom {μ : Measure Z} {p : Z → Prop} {x : Z}
    (hx : 0 < μ {x}) (h : ∀ᵐ z ∂μ, p z) : p x := by
  by_contra hnot
  exact hx.ne' (measure_mono_null (singleton_subset_iff.mpr hnot) (ae_iff.mp h))

theorem setIntegral_odd {μ : Measure Z} (hμ : μ.map (fun z => -z) = μ)
    {U : Set Z} (hU : MeasurableSet U) (hsym : ∀ z, -z ∈ U ↔ z ∈ U)
    {g : Z → ℝ} (hg : Measurable g) (hodd : ∀ z, g (-z) = -g z) :
    ∫ z in U, g z ∂μ = 0 := by
  have hf := hg.indicator hU
  have he := integral_map (μ := μ) (f := U.indicator g) continuous_neg.measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [hμ] at he
  have heq : (fun z => U.indicator g (-z)) = fun z => -(U.indicator g z) := by
    funext z
    by_cases h : z ∈ U
    · rw [indicator_of_mem h, indicator_of_mem ((hsym z).mpr h), hodd]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun hn => h ((hsym z).mp hn)), neg_zero]
  rw [heq, integral_neg] at he
  rw [← integral_indicator hU]
  linarith

theorem setIntegral_map_keep {ν : Measure Z} {T : Z → Z} (hT : Measurable T)
    {S : Set Z} (hS : MeasurableSet S) (hInv : ∀ z, T z ∈ S ↔ z ∈ S)
    {g : Z → ℝ} (hg : Measurable g) :
    ∫ z in S, g z ∂ν.map T = ∫ z in S, g (T z) ∂ν := by
  rw [← integral_indicator hS, integral_map hT.aemeasurable (hg.indicator hS).aestronglyMeasurable,
    ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz, indicator_of_mem ((hInv z).mpr hz)]
  · rw [indicator_of_notMem hz, indicator_of_notMem (fun h => hz ((hInv z).mp h))]

theorem square_bound {z : Z} (hz : ‖z‖ ≤ 1) : predictor z ^ 2 ≤ 1 := by
  have h : |predictor z| ≤ 1 := (Real.norm_eq_abs _ ▸ (eval_bounded z).2).trans hz
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem integral_pos_of_open {ν : Measure Z}
    (hν : ∀ U : Set Z, IsOpen U → (U ∩ Metric.closedBall 0 1).Nonempty → 0 < ν U)
    {g : Z → ℝ} (hg : Continuous g) (hi : Integrable g ν) (hn : 0 ≤ᵐ[ν] g)
    {x : Z} (hx : x ∈ Metric.closedBall (0 : Z) 1) (hxg : 0 < g x) :
    0 < ∫ z, g z ∂ν := by
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).mpr
  exact (hν _ (isOpen_lt continuous_const hg) ⟨x, hxg, hx⟩).trans_le
    (measure_mono (fun _ hz => ne_of_gt hz))

theorem no_representation
    (h : ∀ (μ : Measure Z) [IsProbabilityMeasure μ],
      ∃ P : (Z →L[ℝ] ℝ) →ₗ[ℝ] (Z →L[ℝ] ℝ), ∀ φ : Z →L[ℝ] ℝ,
        Integrable (⇑φ) μ → μ[⇑φ | secondSigma E E] =ᵐ[μ] ⇑(P φ)) : False := by
  obtain ⟨d, hd₀, hdb, hOpen⟩ := exists_input
  let ν := inputLaw d
  let : IsProbabilityMeasure ν := input_prob d
  have hνsym : ν.map (fun z => -z) = ν := input_symm d
  have hbd : ∀ᵐ z ∂ν, ‖z‖ ≤ 1 := input_bounded d hdb
  let s : Z → ℝ := fun z => predictor z ^ 2
  have hs : Continuous s := predictor.continuous.pow 2
  have hsi : Integrable s ν := Integrable.of_bound hs.aestronglyMeasurable 1
    (hbd.mono fun z hz => by
      rw [Real.norm_of_nonneg (sq_nonneg (predictor z))]
      exact square_bound hz)
  let m := ∫ z, s z ∂ν
  have hm : m < 1 := by
    have hh : 0 < ∫ z, (1 - s z) ∂ν := integral_pos_of_open hOpen
      (continuous_const.sub hs) ((integrable_const (1 : ℝ)).sub hsi)
      (hbd.mono fun z hz => sub_nonneg.mpr (square_bound hz)) a_ball
      (by simp [s, predictor_a])
    rw [integral_sub (integrable_const (1 : ℝ)) hsi, integral_const] at hh
    exact sub_pos.mp (by simpa [m] using hh)
  let q : Z → ℝ := fun z => s z - m
  have hq : Continuous q := hs.sub continuous_const
  have hqi : Integrable q ν := hsi.sub (integrable_const m)
  have hqneg (z : Z) : q (-z) = q z := by simp [q, s]
  let T : Z → Z := fun z => z + q z • a
  have hT : Continuous T := continuous_id.add (hq.smul continuous_const)
  have hT₂ (z : Z) : (T z).2 = z.2 := by simp [T, a]
  have hqT (z : Z) : q (T z) = q z := by
    change (eval (T z).2) ^ 2 - m = _
    rw [hT₂]
    rfl
  let μ := ν.map T
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hT.measurable.aemeasurable
  have haMeas : 0 < μ {T a} := by
    change 0 < ν.map T {T a}
    rw [Measure.map_apply hT.measurable (measurableSet_singleton _)]
    apply atom_pos d 0
    exact Or.inl (by simp [hd₀])
  have hnaMeas : 0 < μ {T (-a)} := by
    change 0 < ν.map T {T (-a)}
    rw [Measure.map_apply hT.measurable (measurableSet_singleton _)]
    apply atom_pos d 0
    exact Or.inr (by simp [hd₀])
  have hresp : Integrable (⇑response) ν := Integrable.of_bound response.continuous.aestronglyMeasurable
    1 (hbd.mono fun z hz => (eval_bounded z).1.trans hz)
  have hRespT (z : Z) : response (T z) = response z + q z := by
    simp [T, response_a]
  have hrμ : Integrable (⇑response) μ := by
    apply (integrable_map_measure response.continuous.aestronglyMeasurable
      hT.measurable.aemeasurable).mpr
    exact (hresp.add hqi).congr (Eventually.of_forall fun z => (hRespT z).symm)
  obtain ⟨P, hP⟩ := h μ
  let φ := P response
  let g := μ[⇑response | secondSigma E E]
  have hg : @Measurable Z ℝ (secondSigma E E) (borel ℝ) g :=
    stronglyMeasurable_condExp.measurable
  have he : g =ᵐ[μ] ⇑φ := hP response hrμ
  have hg_eq : g (T a) = g (T (-a)) := obs_const_on_fibers hg (by simp [hT₂, a])
  have hφ_eq : φ (T a) = φ (T (-a)) :=
    (ae_at_atom haMeas he).symm.trans (hg_eq.trans (ae_at_atom hnaMeas he))
  have hφa : φ a = 0 := by
    change φ (a + q a • a) = φ (-a + q (-a) • a) at hφ_eq
    simp only [hqneg, map_add, map_neg, map_smul, smul_eq_mul] at hφ_eq
    linarith
  have hφT (z : Z) : φ (T z) = φ z := by simp [T, hφa]
  let U : Set Z := {z | 0 < q z}
  have hUO : IsOpen U := isOpen_lt continuous_const hq
  have hU := hUO.measurableSet
  have hUobs : @MeasurableSet Z (secondSigma E E) U := by
    have hh : Continuous (fun x : ℝ => x ^ 2 - m) := (continuous_id.pow 2).sub continuous_const
    exact (measurableSet_Ioi (a := (0 : ℝ))).preimage
      (hh.borel_measurable.comp predictor_obs)
  have hInv (z : Z) : T z ∈ U ↔ z ∈ U := by simp only [U, hqT, mem_ofPred_eq]
  have hSym (z : Z) : -z ∈ U ↔ z ∈ U := by simp only [U, hqneg, mem_ofPred_eq]
  have hUpos : 0 < ν U := hOpen U hUO ⟨b, by simpa [U, q, s, predictor_b] using hm, b_ball⟩
  have hqiU : 0 < ∫ z in U, q z ∂ν := by
    have hnonneg : 0 ≤ᵐ[ν.restrict U] q := (ae_restrict_mem hU).mono (fun _ hz => (show 0 < q _ from hz).le)
    apply (integral_pos_iff_support_of_nonneg_ae hnonneg hqi.integrableOn).mpr
    have hsupp : MeasurableSet (Function.support q) :=
      (isOpen_ne.preimage hq).measurableSet
    rw [Measure.restrict_apply hsupp, inter_eq_right.mpr]
    · exact hUpos
    · exact fun _ hz => ne_of_gt hz
  have hφzero : ∫ z in U, φ z ∂μ = 0 := by
    rw [setIntegral_map_keep hT.measurable hU hInv φ.continuous.measurable]
    simp only [hφT]
    exact setIntegral_odd hνsym hU hSym φ.continuous.measurable (map_neg φ)
  have hresponsePos : 0 < ∫ z in U, response z ∂μ := by
    rw [setIntegral_map_keep hT.measurable hU hInv response.continuous.measurable]
    simp only [hRespT]
    rw [integral_add hresp.integrableOn hqi.integrableOn,
      setIntegral_odd hνsym hU hSym response.continuous.measurable (map_neg response), zero_add]
    exact hqiU
  have hUeq : ∫ z in U, φ z ∂μ = ∫ z in U, response z ∂μ :=
    (integral_congr_ae (he.filter_mono (ae_mono Measure.restrict_le_self))).symm.trans
      (setIntegral_condExp obs_borel hrμ hUobs)
  linarith

end
end OMA.P_mo_13866

open OMA.P_mo_13866 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_13866.main) := by
  intro h
  exact no_representation (h E E)
