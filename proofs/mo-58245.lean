import OMAStatements.S_mo_58245

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace MO58245Proof

open OMA.S_mo_58245

noncomputable def τ (X : Type) [MeasurableSpace X] : TopologicalSpace (ProbabilityMeasure X) :=
  TopologicalSpace.induced
    (fun μ : ProbabilityMeasure X => fun s : {s : Set X // MeasurableSet s} => eventReading μ s.1)
    Pi.topologicalSpace

lemma binaryMeasure_real_true (p : unitInterval) :
    ((binaryMeasure p : Measure Bool).real {true}) = (p : ℝ) := by
  simp only [binaryMeasure, ProbabilityMeasure.coe_mk, bernoulliMeasure, Measure.real,
    Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton true),
    Set.indicator_of_notMem (show (false : Bool) ∉ ({true} : Set Bool) by simp),
    Pi.one_apply, ENNReal.smul_def, smul_eq_mul, mul_one, mul_zero, add_zero, ENNReal.coe_toReal]
  rfl

lemma binaryMeasure_real_false (p : unitInterval) :
    ((binaryMeasure p : Measure Bool).real {false}) = 1 - (p : ℝ) := by
  simp only [binaryMeasure, ProbabilityMeasure.coe_mk, bernoulliMeasure, Measure.real,
    Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton false),
    Set.indicator_of_notMem (show (true : Bool) ∉ ({false} : Set Bool) by simp),
    Pi.one_apply, ENNReal.smul_def, smul_eq_mul, mul_one, mul_zero, zero_add, ENNReal.coe_toReal]
  exact unitInterval.coe_symm_eq p

lemma main_proof : type_of% @OMA.S_mo_58245.main := by
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro X _ s hs
    letI : TopologicalSpace (ProbabilityMeasure X) := τ X
    have hcont : Continuous (fun μ : ProbabilityMeasure X =>
        fun t : {t : Set X // MeasurableSet t} => eventReading μ t.1) :=
      continuous_induced_dom
    exact (continuous_apply ⟨s, hs⟩).comp hcont
  · intro a ha0 ha1
    letI : TopologicalSpace (ProbabilityMeasure Bool) := τ Bool
    rw [ContinuousAt]
    have hnhds : @nhds _ (τ Bool) (binaryMeasure a) =
        comap (fun μ : ProbabilityMeasure Bool =>
          fun s : {s : Set Bool // MeasurableSet s} => eventReading μ s.1)
          (𝓝 (fun s : {s : Set Bool // MeasurableSet s} => eventReading (binaryMeasure a) s.1)) :=
      nhds_induced _ _
    rw [hnhds, tendsto_comap_iff, tendsto_pi_nhds]
    intro ⟨s, _⟩
    have hs_cases : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = Set.univ := by
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
      · right; right; right; ext b; cases b <;> simp [ht, hf]
      · right; left; ext b; cases b <;> simp [ht, hf]
      · right; right; left; ext b; cases b <;> simp [ht, hf]
      · left; ext b; cases b <;> simp [ht, hf]
    rcases hs_cases with rfl | rfl | rfl | rfl
    · have hconst : ∀ p : unitInterval, eventReading (binaryMeasure p) ∅ = (0, true) := fun p => by
        simp [eventReading]
      simp only [Function.comp_def, hconst]
      exact tendsto_const_nhds
    · have hval : ∀ p : unitInterval, eventReading (binaryMeasure p) {true} =
          ((p : ℝ), decide ((p : ℝ) = 0)) := fun p => by
        simp only [eventReading, binaryMeasure_real_true]
      simp only [Function.comp_def, hval]
      rw [nhds_prod_eq, tendsto_prod_iff']
      refine ⟨continuous_subtype_val.continuousAt, ?_⟩
      have hev : ∀ᶠ p : unitInterval in 𝓝 a, decide ((p : ℝ) = 0) = decide ((a : ℝ) = 0) := by
        have hopen : IsOpen {p : unitInterval | (0 : ℝ) < (p : ℝ)} :=
          isOpen_lt continuous_const continuous_subtype_val
        filter_upwards [hopen.mem_nhds ha0] with p hp
        simp [ne_of_gt hp, ne_of_gt ha0]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    · have hval : ∀ p : unitInterval, eventReading (binaryMeasure p) {false} =
          (1 - (p : ℝ), decide (1 - (p : ℝ) = 0)) := fun p => by
        simp only [eventReading, binaryMeasure_real_false]
      simp only [Function.comp_def, hval]
      rw [nhds_prod_eq, tendsto_prod_iff']
      refine ⟨(continuous_const.sub continuous_subtype_val).continuousAt, ?_⟩
      have hev : ∀ᶠ p : unitInterval in 𝓝 a,
          decide (1 - (p : ℝ) = 0) = decide (1 - (a : ℝ) = 0) := by
        have hopen : IsOpen {p : unitInterval | (p : ℝ) < 1} :=
          isOpen_lt continuous_subtype_val continuous_const
        filter_upwards [hopen.mem_nhds ha1] with p hp
        have hp' : 1 - (p : ℝ) ≠ 0 := by linarith
        have ha' : 1 - (a : ℝ) ≠ 0 := by linarith
        simp [hp', ha']
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    · have hconst : ∀ p : unitInterval, eventReading (binaryMeasure p) Set.univ = (1, false) := fun p => by
        simp only [eventReading, Measure.real, measure_univ, ENNReal.toReal_one, one_ne_zero,
          decide_false]
      simp only [Function.comp_def, hconst]
      exact tendsto_const_nhds
  · intro p _ hppos htend
    letI : TopologicalSpace (ProbabilityMeasure Bool) := τ Bool
    let sTrue : {s : Set Bool // MeasurableSet s} := ⟨{true}, measurableSet_singleton true⟩
    have hcont0 : Continuous (fun μ : ProbabilityMeasure Bool =>
        fun t : {t : Set Bool // MeasurableSet t} => eventReading μ t.1) :=
      continuous_induced_dom
    have hcont : Continuous (fun μ : ProbabilityMeasure Bool => (eventReading μ {true}).2) :=
      continuous_snd.comp ((continuous_apply sTrue).comp hcont0)
    have hbool : Tendsto (fun n => (eventReading (binaryMeasure (p n)) {true}).2) atTop
        (𝓝 (eventReading (binaryMeasure 0) {true}).2) :=
      (hcont.tendsto _).comp htend
    have hlhs : (fun n => (eventReading (binaryMeasure (p n)) {true}).2) = fun _ => false := by
      ext n
      dsimp only [eventReading]
      rw [binaryMeasure_real_true]
      simp [ne_of_gt (hppos n)]
    have hrhs : (eventReading (binaryMeasure 0) {true}).2 = true := by
      dsimp only [eventReading]
      rw [binaryMeasure_real_true]
      simp
    rw [hlhs, hrhs] at hbool
    have hft : false = true := tendsto_nhds_unique tendsto_const_nhds hbool
    exact Bool.false_ne_true hft

end MO58245Proof

theorem OMA.solution : type_of% @OMA.S_mo_58245.main :=
  MO58245Proof.main_proof
