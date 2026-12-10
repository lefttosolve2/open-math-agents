import OMAStatements.S_mo_349136
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_349136

noncomputable def mo349136_K {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (c c' : ENNReal) (x0 : X) : Kernel X X where
  toFun x := c • Measure.dirac x + c' • Measure.dirac x0
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    apply Measurable.add _ measurable_const
    apply Measurable.const_mul
    have : (fun x : X => Measure.dirac x s) = s.indicator 1 := by
      funext x; rw [Measure.dirac_apply' _ hs]
    rw [this]
    exact measurable_one.indicator hs

theorem mo349136_K_apply {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (c c' : ENNReal) (x0 x : X) (s : Set X) :
    mo349136_K c c' x0 x s = c * Measure.dirac x s + c' * Measure.dirac x0 s := rfl

theorem mo349136_comp {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (c c' : ENNReal) (x0 : X) (μ : Measure X) [IsProbabilityMeasure μ] (s : Set X)
    (hs : MeasurableSet s) :
    (mo349136_K c c' x0 ∘ₘ μ) s = c * μ s + c' * Measure.dirac x0 s := by
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp only [mo349136_K_apply]
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by
      have : (fun x : X => Measure.dirac x s) = s.indicator 1 := by
        funext x; rw [Measure.dirac_apply' _ hs]
      rw [this]; exact measurable_one.indicator hs), lintegral_const, measure_univ, mul_one]
  congr 2
  have : (fun x : X => Measure.dirac x s) = s.indicator 1 := by
    funext x; rw [Measure.dirac_apply' _ hs]
  rw [this, lintegral_indicator_one hs]

theorem mo349136_bdd {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    BddAbove (Set.range fun A : {s : Set X // MeasurableSet s} => |μ.real A - ν.real A|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨A, rfl⟩
  have h1 : μ.real A ≤ 1 := measureReal_le_one
  have h2 : ν.real A ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ μ.real A := measureReal_nonneg
  have h4 : 0 ≤ ν.real A := measureReal_nonneg
  rw [abs_le]; constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_349136.main := by
  intro X _ _ _ _ _ ε δ hε hδ0 hδ1
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  set c := ENNReal.ofReal (1 - δ)
  set c' := ENNReal.ofReal δ
  have hcc : c + c' = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hδ0, sub_add_cancel, ENNReal.ofReal_one]
  let K := mo349136_K c c' x0
  have hK : IsMarkovKernel K := ⟨fun x => ⟨by
    show mo349136_K c c' x0 x Set.univ = 1
    rw [mo349136_K_apply, measure_univ, measure_univ, mul_one, mul_one, hcc]⟩⟩
  -- real values
  have hreal : ∀ (μ : Measure X) [IsProbabilityMeasure μ] (A : Set X), MeasurableSet A →
      (K ∘ₘ μ).real A = (1 - δ) * μ.real A + δ * (Measure.dirac x0).real A := by
    intro μ _ A hA
    rw [measureReal_def, mo349136_comp c c' x0 μ A hA, ENNReal.toReal_add, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hδ0]
    · rfl
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  refine ⟨K, hK, ?_, ?_, ?_, ?_⟩
  · intro x
    show mo349136_K c c' x0 x _ ≤ _
    rw [mo349136_K_apply, Measure.dirac_apply, Set.indicator_of_notMem (by simp [hε.le]),
      mul_zero, zero_add]
    calc c' * Measure.dirac x0 _ ≤ c' * 1 := by gcongr; exact prob_le_one
      _ = c' := mul_one _
  · intro μ ν _ _
    unfold tv
    have hne : Nonempty {s : Set X // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
    apply ciSup_le
    rintro ⟨A, hA⟩
    rw [hreal μ A hA, hreal ν A hA]
    have : (1 - δ) * μ.real A + δ * (Measure.dirac x0).real A -
        ((1 - δ) * ν.real A + δ * (Measure.dirac x0).real A) = (1 - δ) * (μ.real A - ν.real A) := by
      ring
    rw [this, abs_mul, abs_of_nonneg (by linarith)]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact le_ciSup (f := fun A : {s : Set X // MeasurableSet s} => |μ.real A - ν.real A|)
      (mo349136_bdd μ ν) ⟨A, hA⟩
  · intro x y
    unfold tv
    have hne : Nonempty {s : Set X // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
    apply ciSup_le
    rintro ⟨A, hA⟩
    have hx : ∀ z : X, (K z).real A = (1 - δ) * (Measure.dirac z).real A +
        δ * (Measure.dirac x0).real A := by
      intro z
      show (mo349136_K c c' x0 z).real A = _
      rw [measureReal_def, mo349136_K_apply, ENNReal.toReal_add, ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hδ0]
      · rfl
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    simp only
    rw [hx, hx]
    have : (1 - δ) * (Measure.dirac x).real A + δ * (Measure.dirac x0).real A -
        ((1 - δ) * (Measure.dirac y).real A + δ * (Measure.dirac x0).real A) =
        (1 - δ) * ((Measure.dirac x).real A - (Measure.dirac y).real A) := by ring
    rw [this, abs_mul, abs_of_nonneg (by linarith)]
    have h1 : (Measure.dirac x).real A ≤ 1 := measureReal_le_one
    have h2 : (Measure.dirac y).real A ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ (Measure.dirac x).real A := measureReal_nonneg
    have h4 : 0 ≤ (Measure.dirac y).real A := measureReal_nonneg
    have : |(Measure.dirac x).real A - (Measure.dirac y).real A| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith
  · intro hδ
    refine ⟨id, measurable_id, ?_, fun x => by simp [hε.le]⟩
    ext x s hs
    show mo349136_K c c' x0 x s = _
    rw [mo349136_K_apply, Kernel.deterministic_apply]
    simp [c, c', hδ]
