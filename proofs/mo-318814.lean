import OMAStatements.S_mo_318814
import Mathlib

namespace OMA.P_mo_318814

open MeasureTheory ProbabilityTheory OMA.S_mo_318814
open scoped NNReal

universe u

/-- The process that is one at time one and zero otherwise. -/
noncomputable def X (Ω : Type u) : ℝ≥0 → Ω → ℝ := fun t _ => if t = 1 then 1 else 0

lemma ae_eq (Ω : Type u) (s T : ℝ≥0) (k : ℕ) (ω : Ω) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Set.Icc (s : ℝ) (T : ℝ))),
      (X Ω (Real.toNNReal t) ω) ^ k = (0 : ℝ) ^ k := by
  apply ae_restrict_of_ae
  have h := (Set.countable_singleton (1 : ℝ)).ae_notMem volume
  filter_upwards [h] with t ht
  have : Real.toNNReal t ≠ 1 := by
    intro h1
    exact ht (Real.toNNReal_eq_one.mp h1)
  simp [X, this]

lemma pI_eq (Ω : Type u) (s T : ℝ≥0) (k : ℕ) :
    powerIntegral (X Ω) s T k = powerIntegral (fun _ _ => (0 : ℝ)) s T k := by
  funext ω
  exact integral_congr_ae (ae_eq Ω s T k ω)

lemma moments (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℝ≥0 → Ω → ℝ)
    (hZ : ∀ (s T : ℝ≥0) (k : ℕ) (ω : Ω), ∀ᵐ t : ℝ ∂(volume.restrict (Set.Icc (s : ℝ) (T : ℝ))),
      (Z (Real.toNNReal t) ω) ^ k = (0 : ℝ) ^ k) : momentsExist μ Z := by
  intro s T _ k
  refine ⟨Filter.Eventually.of_forall fun ω => ?_, ?_⟩
  · have hc : IntegrableOn (fun _ : ℝ => (0 : ℝ) ^ k) (Set.Icc (s : ℝ) (T : ℝ)) volume :=
      integrableOn_const (by simp)
    exact hc.congr (Filter.EventuallyEq.symm (hZ s T k ω))
  · have : powerIntegral Z s T k
        = fun _ => ∫ _ in Set.Icc (s : ℝ) (T : ℝ), (0 : ℝ) ^ k := by
      funext ω
      exact integral_congr_ae (hZ s T k ω)
    rw [this]
    exact integrable_const _

end OMA.P_mo_318814

open MeasureTheory ProbabilityTheory OMA.S_mo_318814 OMA.P_mo_318814 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_318814.main) := by
  intro h
  let F : @Filtration PUnit NNReal _ ⊤ := Filtration.const NNReal ⊤ le_rfl
  have hRC : F.IsRightContinuous := ⟨fun i => (Filtration.rightCont F).le i⟩
  have key := @h PUnit ⊤ (@Measure.dirac PUnit ⊤ PUnit.unit)
    (@Measure.dirac.isProbabilityMeasure PUnit ⊤ PUnit.unit) F F (X PUnit) (fun _ _ => 0)
    le_rfl hRC (fun _ _ _ => trivial)
    (fun t => @measurable_const _ _ _ ⊤ _)
    (fun t => @measurable_const _ _ _ ⊤ _)
    (@moments PUnit ⊤ _ (@Measure.dirac.isProbabilityMeasure PUnit ⊤ PUnit.unit) _
      (fun s T k ω => ae_eq PUnit s T k ω))
    (@moments PUnit ⊤ _ (@Measure.dirac.isProbabilityMeasure PUnit ⊤ PUnit.unit) _
      (fun s T k ω => Filter.Eventually.of_forall fun _ => rfl))
    (fun s T _ k => by rw [pI_eq]) 1
  have hne : (ae (@Measure.dirac PUnit ⊤ PUnit.unit)).NeBot :=
    @ae_neBot _ ⊤ _ |>.mpr (@IsProbabilityMeasure.ne_zero _ ⊤ _
      (@Measure.dirac.isProbabilityMeasure PUnit ⊤ PUnit.unit))
  obtain ⟨ω, hω⟩ := key.exists
  simp [X] at hω
