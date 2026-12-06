import OMAStatements.S_mo_72978
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_72978
namespace OMA.P_mo_72978


variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [PolishSpace G] [MeasurableMul₂ G] [MeasurableInv G]

private theorem countablyGen : MeasurableSpace.CountableOrCountablyGenerated G G := by
  infer_instance

private theorem measurableInvMul :
    Measurable (fun p : G × G => p.1⁻¹ * p.2) := by
  fun_prop

noncomputable def κ (P : Measure G) : Kernel G G :=
  ((Kernel.id : Kernel G G).prod (Kernel.const G P)).map (fun p : G × G => p.1⁻¹ * p.2)

noncomputable def η (P : Measure G) : Kernel G G := Kernel.const G P

private theorem κ_finite (P : Measure G) [IsProbabilityMeasure P] :
    IsFiniteKernel (κ P) := by
  dsimp [κ]
  infer_instance

private theorem η_finite (P : Measure G) [IsProbabilityMeasure P] :
    IsFiniteKernel (η P) := by
  dsimp [η]
  infer_instance

private theorem κ_apply (P : Measure G) [IsProbabilityMeasure P] (x : G) :
    κ P x = Measure.map (fun y : G => x⁻¹ * y) P := by
  rw [κ, Kernel.map_apply ((Kernel.id : Kernel G G).prod (Kernel.const G P)) measurableInvMul x, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map]
  · rfl
  · fun_prop
  · fun_prop

private theorem η_apply (P : Measure G) (x : G) : η P x = P := by
  exact Kernel.const_apply P x

private theorem parametric_rn (P : Measure G) [IsProbabilityMeasure P]
    (hleft : ∀ x : G, Measure.map (fun y : G => x⁻¹ * y) P ≪ P) :
    ∃ Φ : G × G → ℝ,
      (∀ p, 0 ≤ Φ p) ∧ Measurable Φ ∧
      ∀ x : G, (fun y : G => Φ (x, y)) =ᵐ[P]
        (fun y : G => ((Measure.map (fun z : G => x⁻¹ * z) P).rnDeriv P y).toReal) := by
  letI : IsFiniteKernel (κ P) := κ_finite P
  letI : IsFiniteKernel (η P) := η_finite P
  letI : MeasurableSpace.CountableOrCountablyGenerated G G := countablyGen
  let Φ : G × G → ℝ := fun p => ((κ P).rnDeriv (η P) p.1 p.2).toReal
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro p
    exact ENNReal.toReal_nonneg
  · exact (Kernel.measurable_rnDeriv (κ P) (η P)).ennreal_toReal
  · intro x
    have h := (Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ P) (η := η P) (a := x))
    rw [η_apply P x, κ_apply P x] at h
    filter_upwards [h] with y hy
    exact congrArg ENNReal.toReal hy

end OMA.P_mo_72978

open OMA.P_mo_72978 in

theorem OMA.solution : type_of% @OMA.S_mo_72978.main := by
  intro G _ _ _ _ _ _ _ P _ hleft hright
  obtain ⟨Φ, hnonneg, hmeas, heq⟩ := parametric_rn P (fun x => hleft x)
  refine ⟨Φ, hnonneg, hmeas, ?_⟩
  intro x
  exact heq x
