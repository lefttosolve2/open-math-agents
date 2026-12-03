import OMAStatements.S_mo_102080
import Mathlib

namespace OMA.X102080
open MeasureTheory

theorem normToLp {G H : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure G) [IsFiniteMeasure μ] (f : C(G, H)) :
    ‖ContinuousMap.toLp (E := H) 2 μ ℝ f‖ = (eLpNorm f 2 μ).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) f)]

end OMA.X102080

open MeasureTheory OMA.X102080 in
theorem OMA.solution : type_of% @OMA.S_mo_102080.main := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ B hB hBc _ _ hAff
  let μ : Measure G := Measure.haar
  let Fc : C(B × G, H) := ⟨fun p => ((p.2⁻¹ • p.1 : B) : H),
    continuous_subtype_val.comp (continuous_snd.inv.smul continuous_fst)⟩
  let F : B → C(G, H) := fun x => Fc.curry x
  have hF : ∀ x g, F x g = ((g⁻¹ • x : B) : H) := fun x g => rfl
  let e : B → Lp H 2 μ := fun x => ContinuousMap.toLp (E := H) 2 μ ℝ (F x)
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · exact (ContinuousMap.toLp (E := H) 2 μ ℝ).continuous.comp Fc.curry.continuous
  · intro x y hxy
    have h0 := (ContinuousMap.toLp_injective (μ := μ) (𝕜 := ℝ) (p := 2)) hxy
    have h1 := congrArg (fun f : C(G, H) => f 1) h0
    simp only [hF, inv_one, one_smul] at h1
    exact Subtype.ext h1
  · intro x y z a b ha hb hab hz
    have hFz : F z = a • F x + b • F y := by
      ext g
      simp only [hF, ContinuousMap.add_apply, ContinuousMap.smul_apply]
      exact hAff g⁻¹ x y z a b ha hb hab hz
    show ContinuousMap.toLp (E := H) 2 μ ℝ (F z) =
      a • ContinuousMap.toLp (E := H) 2 μ ℝ (F x) + b • ContinuousMap.toLp (E := H) 2 μ ℝ (F y)
    rw [hFz, map_add, map_smul, map_smul]
  · intro h x y
    show dist (ContinuousMap.toLp (E := H) 2 μ ℝ (F (h • x)))
        (ContinuousMap.toLp (E := H) 2 μ ℝ (F (h • y))) =
      dist (ContinuousMap.toLp (E := H) 2 μ ℝ (F x)) (ContinuousMap.toLp (E := H) 2 μ ℝ (F y))
    rw [dist_eq_norm, dist_eq_norm, ← map_sub (ContinuousMap.toLp (E := H) 2 μ ℝ),
      ← map_sub (ContinuousMap.toLp (E := H) 2 μ ℝ), normToLp, normToLp]
    congr 1
    have hcomp : ⇑(F (h • x) - F (h • y)) = ⇑(F x - F y) ∘ (fun g => h⁻¹ * g) := by
      funext g
      simp only [ContinuousMap.sub_apply, Function.comp_apply, hF, mul_inv_rev, inv_inv, mul_smul]
    rw [hcomp]
    exact eLpNorm_comp_measurePreserving (F x - F y).continuous.aestronglyMeasurable
      (measurePreserving_mul_left μ h⁻¹)
