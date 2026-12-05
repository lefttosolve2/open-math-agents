import OMAStatements.S_mo_471236
import Mathlib

/-!
The kernel `K y` is the image of `ρ` under the section `z ↦ g (y, z)`. Each claim is a direct
computation: `F ∘ g = Prod.fst` gives the first marginal, `Measure.prod_apply` gives the
disintegration formula, the fibre identity gives `K y (F ⁻¹' {y}) = 1`, and continuity in `y`
follows from dominated convergence since `f` is bounded and `y ↦ g (y, z)` is continuous.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_471236.main := by
  intro X Y Z _ _ _ _ _ _ _ _ _ ν ρ _ _ F hF g hg hcont hFg
  have hsec : ∀ y, Measurable (fun z => g (y, z)) := fun y => hg.comp measurable_prodMk_left
  have h1 : ((ν.prod ρ).map g).map F = ν := by
    rw [Measure.map_map hF hg]
    have e : F ∘ g = Prod.fst := funext fun p => hFg p.1 p.2
    rw [e, Measure.map_fst_prod, measure_univ, one_smul]
  have h2 : ∀ A, MeasurableSet A → Measurable (fun y => (ρ.map (fun z => g (y, z))) A) ∧
      ((ν.prod ρ).map g) A = ∫⁻ y, (ρ.map (fun z => g (y, z))) A ∂ν := by
    intro A hA
    have e : (fun y => (ρ.map fun z => g (y, z)) A) = fun y => ρ (Prod.mk y ⁻¹' (g ⁻¹' A)) :=
      funext fun y => Measure.map_apply (hsec y) hA
    rw [e, Measure.map_apply hg hA, Measure.prod_apply (hg hA)]
    exact ⟨measurable_measure_prodMk_left (hg hA), rfl⟩
  have h3 : ∀ y, (ρ.map (fun z => g (y, z))) (F ⁻¹' {y}) = 1 := by
    intro y
    rw [Measure.map_apply (hsec y) (hF (measurableSet_singleton y))]
    have e : (fun z => g (y, z)) ⁻¹' (F ⁻¹' {y}) = Set.univ := by
      ext z
      simp [hFg]
    rw [e, measure_univ]
  have h4 : ∀ f : BoundedContinuousFunction X ℝ,
      Continuous fun y => ∫ x, f x ∂(ρ.map (fun z => g (y, z))) := by
    intro f
    have e : (fun y => ∫ x, f x ∂(ρ.map (fun z => g (y, z)))) =
        fun y => ∫ z, f (g (y, z)) ∂ρ :=
      funext fun y => integral_map (hsec y).aemeasurable f.continuous.aestronglyMeasurable
    rw [e]
    exact continuous_of_dominated (bound := fun _ => ‖f‖)
      (fun y => (f.continuous.measurable.comp (hsec y)).aestronglyMeasurable)
      (fun _ => Filter.Eventually.of_forall fun _ => f.norm_coe_le_norm _)
      (integrable_const _) (Filter.Eventually.of_forall fun z => f.continuous.comp (hcont z))
  exact ⟨h1, h2, h3, h4⟩
