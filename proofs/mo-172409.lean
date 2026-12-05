import OMAStatements.S_mo_172409
import Mathlib

namespace OMAaux172409

open MeasureTheory ProbabilityTheory Set

/-- The convex hull of a finite set is the convex hull of its extreme points. -/
lemma hull_extreme {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E)
    (hA : A.Finite) :
    convexHull ℝ ((convexHull ℝ A).extremePoints ℝ) = convexHull ℝ A := by
  have hfin : ((convexHull ℝ A).extremePoints ℝ).Finite :=
    hA.subset extremePoints_convexHull_subset
  have h := closure_convexHull_extremePoints (hA.isCompact_convexHull ℝ) (convex_convexHull ℝ A)
  rwa [(hfin.isClosed_convexHull ℝ).closure_eq] at h

/-- The hull of the drawn points is `H` iff every extreme point of `H` is drawn and no point
outside `H` is drawn. -/
lemma event_iff {V : Type*} (loc : V → EuclideanSpace ℝ (Fin 2)) (hinj : Function.Injective loc)
    (S : Finset V) (D : Set V) :
    convexHull ℝ (loc '' D) = convexHull ℝ (loc '' (S : Set V)) ↔
      (∀ i, loc i ∈ (convexHull ℝ (loc '' (S : Set V))).extremePoints ℝ → i ∈ D) ∧
      (∀ i, loc i ∉ convexHull ℝ (loc '' (S : Set V)) → i ∉ D) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi hiD => hi ?_⟩
    · rw [← h] at hi
      obtain ⟨j, hj, hji⟩ := extremePoints_convexHull_subset hi
      rwa [← hinj hji]
    · rw [← h]
      exact subset_convexHull ℝ _ (mem_image_of_mem loc hiD)
  · rintro ⟨h1, h2⟩
    apply Subset.antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨i, hi, rfl⟩
      by_contra hc
      exact h2 i hc hi
    · rw [← hull_extreme _ (S.finite_toSet.image loc)]
      apply convexHull_mono
      intro x hx
      obtain ⟨j, hj, rfl⟩ := extremePoints_convexHull_subset hx
      exact ⟨j, h1 j hx, rfl⟩

end OMAaux172409

open MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_172409.main := by
  classical
  intro V Ω _ _ loc hinj μ _ draw p hmeas hindep hp S H
  have hHdef : H = convexHull ℝ (loc '' (S : Set V)) := rfl
  clear_value H
  have hev : {ω | OMA.S_mo_172409.sampleHull loc draw ω = H} =
      ⋂ i, draw i ⁻¹' (if loc i ∈ H.extremePoints ℝ then {true}
        else if loc i ∉ H then {false} else Set.univ) := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter, mem_preimage]
    unfold OMA.S_mo_172409.sampleHull
    rw [hHdef, OMAaux172409.event_iff loc hinj S]
    constructor
    · rintro ⟨h1, h2⟩ i
      split_ifs with ha hb
      · exact h1 i ha
      · trivial
      · have h3 : ¬ (draw i ω = true) := h2 i hb
        rw [mem_singleton_iff]
        exact Bool.eq_false_iff.mpr h3
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have h3 := h i
        rw [if_pos hi] at h3
        exact h3
      · have h3 := h i
        have hne : loc i ∉ (convexHull ℝ (loc '' (S : Set V))).extremePoints ℝ :=
          fun hc => hi (extremePoints_subset hc)
        rw [if_neg hne, if_pos hi] at h3
        simpa using h3
  rw [hev, measureReal_def, hindep.meas_iInter (fun i => ⟨_, .of_discrete, rfl⟩),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← measureReal_def]
  split_ifs with ha hb
  · exact hp i
  · rw [preimage_univ]
    simp
  · have hc : draw i ⁻¹' {false} = (draw i ⁻¹' {true})ᶜ := by
      ext ω
      simp
    rw [hc, probReal_compl_eq_one_sub (hmeas i (measurableSet_singleton _)), hp i]
