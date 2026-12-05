import OMAStatements.S_mo_172409

open MeasureTheory ProbabilityTheory Set

namespace OMA.Aux

lemma hull_eq_iff {V : Type*} [Finite V] (loc : V → EuclideanSpace ℝ (Fin 2))
    (hinj : Function.Injective loc) (S T : Set V) :
    convexHull ℝ (loc '' T) = convexHull ℝ (loc '' S) ↔
      ∀ i, (loc i ∈ (convexHull ℝ (loc '' S)).extremePoints ℝ → i ∈ T) ∧
        (loc i ∉ convexHull ℝ (loc '' S) → i ∉ T) := by
  set H := convexHull ℝ (loc '' S) with hH
  constructor
  · intro h i
    refine ⟨fun hi => ?_, fun hi hT => hi ?_⟩
    · rw [← h] at hi
      obtain ⟨j, hj, hji⟩ := extremePoints_convexHull_subset hi
      rwa [← hinj hji]
    · rw [← h]; exact subset_convexHull ℝ _ ⟨i, hT, rfl⟩
  · intro h
    apply Set.Subset.antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨i, hi, rfl⟩
      by_contra hc
      exact (h i).2 hc hi
    · have hfin : (loc '' S).Finite := (Set.toFinite S).image loc
      have hcomp : IsCompact H := hfin.isCompact_convexHull (𝕜 := ℝ)
      have hE : H.extremePoints ℝ ⊆ loc '' T := by
        intro x hx
        obtain ⟨j, -, rfl⟩ := extremePoints_convexHull_subset hx
        exact ⟨j, (h j).1 hx, rfl⟩
      have hEfin : (H.extremePoints ℝ).Finite :=
        hfin.subset extremePoints_convexHull_subset
      have := closure_convexHull_extremePoints hcomp (convex_convexHull ℝ _)
      rw [(hEfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at this
      rw [← this]
      exact convexHull_mono hE

end OMA.Aux

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_172409.main := by
  intro V Ω _ _ loc hinj μ _ draw p hmeas hind hp S
  dsimp only
  have key := OMA.Aux.hull_eq_iff loc hinj (S : Set V)
  generalize convexHull ℝ (loc '' (S : Set V)) = H at key ⊢
  let sets : V → Set Bool := fun i =>
    if loc i ∈ H.extremePoints ℝ then {true} else if loc i ∉ H then {false} else univ
  have hev : {ω | OMA.S_mo_172409.sampleHull loc draw ω = H} =
      ⋂ i ∈ (Finset.univ : Finset V), draw i ⁻¹' sets i := by
    ext ω
    simp only [mem_ofPred_eq, OMA.S_mo_172409.sampleHull]
    rw [key]
    simp only [Finset.mem_univ, iInter_true, mem_iInter, mem_preimage, sets]
    apply forall_congr'
    intro i
    by_cases h1 : loc i ∈ H.extremePoints ℝ
    · have h2 : loc i ∈ H := extremePoints_subset h1
      rw [if_pos h1]; simp [h1, h2]
    · by_cases h2 : loc i ∈ H
      · rw [if_neg h1, if_neg (not_not.mpr h2)]; simp [h1, h2]
      · rw [if_neg h1, if_pos h2]; simp [h1, h2]
  rw [hev, measureReal_def,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ
      (fun i _ => MeasurableSet.of_discrete),
    ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  have hfalse : μ.real (draw i ⁻¹' {false}) = 1 - p := by
    have : draw i ⁻¹' {false} = (draw i ⁻¹' {true})ᶜ := by
      ext ω; simp
    rw [this, measureReal_compl ((hmeas i) MeasurableSet.of_discrete), hp i, probReal_univ]
  by_cases h1 : loc i ∈ H.extremePoints ℝ
  · have hs : sets i = {true} := by simp only [sets]; rw [if_pos h1]
    rw [hs, if_pos h1, ← hp i]; rfl
  · by_cases h2 : loc i ∈ H
    · have hs : sets i = univ := by simp only [sets]; rw [if_neg h1, if_neg (not_not.mpr h2)]
      rw [hs, if_neg h1, if_neg (not_not.mpr h2), preimage_univ, measure_univ]; rfl
    · have hs : sets i = {false} := by simp only [sets]; rw [if_neg h1, if_pos h2]
      rw [hs, if_neg h1, if_pos h2, ← hfalse]; rfl
