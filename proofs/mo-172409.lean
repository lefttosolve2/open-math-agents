import OMAStatements.S_mo_172409
import Mathlib

/-!
The sampled hull equals the hull H of S exactly when every point of S that is an extreme point
of H is drawn and every point outside H is omitted (points of H that are not extreme points are
unrestricted): the extreme points of a convex hull lie in the generating set, and H is the convex
hull of its finitely many extreme points (Krein-Milman). This event is an intersection of events
each depending on one draw, so by independence its probability is the product of the factors
p, 1 - p and 1.
-/

open MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_172409.main := by
  classical
  intro V Ω _ _ loc hinj μ _ draw p hmeas hind hp S H
  let A : V → Set Bool := fun i => if loc i ∈ H.extremePoints ℝ then {true}
    else if loc i ∉ H then {false} else Set.univ
  have hHfin : (loc '' (S : Set V)).Finite := S.finite_toSet.image loc
  have hext : H.extremePoints ℝ ⊆ loc '' (S : Set V) := extremePoints_convexHull_subset
  have hKM : convexHull ℝ (H.extremePoints ℝ) = H := by
    have h1 : closure (convexHull ℝ (H.extremePoints ℝ)) = H :=
      closure_convexHull_extremePoints (hHfin.isCompact_convexHull (𝕜 := ℝ))
        (convex_convexHull ℝ _)
    rw [((hHfin.subset hext).isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at h1
    exact h1
  have hset : {ω | OMA.S_mo_172409.sampleHull loc draw ω = H} = ⋂ i, draw i ⁻¹' A i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, OMA.S_mo_172409.sampleHull]
    constructor
    · intro hω i
      simp only [A]
      by_cases h1 : loc i ∈ H.extremePoints ℝ
      · rw [if_pos h1]
        rw [← hω] at h1
        obtain ⟨j, hj, hji⟩ := extremePoints_convexHull_subset h1
        rw [← hinj hji]
        exact hj
      · rw [if_neg h1]
        by_cases h2 : loc i ∈ H
        · rw [if_neg (not_not.mpr h2)]
          exact Set.mem_univ _
        · rw [if_pos h2]
          cases hd : draw i ω
          · exact Set.mem_singleton _
          · exact (h2 (by rw [← hω]; exact subset_convexHull ℝ _ ⟨i, hd, rfl⟩)).elim
    · intro hω
      have hin : ∀ j, draw j ω = true → loc j ∈ H := by
        intro j hj
        by_contra hjH
        have h3 := hω j
        simp only [A, if_neg (fun h => hjH (extremePoints_subset h)), if_pos hjH,
          Set.mem_singleton_iff] at h3
        rw [hj] at h3
        exact Bool.noConfusion h3
      apply Set.Subset.antisymm
      · exact convexHull_min (by rintro _ ⟨j, hj, rfl⟩; exact hin j hj) (convex_convexHull ℝ _)
      · rw [← hKM]
        apply convexHull_mono
        intro x hx
        obtain ⟨i, -, rfl⟩ := hext hx
        have h3 := hω i
        simp only [A, if_pos hx] at h3
        exact ⟨i, h3, rfl⟩
  have hA : ∀ i, MeasurableSet[(inferInstance : MeasurableSpace Bool).comap (draw i)]
      (draw i ⁻¹' A i) := fun i => ⟨A i, MeasurableSet.of_discrete, rfl⟩
  rw [hset, measureReal_def, hind.meas_iInter hA, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← measureReal_def]
  simp only [A]
  by_cases h1 : loc i ∈ H.extremePoints ℝ
  · rw [if_pos h1, if_pos h1]
    exact hp i
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : loc i ∈ H
    · rw [if_neg (not_not.mpr h2), if_neg (not_not.mpr h2), Set.preimage_univ, probReal_univ]
    · rw [if_pos h2, if_pos h2]
      have hc : draw i ⁻¹' {false} = (draw i ⁻¹' {true})ᶜ := by
        ext ω
        simp
      rw [hc, measureReal_compl ((hmeas i) (measurableSet_singleton true)), probReal_univ, hp i]
