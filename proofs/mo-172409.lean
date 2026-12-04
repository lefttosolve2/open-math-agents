import OMAStatements.S_mo_172409

namespace OMA.X_mo_172409
open MeasureTheory ProbabilityTheory Set OMA.S_mo_172409

abbrev P2 := EuclideanSpace ℝ (Fin 2)

theorem hull_ext (F : Set P2) (hF : F.Finite) :
    convexHull ℝ ((convexHull ℝ F).extremePoints ℝ) = convexHull ℝ F := by
  have hfin : ((convexHull ℝ F).extremePoints ℝ).Finite :=
    hF.subset extremePoints_convexHull_subset
  have h1 := closure_convexHull_extremePoints (hF.isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ F)
  rwa [(hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at h1

theorem hull_eq_iff (F T : Set P2) (hF : F.Finite) :
    convexHull ℝ T = convexHull ℝ F ↔
      ((convexHull ℝ F).extremePoints ℝ ⊆ T ∧ T ⊆ convexHull ℝ F) := by
  constructor
  · intro h
    refine ⟨?_, h ▸ subset_convexHull ℝ T⟩
    rw [← h]; exact extremePoints_convexHull_subset
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · exact convexHull_min h2 (convex_convexHull ℝ F)
    · rw [← hull_ext F hF]; exact convexHull_mono h1

end OMA.X_mo_172409

open MeasureTheory ProbabilityTheory Set OMA.S_mo_172409 OMA.X_mo_172409 in
open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_172409.main := by
  intro V Ω _ _ loc hinj μ _ draw p hmeas hind hp S
  intro H
  have hF : (loc '' (S : Set V)).Finite := (S.finite_toSet).image loc
  let A : V → Set Bool := fun i => if loc i ∈ H.extremePoints ℝ then {true}
    else if loc i ∉ H then {false} else univ
  have hext : H.extremePoints ℝ ⊆ range loc :=
    extremePoints_convexHull_subset.trans (image_subset_range _ _)
  have hev : {ω | sampleHull loc draw ω = H} = ⋂ i, draw i ⁻¹' A i := by
    ext ω
    simp only [mem_setOf_eq, sampleHull, mem_iInter, mem_preimage]
    rw [hull_eq_iff _ _ hF]
    constructor
    · rintro ⟨h1, h2⟩ i
      simp only [A]
      by_cases he : loc i ∈ H.extremePoints ℝ
      · rw [if_pos he]
        obtain ⟨j, hj, hji⟩ := h1 he
        rw [hinj hji] at hj; exact hj
      · rw [if_neg he]
        by_cases hH : loc i ∉ H
        · rw [if_pos hH, mem_singleton_iff]
          by_contra hc
          rw [Bool.not_eq_false] at hc
          exact hH (h2 ⟨i, hc, rfl⟩)
        · rw [if_neg hH]; exact mem_univ _
    · intro h
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := hext hx
        have := h i
        simp only [A] at this
        rw [if_pos hx, mem_singleton_iff] at this
        exact ⟨i, this, rfl⟩
      · rintro _ ⟨i, hi, rfl⟩
        by_contra hc
        have := h i
        have hne : loc i ∉ H.extremePoints ℝ := fun h' => hc (extremePoints_subset h')
        simp only [A] at this
        rw [if_neg hne, if_pos hc, mem_singleton_iff] at this
        have hi' : draw i ω = true := hi
        rw [this] at hi'
        exact Bool.false_ne_true hi'
  rw [hev, measureReal_def, hind.meas_iInter (fun i => ⟨A i, (Set.toFinite _).measurableSet, rfl⟩),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← measureReal_def]
  simp only [A]
  by_cases he : loc i ∈ H.extremePoints ℝ
  · rw [if_pos he, if_pos he]; exact hp i
  · rw [if_neg he, if_neg he]
    by_cases hH : loc i ∉ H
    · rw [if_pos hH, if_pos hH]
      have hc : draw i ⁻¹' {false} = (draw i ⁻¹' {true})ᶜ := by
        ext ω; simp
      rw [hc, measureReal_compl ((hmeas i) (measurableSet_singleton _)), probReal_univ, hp i]
    · rw [if_neg hH, if_neg hH, preimage_univ, probReal_univ]
