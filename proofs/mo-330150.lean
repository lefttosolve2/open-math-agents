import OMAStatements.S_mo_330150

/-!
# Proof of mo-330150: Testing for a projection between bounded convex polytopes

We prove the equivalence between the existence of a surjective linear projection
`L : Vec c →ₗ[ℝ] Vec b` mapping `hull r` onto `hull q`, and the existence of a
generator assignment `σ : Fin nq → Fin nr` together with a matrix
`M : Matrix (Fin b) (Fin c) ℝ` satisfying the target half-space inequalities on
every source generator `r i` and sending `r (σ j)` to `q j`.
-/

open Set OMA.S_mo_330150

theorem OMA.solution : type_of% @OMA.S_mo_330150.main := by
  intro a b c nr nq nh _ _ r q normal bound P π₁ π₂ _ _ hq_ext hq_span hq_half
  constructor
  · rintro ⟨L, _, hL⟩
    have h_ex : ∀ j, ∃ i, L (r i) = q j := by
      intro j
      have h1 : q j ∈ (convexHull ℝ (L '' range r)).extremePoints ℝ := by
        rw [← LinearMap.image_convexHull, ← hull, hL]
        exact hq_ext j
      rcases extremePoints_convexHull_subset h1 with ⟨_, ⟨i, rfl⟩, hxi⟩
      exact ⟨i, hxi⟩
    refine ⟨fun j => (h_ex j).choose, LinearMap.toMatrix' L, ?_, ?_⟩
    · intro i h
      have hi : (LinearMap.toMatrix' L).mulVec (r i) ∈ hull q := by
        rw [LinearMap.toMatrix'_mulVec, ← hL]
        exact ⟨r i, subset_convexHull ℝ (range r) ⟨i, rfl⟩, rfl⟩
      exact (hq_half _).mp hi h
    · intro j
      rw [LinearMap.toMatrix'_mulVec]
      exact (h_ex j).choose_spec
  · rintro ⟨σ, M, hM_half, hM_vert⟩
    let L : Vec c →ₗ[ℝ] Vec b := Matrix.toLin' M
    refine ⟨L, ?_, ?_⟩
    · rw [← LinearMap.range_eq_top, ← top_le_iff, ← hq_span, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨r (σ j), by rw [Matrix.toLin'_apply, hM_vert]⟩
    · apply Set.Subset.antisymm
      · rw [hull, LinearMap.image_convexHull]
        refine convexHull_min ?_ (convex_convexHull ℝ (range q))
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        rw [hq_half]
        intro h
        rw [Matrix.toLin'_apply]
        exact hM_half i h
      · refine convexHull_min ?_ ((convex_convexHull ℝ (range r)).linear_image L)
        rintro _ ⟨j, rfl⟩
        exact ⟨r (σ j), subset_convexHull ℝ (range r) ⟨σ j, rfl⟩,
          by rw [Matrix.toLin'_apply, hM_vert]⟩
