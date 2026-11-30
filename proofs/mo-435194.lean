import OMAStatements.S_mo_435194

open OMA.S_mo_435194
open scoped BigOperators

open Set
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_435194.main := by
  intro n H _ _ ρ _
  let d := Module.finrank ℝ ρ.invariants
  refine ⟨d, ?_, ?_⟩
  · have hcard : (Nat.card H : ℝ) ≠ 0 := by
      rw [Nat.cast_ne_zero, Fintype.card_eq_nat_card.symm]
      exact Fintype.card_ne_zero
    let := invertibleOfNonzero hcard
    exact (Representation.card_inv_mul_sum_char_eq_finrank ρ).symm
  let e : ρ.invariants ≃ₜ (Fin d → ℝ) :=
    (Module.finBasis ℝ ρ.invariants).equivFun.toContinuousLinearEquiv.toHomeomorph
  let B : Set ρ.invariants := Metric.closedBall 0 1
  let S := e '' B
  have hScompact : IsCompact S := (isCompact_closedBall _ _).image e.continuous
  have hSconvex : Convex ℝ S := by
    exact (convex_closedBall (0 : ρ.invariants) 1).linear_image
      (Module.finBasis ℝ ρ.invariants).equivFun.toLinearMap
  have hSinterior : (interior S).Nonempty := by
    refine ⟨e 0, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hopen := e.isOpenMap _ (Metric.isOpen_ball (x := (0 : ρ.invariants)) (ε := 1))
    refine Filter.mem_of_superset (hopen.mem_nhds (mem_image_of_mem e ?_)) ?_
    · simp
    · exact image_mono Metric.ball_subset_closedBall
  obtain ⟨g, _, hg, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hSconvex hSinterior
      hScompact.isBounded
  rw [hScompact.isClosed.closure_eq] at hg
  exact ⟨(e.isEmbedding.homeomorphImage B).trans
    ((g.isEmbedding.homeomorphImage S).trans (Homeomorph.setCongr hg))⟩
