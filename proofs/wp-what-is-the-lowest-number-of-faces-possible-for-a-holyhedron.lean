import OMAStatements.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron

namespace OMAW4H
open OMA.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron

theorem hole_frontier_sub (p : AffineSubspace ℝ E) (s c : Set E)
    (hsub : c ⊆ p \ s)
    (hconn : IsConnected c)
    (hmax : ∀ d : Set E, IsConnected d → d ⊆ p \ s → c ⊆ d → d = c) :
    frontierIn p c ⊆ frontierIn p s := by
  intro x hx
  simp only [frontierIn, closureIn, interiorIn, Set.mem_sdiff, Set.mem_inter_iff,
    Set.mem_ofPred_eq, SetLike.mem_coe] at hx ⊢
  obtain ⟨⟨hxcl, hxp⟩, hxni⟩ := hx
  refine ⟨⟨?_, hxp⟩, ?_⟩
  · by_contra hxs
    apply hxni
    refine ⟨hxp, ?_⟩
    obtain ⟨ε, εpos, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hxs
    refine ⟨Metric.ball x ε, Metric.isOpen_ball, Metric.mem_ball_self εpos, ?_⟩
    have hBconn : IsConnected (Metric.ball x ε ∩ (p : Set E)) :=
      ((convex_ball x ε).inter p.convex).isConnected ⟨x, Metric.mem_ball_self εpos, hxp⟩
    have hBsub : Metric.ball x ε ∩ (p : Set E) ⊆ p \ s := fun y hy =>
      ⟨hy.2, fun hys => hball hy.1 (subset_closure hys)⟩
    obtain ⟨y, hyc, hyd⟩ := Metric.mem_closure_iff.mp hxcl ε εpos
    have hyB : y ∈ Metric.ball x ε ∩ (p : Set E) := ⟨Metric.mem_ball'.mpr hyd, (hsub hyc).1⟩
    have hUc : IsConnected (c ∪ (Metric.ball x ε ∩ (p : Set E))) :=
      ⟨⟨y, Or.inl hyc⟩, IsPreconnected.union y hyc hyB hconn.2 hBconn.2⟩
    have hU := hmax _ hUc (Set.union_subset hsub hBsub)
      Set.subset_union_left
    intro z hz
    rw [← hU]
    exact Or.inr hz
  · rintro ⟨-, U, hUo, hxU, hUs⟩
    obtain ⟨y, hyU, hyc⟩ := mem_closure_iff.mp hxcl U hUo hxU
    exact (hsub hyc).2 (hUs ⟨hyU, (hsub hyc).1⟩)

theorem face_false (f : Face) : False := by
  obtain ⟨c, hc⟩ := f.hasHole
  have hfb := f.holesFromBorder c hc
  obtain ⟨⟨hconn, hsub, hmax⟩, -, n, v, -, hsimple, hfr⟩ := hc
  have hx0 : v 0 ∈ frontierIn f.plane c := by
    rw [hfr]
    simp only [polygonalChain, Set.mem_iUnion]
    exact ⟨0, Finset.mem_range.mpr (by have := hsimple.1; omega), left_mem_segment ℝ _ _⟩
  have hmem : v 0 ∈ frontierIn f.plane c ∩ frontierIn f.plane f.set :=
    ⟨hx0, hole_frontier_sub f.plane f.set c hsub hconn hmax hx0⟩
  rw [hfb] at hmem
  exact hmem

end OMAW4H

open OMA.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron in
theorem OMA.disproof :
    ¬ (type_of% @OMA.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron.main) := by
  rintro ⟨k, ⟨-, P, -⟩, -⟩
  obtain ⟨K, hKc, hKcomp, hKint, -, hfr⟩ := P.body
  have hfr0 : frontier K = ∅ := by
    rw [hfr]
    ext x
    simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
    intro f _ _
    exact OMAW4H.face_false f
  have hclopen : IsClopen K := isClopen_iff_frontier_eq_empty.mpr hfr0
  have huniv : K = Set.univ := hclopen.eq_univ (hKint.mono interior_subset)
  rw [huniv] at hKcomp
  exact NormedSpace.unbounded_univ ℝ E hKcomp.isBounded
