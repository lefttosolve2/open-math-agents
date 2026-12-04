import OMAStatements.S_arxiv_2107_00311
import Mathlib

/-!
Zorn's lemma gives a maximal r-separated set S (a chain of separated sets has a separated
union). Two half-radius balls around distinct points of S are disjoint by the triangle
inequality, so S is countable in a separable space; maximality shows the r-balls cover M.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_00311.main := by
  intro M _ _ r hr
  obtain ⟨S, hS⟩ := zorn_subset {T : Set M | T.Pairwise (fun x y => r ≤ dist x y)}
    (fun c hcS hc => ⟨⋃₀ c, (Set.pairwise_sUnion hc.directedOn).2 (fun a ha => hcS ha),
      fun s hs => Set.subset_sUnion_of_mem hs⟩)
  have hMax : Maximal (fun T : Set M => T.Pairwise (fun x y => r ≤ dist x y)) S := hS
  have hdisj : S.PairwiseDisjoint (fun x => Metric.ball x (r / 2)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hz1 hz2
    have h1 := hMax.1 hx hy hxy
    have h2 := dist_triangle_left x y z
    rw [Metric.mem_ball] at hz1 hz2
    linarith
  refine ⟨S, hMax, ?_, ?_, hdisj⟩
  · exact hdisj.countable_of_isOpen (fun x _ => Metric.isOpen_ball)
      (fun x _ => Metric.nonempty_ball.2 (by linarith))
  · refine Set.eq_univ_of_forall (fun y => ?_)
    rw [Set.mem_iUnion₂]
    by_cases hy : y ∈ S
    · exact ⟨y, hy, Metric.mem_ball_self hr⟩
    · by_contra hne
      have hins : (insert y S).Pairwise (fun x y => r ≤ dist x y) :=
        Set.pairwise_insert.2 ⟨hMax.1, fun b hb _ =>
          ⟨le_of_not_gt (fun h => hne ⟨b, hb, Metric.mem_ball.2 h⟩),
           le_of_not_gt (fun h => hne ⟨b, hb, Metric.mem_ball.2 (by rw [dist_comm]; exact h)⟩)⟩⟩
      exact hy (hMax.2 hins (Set.subset_insert y S) (Set.mem_insert y S))
