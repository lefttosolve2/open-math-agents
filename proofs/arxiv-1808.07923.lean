import OMAStatements.S_arxiv_1808_07923

open Filter Set Topology Metric Bornology
open OMA.S_arxiv_1808_07923

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_07923.main := by
  classical
  intro G X Y iG iX pX aX iY cY nY Z e he hr hAR hZ hG
  constructor
  · intro h C hC ε hε
    let U : Set (Set Y) := range (fun y : Y => ball y (ε / 3))
    have hU : ∀ V ∈ U, IsOpen V := by
      rintro V ⟨y, rfl⟩
      exact isOpen_ball
    have hcov : ⋃₀ U = univ := by
      apply eq_univ_of_forall
      intro y
      exact mem_sUnion.mpr ⟨ball y (ε / 3), ⟨y, rfl⟩, mem_ball_self (by linarith)⟩
    refine (h C hC U hU hcov).mono ?_
    intro g hg
    rcases hg with ⟨V, ⟨y, rfl⟩, hs⟩
    calc
      diam (translated e C g) ≤ diam (ball y (ε / 3)) := diam_mono hs isBounded_ball
      _ ≤ 2 * (ε / 3) := diam_ball (by linarith)
      _ < ε := by linarith
  · intro h C hC U hU hcov
    obtain ⟨δ, hδ, hballs⟩ := lebesgue_number_lemma_of_metric_sUnion
      (isCompact_univ : IsCompact (univ : Set Y)) hU hcov.ge
    refine (h C hC δ hδ).mono ?_
    intro g hg
    by_cases hn : (translated e C g).Nonempty
    · obtain ⟨x, hx⟩ := hn
      obtain ⟨V, hV, hb⟩ := hballs x (mem_univ _)
      refine ⟨V, hV, fun y hy => hb ?_⟩
      exact (dist_le_diam_of_mem isBounded_of_compactSpace hy hx).trans_lt hg
    · obtain ⟨V, hV, hb⟩ := hballs (Classical.choice nY) (mem_univ _)
      exact ⟨V, hV, fun y hy => (hn ⟨y, hy⟩).elim⟩
