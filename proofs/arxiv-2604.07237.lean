import OMAStatements.S_arxiv_2604_07237
import Mathlib

/-!
Apply the hypothesis at scale 2r. For each colour i, the family consists of the images of the
connected components of the 2r-step graph on U i. Two points of one component are joined by a
path with at most N vertices, so their distance is at most N * 2r. Points of distinct components
are at distance more than 2r > r (otherwise they would be equal or adjacent). The bounded
geometry hypothesis is not needed.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237.main := by
  classical
  intro X _ d _ hU r hr
  obtain ⟨U, N, hcov, hcard⟩ := hU (2 * r) (by linarith)
  refine ⟨fun i => {S | ∃ C : (OMA.S_arxiv_2604_07237.stepGraph (2 * r) (U i)).ConnectedComponent,
    S = Subtype.val '' C.supp}, N * (2 * r), ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hcov x
    refine ⟨i, _, ⟨(OMA.S_arxiv_2604_07237.stepGraph (2 * r) (U i)).connectedComponentMk ⟨x, hi⟩,
      rfl⟩, ⟨⟨x, hi⟩, ?_, rfl⟩⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  · rintro i S ⟨C, rfl⟩ x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu hv
    have hw : ∀ (a b : U i) (w : (OMA.S_arxiv_2604_07237.stepGraph (2 * r) (U i)).Walk a b),
        dist a.val b.val ≤ (w.length : ℝ) * (2 * r) := by
      intro a b w
      induction w with
      | nil => simp
      | @cons a b c h w ih =>
        rw [SimpleGraph.Walk.length_cons]
        push_cast
        obtain ⟨-, h2⟩ := h
        linarith [dist_triangle a.val b.val c.val]
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
    let q := p.toPath
    have hsub : (q.1.support.toFinset : Set (U i)) ⊆ C.supp := by
      intro w hw'
      rw [Finset.mem_coe, List.mem_toFinset] at hw'
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hu]
      exact SimpleGraph.ConnectedComponent.sound ⟨(q.1.takeUntil w hw').reverse⟩
    have h1 := (Set.encard_le_encard hsub).trans (hcard i C)
    rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup q.2.support_nodup,
      SimpleGraph.Walk.length_support] at h1
    have h3 : q.1.length + 1 ≤ N := by exact_mod_cast h1
    have h4 : (q.1.length : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_succ_le h3)
    calc dist u.val v.val ≤ (q.1.length : ℝ) * (2 * r) := hw u v q.1
      _ ≤ N * (2 * r) := mul_le_mul_of_nonneg_right h4 (by linarith)
  · rintro i S T ⟨C, rfl⟩ ⟨C', rfl⟩ hne
    refine ⟨2 * r, by linarith, ?_⟩
    rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu hv
    by_contra hlt
    rw [not_le] at hlt
    apply hne
    have huv : u ≠ v := by
      rintro rfl
      exact hne (by rw [← hu, ← hv])
    have hadj : (OMA.S_arxiv_2604_07237.stepGraph (2 * r) (U i)).Adj u v := ⟨huv, hlt.le⟩
    rw [← hu, ← hv, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj]
