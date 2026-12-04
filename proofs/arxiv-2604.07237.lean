import OMAStatements.S_arxiv_2604_07237

open OMA.S_arxiv_2604_07237

private lemma dist_le_walk_length {X : Type*} [MetricSpace X] {r : ℝ} (hr : 0 ≤ r)
    {U : Set X} {u v : U} (w : (stepGraph r U).Walk u v) :
    dist u.val v.val ≤ r * (w.length : ℝ) := by
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    have hstep : dist a.val b.val ≤ r := hab.2
    have htri := dist_triangle a.val b.val c.val
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237.main := by
  intro X _ d _ hchain r hr
  have h2r : 0 < 2 * r := by linarith
  obtain ⟨U, N, hUcov, hUcard⟩ := hchain (2 * r) h2r
  let family : Fin (d + 1) → Set (Set X) := fun i =>
    {S | ∃ C : (stepGraph (2 * r) (U i)).ConnectedComponent, S = Subtype.val '' C.supp}
  refine ⟨family, 2 * r * (N : ℝ), ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hx⟩ := hUcov x
    let C := (stepGraph (2 * r) (U i)).connectedComponentMk ⟨x, hx⟩
    refine ⟨i, Subtype.val '' C.supp, ⟨C, rfl⟩, ⟨⟨x, hx⟩, rfl, rfl⟩⟩
  · intro i S hS x hx y hy
    rcases hS with ⟨C, rfl⟩
    rcases hx with ⟨ux, hux, rfl⟩
    rcases hy with ⟨uy, huy, rfl⟩
    have hreach : (stepGraph (2 * r) (U i)).Reachable ux uy :=
      SimpleGraph.ConnectedComponent.exact (hux.trans huy.symm)
    obtain ⟨w⟩ := hreach
    classical
    let p := w.toPath
    have hdist : dist ux.val uy.val ≤ 2 * r * (p.1.length : ℝ) :=
      dist_le_walk_length h2r.le p.1
    have hsub : (p.1.support.toFinset : Set (U i)) ⊆ C.supp := by
      intro z hz
      have hz_mem : z ∈ p.1.support := List.mem_toFinset.mp hz
      have hreach_z : (stepGraph (2 * r) (U i)).Reachable ux z :=
        ⟨p.1.takeUntil z hz_mem⟩
      have hcomp_eq : (stepGraph (2 * r) (U i)).connectedComponentMk ux =
          (stepGraph (2 * r) (U i)).connectedComponentMk z :=
        SimpleGraph.ConnectedComponent.eq.mpr hreach_z
      exact hcomp_eq.symm.trans hux
    have hcard_le : (p.1.support.toFinset.card : ENat) ≤ (N : ENat) := by
      calc (p.1.support.toFinset.card : ENat)
          = (p.1.support.toFinset : Set (U i)).encard := (Set.encard_coe_eq_coe_finsetCard _).symm
        _ ≤ C.supp.encard := Set.encard_le_encard hsub
        _ ≤ (N : ENat) := hUcard i C
    have hnodup : p.1.support.Nodup := p.2.support_nodup
    have hlen_eq : p.1.support.toFinset.card = p.1.length + 1 := by
      rw [List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_support]
    have hplen : p.1.length ≤ N := by
      have hnat : p.1.support.toFinset.card ≤ N := Nat.cast_le.mp hcard_le
      omega
    have hplen_real : (p.1.length : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hplen
    calc dist ux.val uy.val ≤ 2 * r * (p.1.length : ℝ) := hdist
      _ ≤ 2 * r * (N : ℝ) := mul_le_mul_of_nonneg_left hplen_real h2r.le
  · intro i S T hS hT hne
    rcases hS with ⟨C₁, rfl⟩
    rcases hT with ⟨C₂, rfl⟩
    have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
    refine ⟨2 * r, by linarith, fun x hx y hy => ?_⟩
    rcases hx with ⟨ux, hux, rfl⟩
    rcases hy with ⟨uy, huy, rfl⟩
    have hune : ux ≠ uy := fun h => hCne (hux.symm.trans (h ▸ huy))
    by_contra hlt
    push_neg at hlt
    have hadj : (stepGraph (2 * r) (U i)).Adj ux uy := ⟨hune, hlt.le⟩
    have hreach : (stepGraph (2 * r) (U i)).Reachable ux uy := hadj.reachable
    have hceq : C₁ = C₂ := hux.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hreach).trans huy)
    exact hCne hceq
