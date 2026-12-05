import OMAStatements.S_arxiv_2604_07237

namespace OMA.P_arxiv_2604_07237

open OMA.S_arxiv_2604_07237

private lemma walk_dist_le {X : Type*} [MetricSpace X] {r : ℝ} {U : Set X}
    {u v : U} (p : (stepGraph r U).Walk u v) :
    dist u.val v.val ≤ (p.length : ℝ) * r := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have h1 : dist a.val b.val ≤ r := hab.2
    have htri : dist a.val c.val ≤ dist a.val b.val + dist b.val c.val := dist_triangle _ _ _
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem solution : ∀ (X : Type*) [MetricSpace X] (d : ℕ),
    (∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ x : X, (Metric.closedBall x R).encard ≤ N) →
    (∀ r : ℝ, 0 < r → ∃ (U : Fin (d + 1) → Set X) (N : ℕ),
      (∀ x : X, ∃ i, x ∈ U i) ∧
      (∀ i (C : (stepGraph r (U i)).ConnectedComponent), C.supp.encard ≤ N)) →
    AsymptoticDimLE X d := by
  intro X _ d _ hcov r hr
  classical
  have hr2 : 0 < 2 * r := by linarith
  obtain ⟨U, N, hU_cov, hN⟩ := hcov (2 * r) hr2
  let family : Fin (d + 1) → Set (Set X) := fun i =>
    Set.range fun C : (stepGraph (2 * r) (U i)).ConnectedComponent => Subtype.val '' C.supp
  refine ⟨family, (N : ℝ) * (2 * r), ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hU_cov x
    let C := (stepGraph (2 * r) (U i)).connectedComponentMk ⟨x, hi⟩
    refine ⟨i, Subtype.val '' C.supp, ⟨C, rfl⟩, ⟨x, hi⟩, rfl, rfl⟩
  · intro i S hS x hx y hy
    rcases hS with ⟨C, rfl⟩
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    have hreach : (stepGraph (2 * r) (U i)).Reachable u v := by
      have huC : (stepGraph (2 * r) (U i)).connectedComponentMk u = C := hu
      have hvC : (stepGraph (2 * r) (U i)).connectedComponentMk v = C := hv
      exact SimpleGraph.ConnectedComponent.exact (huC.trans hvC.symm)
    obtain ⟨p⟩ := hreach
    let q := p.toPath
    have hdist : dist u.val v.val ≤ (q.1.length : ℝ) * (2 * r) := walk_dist_le q.1
    have hsub : {w : U i | w ∈ q.1.support} ⊆ C.supp := by
      intro w hw
      have hru : (stepGraph (2 * r) (U i)).Reachable u w :=
        ⟨q.1.takeUntil w hw⟩
      have hmk : (stepGraph (2 * r) (U i)).connectedComponentMk w =
          (stepGraph (2 * r) (U i)).connectedComponentMk u :=
        (SimpleGraph.ConnectedComponent.sound hru).symm
      exact hmk.trans hu
    have hnodup : q.1.support.Nodup := q.2.support_nodup
    have hcard_le : (q.1.support.length : ℕ∞) ≤ N := by
      have hset : ({w : U i | w ∈ q.1.support}).encard = (q.1.support.length : ℕ∞) := by
        have h1 : ({w : U i | w ∈ q.1.support}) = (q.1.support.toFinset : Set (U i)) := by
          ext w; simp
        rw [h1, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hnodup]
      rw [← hset]
      exact (Set.encard_le_encard hsub).trans (hN i C)
    have hlen_le : q.1.length ≤ N := by
      have hlen_nat : q.1.support.length ≤ N := ENat.natCast_le_natCast.mp hcard_le
      rw [SimpleGraph.Walk.length_support] at hlen_nat
      omega
    calc dist u.val v.val ≤ (q.1.length : ℝ) * (2 * r) := hdist
      _ ≤ (N : ℝ) * (2 * r) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen_le) hr2.le
  · intro i S T hS hT hST
    rcases hS with ⟨C₁, rfl⟩
    rcases hT with ⟨C₂, rfl⟩
    have hCne : C₁ ≠ C₂ := fun h => hST (congrArg (fun C => Subtype.val '' C.supp) h)
    refine ⟨2 * r, by linarith, ?_⟩
    intro x hx y hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := by
      intro h
      subst h
      exact hCne (hu.symm.trans hv)
    have hnadj : ¬ (stepGraph (2 * r) (U i)).Adj u v := by
      intro hadj
      have hmk : (stepGraph (2 * r) (U i)).connectedComponentMk u =
          (stepGraph (2 * r) (U i)).connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.sound hadj.reachable
      exact hCne (hu.symm.trans (hmk.trans hv))
    by_contra hlt
    push Not at hlt
    exact hnadj ⟨huv, hlt.le⟩

end OMA.P_arxiv_2604_07237

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237.main := OMA.P_arxiv_2604_07237.solution
