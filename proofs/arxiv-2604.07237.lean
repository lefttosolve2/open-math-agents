import OMAStatements.S_arxiv_2604_07237
import Mathlib

namespace OMA.S_arxiv_2604_07237

lemma walk_dist {X : Type*} [MetricSpace X] (r : ℝ) (U : Set X) {a b : U}
    (w : (stepGraph r U).Walk a b) : dist a.val b.val ≤ w.length * r := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have := dist_triangle _ _ _ |>.trans (add_le_add h.2 ih)
    linarith

end OMA.S_arxiv_2604_07237

open OMA.S_arxiv_2604_07237 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237.main := by
  intro X _ d _ hyp r hr
  obtain ⟨U, N, hcov, hcomp⟩ := hyp r hr
  refine ⟨fun i => {S | ∃ C : (stepGraph r (U i)).ConnectedComponent, S = Subtype.val '' C.supp},
    N * r, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, _, ⟨(stepGraph r (U i)).connectedComponentMk ⟨x, hi⟩, rfl⟩, ⟨⟨x, hi⟩, rfl, rfl⟩⟩
  · classical
    rintro i S ⟨C, rfl⟩ x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩
    have hreach : (stepGraph r (U i)).Reachable x' y' := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx' hy'
      exact SimpleGraph.ConnectedComponent.exact (hx'.trans hy'.symm)
    obtain ⟨w⟩ := hreach
    let p := w.toPath
    have hsub : ∀ v ∈ (p : (stepGraph r (U i)).Walk x' y').support, v ∈ C.supp := by
      intro v hv
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx' ⊢
      exact (SimpleGraph.ConnectedComponent.sound
        ((p : (stepGraph r (U i)).Walk x' y').takeUntil v hv).reachable.symm).trans hx'
    have hnodup := p.2.support_nodup
    have hcard : ((p : (stepGraph r (U i)).Walk x' y').support.length : ℕ∞) ≤ N := by
      rw [← List.toFinset_card_of_nodup hnodup]
      calc (((p : (stepGraph r (U i)).Walk x' y').support.toFinset.card : ℕ) : ℕ∞)
          = ((p : (stepGraph r (U i)).Walk x' y').support.toFinset : Set (U i)).encard :=
            (Set.encard_coe_eq_coe_finsetCard _).symm
        _ ≤ C.supp.encard := Set.encard_le_encard (fun v hv => hsub v (by simpa using hv))
        _ ≤ N := hcomp i C
    have hlen : ((p : (stepGraph r (U i)).Walk x' y').length : ℝ) ≤ N := by
      rw [SimpleGraph.Walk.length_support] at hcard
      have : (p : (stepGraph r (U i)).Walk x' y').length + 1 ≤ N := by exact_mod_cast hcard
      have : (p : (stepGraph r (U i)).Walk x' y').length ≤ N := by omega
      exact_mod_cast this
    calc dist x'.val y'.val ≤ (p : (stepGraph r (U i)).Walk x' y').length * r := walk_dist r (U i) _
      _ ≤ N * r := mul_le_mul_of_nonneg_right hlen hr.le
  · classical
    rintro i S T ⟨C, rfl⟩ ⟨C', rfl⟩ hne
    have hCC : C ≠ C' := fun h => hne (by rw [h])
    have hfin : ∀ C'' : (stepGraph r (U i)).ConnectedComponent, (Subtype.val '' C''.supp).Finite :=
      fun C'' => (Set.finite_of_encard_le_coe (hcomp i C'')).image _
    have hne' : ∀ C'' : (stepGraph r (U i)).ConnectedComponent, (Subtype.val '' C''.supp).Nonempty := by
      intro C''
      obtain ⟨v, hv⟩ := C''.nonempty_supp
      exact ⟨v.val, v, hv, rfl⟩
    have hgap : ∀ x ∈ Subtype.val '' C.supp, ∀ y ∈ Subtype.val '' C'.supp, r < dist x y := by
      rintro x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩
      by_contra hle
      push Not at hle
      have hxy : x' ≠ y' := by
        intro h; subst h
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx' hy'
        exact hCC (hx'.symm.trans hy')
      have hadj : (stepGraph r (U i)).Adj x' y' := ⟨hxy, hle⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx' hy'
      exact hCC (hx'.symm.trans ((SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hy'))
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmin⟩ := Set.exists_min_image
      ((Subtype.val '' C.supp) ×ˢ (Subtype.val '' C'.supp)) (fun q : X × X => dist q.1 q.2)
      ((hfin C).prod (hfin C')) ((hne' C).prod (hne' C'))
    exact ⟨dist a b, hgap a ha b hb, fun x hx y hy => hmin (x, y) ⟨hx, hy⟩⟩
