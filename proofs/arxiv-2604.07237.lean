import OMAStatements.S_arxiv_2604_07237
import Mathlib

namespace P2604

open OMA.S_arxiv_2604_07237

theorem walk_dist {X : Type*} [MetricSpace X] (r : ℝ) (U : Set X) {u v : U}
    (w : (stepGraph r U).Walk u v) : dist u.val v.val ≤ w.length * r := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    have h2 := h.2
    calc dist _ _ ≤ dist _ _ + dist _ _ := dist_triangle _ _ _
      _ ≤ r + w.length * r := add_le_add h2 ih
      _ = (w.length + 1) * r := by ring

theorem diam {X : Type*} [MetricSpace X] (r : ℝ) (hr : 0 < r) (U : Set X) (N : ℕ)
    (C : (stepGraph r U).ConnectedComponent) (hC : C.supp.encard ≤ N) {u v : U}
    (hu : u ∈ C.supp) (hv : v ∈ C.supp) : dist u.val v.val ≤ N * r := by
  classical
  obtain ⟨w⟩ := C.reachable_of_mem_supp hu hv
  let p := w.toPath
  have hsub : ∀ z ∈ p.1.support, z ∈ C.supp := by
    intro z hz
    have hreach : (stepGraph r U).Reachable u z := ⟨p.1.takeUntil z hz⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
    rw [← hu]
    exact (SimpleGraph.ConnectedComponent.sound hreach).symm
  have hnd := p.2.support_nodup
  have hcard : (p.1.support.toFinset : Set U).encard = p.1.support.length := by
    rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hnd]
  have hle : (p.1.support.toFinset : Set U).encard ≤ C.supp.encard :=
    Set.encard_le_encard (fun z hz => hsub z (by simpa using hz))
  have hlen : p.1.length + 1 ≤ N := by
    rw [← SimpleGraph.Walk.length_support]
    have := hcard ▸ hle.trans hC
    exact_mod_cast this
  calc dist u.val v.val ≤ p.1.length * r := walk_dist r U p.1
    _ ≤ N * r := by
      apply mul_le_mul_of_nonneg_right _ hr.le
      exact_mod_cast (by omega : p.1.length ≤ N)

end P2604

open OMA.S_arxiv_2604_07237 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237.main := by
  intro X _ d _hbg hcov r hr
  obtain ⟨U, N, hU, hN⟩ := hcov r hr
  classical
  refine ⟨fun i => Set.range
    (fun C : (stepGraph r (U i)).ConnectedComponent => Subtype.val '' C.supp), N * r, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hU x
    exact ⟨i, _, ⟨(stepGraph r (U i)).connectedComponentMk ⟨x, hi⟩, rfl⟩,
      ⟨⟨x, hi⟩, rfl, rfl⟩⟩
  · rintro i S ⟨C, rfl⟩ x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩
    exact P2604.diam r hr (U i) N C (hN i C) hx' hy'
  · rintro i S T ⟨C, rfl⟩ ⟨C', rfl⟩ hne
    have hCC : C ≠ C' := fun h => hne (by rw [h])
    have hsep : ∀ x' ∈ C.supp, ∀ y' ∈ C'.supp, r < dist x'.val y'.val := by
      intro x' hx' y' hy'
      by_contra hcon
      push Not at hcon
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx' hy'
      apply hCC
      rw [← hx', ← hy']
      by_cases hxy : x' = y'
      · rw [hxy]
      · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ⟨hxy, hcon⟩
    have hfin1 : C.supp.Finite := Set.finite_of_encard_le_coe (hN i C)
    have hfin2 : C'.supp.Finite := Set.finite_of_encard_le_coe (hN i C')
    have hP : ((Subtype.val '' C.supp) ×ˢ (Subtype.val '' C'.supp)).Finite :=
      (hfin1.image _).prod (hfin2.image _)
    have hne' : ((Subtype.val '' C.supp) ×ˢ (Subtype.val '' C'.supp)).Nonempty :=
      (C.nonempty_supp.image _).prod (C'.nonempty_supp.image _)
    obtain ⟨p0, hp0, hmin⟩ := Set.exists_min_image _ (fun p : X × X => dist p.1 p.2) hP hne'
    obtain ⟨⟨x0, hx0, hx0e⟩, ⟨y0, hy0, hy0e⟩⟩ := hp0
    refine ⟨dist p0.1 p0.2, ?_, fun x hx y hy => hmin (x, y) ⟨hx, hy⟩⟩
    rw [← hx0e, ← hy0e]
    exact hsep x0 hx0 y0 hy0
