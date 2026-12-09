import OMAStatements.S_arxiv_2604_07237
import Mathlib

open SimpleGraph OMA.S_arxiv_2604_07237

theorem OMA.walk_dist {X : Type*} [MetricSpace X] {r : ℝ} {U : Set X} {u v : U}
    (p : (stepGraph r U).Walk u v) : dist u.val v.val ≤ p.length * r := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rename_i a b c
    have hh : dist a.val b.val ≤ r := h.2
    simpa [Walk.length_cons, add_mul, add_comm] using
      (dist_triangle a.val b.val c.val).trans (add_le_add hh ih)

theorem OMA.comp_dist {X : Type*} [MetricSpace X] {r : ℝ} (hr : 0 ≤ r) {U : Set X} {N : ℕ}
    (C : (stepGraph r U).ConnectedComponent) (hC : C.supp.encard ≤ N) {u v : U}
    (hu : u ∈ C.supp) (hv : v ∈ C.supp) : dist u.val v.val ≤ N * r := by
  classical
  obtain ⟨p⟩ := C.reachable_of_mem_supp hu hv
  let q := p.bypass
  have hsub : (q.support.toFinset : Set U) ⊆ C.supp := fun w hw =>
    (ConnectedComponent.sound (q.takeUntil w (by simpa using hw)).reachable).symm.trans hu
  have hcard := (Set.encard_le_encard hsub).trans hC
  rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup p.bypass_isPath.support_nodup,
    Walk.length_support] at hcard
  have hlen : q.length + 1 ≤ N := by exact_mod_cast hcard
  exact (OMA.walk_dist q).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show q.length ≤ N by omega)) hr)

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237.main := by
  intro X _ d _ hcov r hr
  obtain ⟨U, N, hU, hN⟩ := hcov (2 * r) (by linarith)
  refine ⟨fun i => Set.range (fun C : (stepGraph (2 * r) (U i)).ConnectedComponent =>
      Subtype.val '' C.supp), N * (2 * r), ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hU x
    exact ⟨i, _, ⟨_, rfl⟩, ⟨⟨x, hi⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩⟩
  · rintro i S ⟨C, rfl⟩ x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩
    exact OMA.comp_dist (by linarith) C (hN i C) hu hv
  · rintro i S T ⟨C, rfl⟩ ⟨C', rfl⟩ hne
    refine ⟨2 * r, by linarith, ?_⟩
    rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩
    by_contra! h
    apply hne
    have hCC : C = C' := by
      by_cases e : u = v
      · exact ConnectedComponent.eq_of_common_vertex hu (e ▸ hv)
      · exact ConnectedComponent.eq_of_common_vertex (C.mem_supp_of_adj_mem_supp hu ⟨e, h.le⟩) hv
    rw [hCC]
