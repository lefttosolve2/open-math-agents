import OMAStatements.S_mo_326936

-- Greedy: color the vertices one at a time. When `a` is colored, its already colored neighbors
-- use at most `w(N(a))` colors, so at least `M - w(N(a)) ≥ w(a)` of the `M` colors are free.

namespace OMA.P_mo_326936

open Finset

theorem greedy {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (M : ℕ) (hM : ∀ x, w x + ∑ u ∈ G.neighborFinset x, w u ≤ M) (s : Finset V) :
    ∃ c : V → Finset ℕ,
      (∀ v ∈ s, (c v).card = w v ∧ c v ⊆ range M) ∧
      (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → Disjoint (c u) (c v)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc1, hc2⟩ := ih
    set used := (s.filter (G.Adj a)).biUnion c with hused
    have hused_card : used.card ≤ ∑ u ∈ G.neighborFinset a, w u := by
      calc used.card ≤ ∑ u ∈ s.filter (G.Adj a), (c u).card := card_biUnion_le
        _ = ∑ u ∈ s.filter (G.Adj a), w u := by
          refine sum_congr rfl fun u hu => (hc1 u (mem_filter.1 hu).1).1
        _ ≤ ∑ u ∈ G.neighborFinset a, w u := by
          apply sum_le_sum_of_subset
          intro u hu
          rw [SimpleGraph.mem_neighborFinset]
          exact (mem_filter.1 hu).2
    have havail : w a ≤ (range M \ used).card := by
      have h1 := le_card_sdiff used (range M)
      rw [card_range] at h1
      have := hM a
      omega
    obtain ⟨t, ht, htc⟩ := exists_subset_card_eq havail
    have htd : ∀ u ∈ s, G.Adj a u → Disjoint t (c u) := by
      intro u hu hau
      rw [Finset.disjoint_left]
      intro x hxt hxu
      have hx := ht hxt
      rw [mem_sdiff] at hx
      apply hx.2
      rw [hused, mem_biUnion]
      exact ⟨u, mem_filter.2 ⟨hu, hau⟩, hxu⟩
    have hne : ∀ u ∈ s, u ≠ a := fun u hu h => ha (h ▸ hu)
    refine ⟨Function.update c a t, ?_, ?_⟩
    · intro v hv
      rcases mem_insert.1 hv with h | hv
      · rw [h, Function.update_self]
        exact ⟨htc, ht.trans sdiff_subset⟩
      · rw [Function.update_of_ne (hne v hv)]
        exact hc1 v hv
    · intro u hu v hv huv
      rcases mem_insert.1 hu with h1 | hu <;> rcases mem_insert.1 hv with h2 | hv
      · rw [h1, h2] at huv
        exact (G.irrefl huv).elim
      · rw [h1] at huv ⊢
        rw [Function.update_self, Function.update_of_ne (hne v hv)]
        exact htd v hv huv
      · rw [h2] at huv ⊢
        rw [Function.update_self, Function.update_of_ne (hne u hu)]
        exact (htd u hu huv.symm).symm
      · rw [Function.update_of_ne (hne u hu), Function.update_of_ne (hne v hv)]
        exact hc2 u hu v hv huv

end OMA.P_mo_326936

open OMA.P_mo_326936 in
theorem OMA.solution : type_of% @OMA.S_mo_326936.main := by
  intro V _ _ G _ w
  obtain ⟨c, hc1, hc2⟩ := greedy G w
    (Finset.univ.sup fun x => w x + ∑ u ∈ G.neighborFinset x, w u)
    (fun x => Finset.le_sup (f := fun x => w x + ∑ u ∈ G.neighborFinset x, w u)
      (Finset.mem_univ x)) Finset.univ
  exact ⟨c, fun v => (hc1 v (Finset.mem_univ v)).1,
    fun u v h => hc2 u (Finset.mem_univ u) v (Finset.mem_univ v) h,
    fun v => (hc1 v (Finset.mem_univ v)).2⟩
