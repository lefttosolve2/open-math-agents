import OMAStatements.S_mo_20135
import Mathlib
theorem MAIN201 : ∀ (V : Type) (G : SimpleGraph V) (g : ℕ), (g : ℕ∞) ≤ G.egirth ↔
    ∀ s : Finset V, s.card < g → (G.induce (s : Set V)).IsAcyclic := by
  classical
  intro V G g
  constructor
  · intro h s hs v c hc
    have hc' := (SimpleGraph.Walk.isCycle_map_iff_of_injective
      (f := (SimpleGraph.Embedding.induce (G := G) (s : Set V)).toHom) Subtype.val_injective).2 hc
    have h1 := G.egirth_le_length hc'
    rw [SimpleGraph.Walk.length_map] at h1
    have h2 : c.length ≤ s.card := by
      simpa [List.length_tail, SimpleGraph.Walk.length_support] using hc.support_nodup.length_le_card
    have : (c.length : ℕ∞) < g := by exact_mod_cast (lt_of_le_of_lt h2 hs)
    exact absurd (h.trans h1) (not_le.2 this)
  · intro h
    rw [SimpleGraph.le_egirth]
    intro a w hw
    by_contra hlt
    push Not at hlt
    have hlt' : w.length < g := by exact_mod_cast hlt
    set s := w.support.toFinset
    have hcard : s.card ≤ w.length := by
      have hne : ¬ w.Nil := hw.not_nil
      have hs : s = w.support.tail.toFinset := by
        ext x
        simp only [s, List.mem_toFinset]
        rw [SimpleGraph.Walk.support_eq_cons, List.tail_cons, List.mem_cons]
        constructor
        · rintro (rfl | hx)
          · exact SimpleGraph.Walk.end_mem_tail_support hne
          · exact hx
        · intro hx; exact Or.inr hx
      rw [hs]
      refine (List.toFinset_card_le _).trans ?_
      rw [List.length_tail, SimpleGraph.Walk.length_support]
      simp
    have hac := h s (lt_of_le_of_lt hcard hlt')
    refine hac (w.induce (s : Set V) (fun x hx => by simp [s, hx])) ?_
    rw [← SimpleGraph.Walk.isCycle_map_iff_of_injective
      (f := (SimpleGraph.Embedding.induce (G := G) (s : Set V)).toHom) Subtype.val_injective,
      SimpleGraph.Walk.map_induce]
    exact hw
theorem OMA.solution : type_of% @OMA.S_mo_20135.main := by
  exact MAIN201
