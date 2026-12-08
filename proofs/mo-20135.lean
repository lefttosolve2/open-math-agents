import OMAStatements.S_mo_20135
import Mathlib
open OMA.S_mo_20135

theorem OMA.solution : type_of% @OMA.S_mo_20135.main := by
  classical
  intro V G g
  constructor
  · intro hg s hs v c hc
    have h1 : (g : ℕ∞) ≤ (c.map (SimpleGraph.Embedding.induce (G := G) (s : Set V)).toHom).length := by
      refine le_trans hg ?_
      exact SimpleGraph.egirth_le_length
        (hc.map (SimpleGraph.Embedding.induce (G := G) (s : Set V)).injective)
    rw [SimpleGraph.Walk.length_map] at h1
    have h2 : c.length ≤ Fintype.card (s : Set V) := by
      have hnd := hc.support_nodup
      have := hnd.length_le_card
      rw [List.length_tail, SimpleGraph.Walk.length_support] at this
      omega
    have h3 : Fintype.card (s : Set V) = s.card := by simp
    have : g ≤ s.card := by
      have := Nat.cast_le (α := ℕ∞) |>.mp (h1.trans (Nat.cast_le.mpr (h2.trans h3.le)))
      exact this
    omega
  · intro h
    rw [SimpleGraph.le_egirth]
    intro a w hw
    by_contra hlt
    push Not at hlt
    have hsup : ∀ x ∈ w.support, x ∈ (w.support.toFinset : Set V) := by
      intro x hx; simpa using hx
    have hcard : w.support.toFinset.card = w.length := by
      have hnd := hw.support_nodup
      have hmem : a ∈ w.support.tail := by
        have hc2 := hw.count_support
        rw [← w.cons_tail_support, List.count_cons] at hc2
        have : 0 < w.support.tail.count a := by simp at hc2; omega
        exact List.count_pos_iff.mp this
      have hsub : w.support.toFinset = w.support.tail.toFinset := by
        ext x
        simp only [List.mem_toFinset]
        constructor
        · intro hx
          rw [← w.cons_tail_support] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hmem
          · exact hx
        · exact fun hx => List.mem_of_mem_tail hx
      rw [hsub, List.toFinset_card_of_nodup hnd, List.length_tail, SimpleGraph.Walk.length_support]
      rfl
    have hlt' : w.support.toFinset.card < g := by
      rw [hcard]; exact_mod_cast hlt
    have hac := h _ hlt'
    exact hac (w.induce _ hsup) (by
      have := hw
      rw [← SimpleGraph.Walk.map_induce w hsup] at this
      exact this.of_map)
