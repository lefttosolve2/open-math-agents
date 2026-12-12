import OMAReductions.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2

-- Step wp-erdos-gyarfas-conjecture-on-cycles-with-power-of-two-lengths-in-cubic-graphs.R2.H1: hypothesis H1 of reduction wp-erdos-gyarfas-conjecture-on-cycles-with-power-of-two-lengths-in-cubic-graphs.R2
-- Credit: @para1lel

open SimpleGraph

namespace CutSide

variable {V : Type} (G : SimpleGraph V)

/-- Choose a component of the deletion avoiding the marked vertex. Even
putting the deleted vertex back leaves out another component. -/
private lemma separate_side (r c : V) (h : ¬ (G.induce {v | v ≠ c}).Preconnected) :
    ∃ C : Set V, C.Nonempty ∧ c ∉ C ∧ r ∉ C ∧ insert c C ≠ Set.univ ∧
      ∀ x ∈ C, G.neighborSet x ⊆ insert c C := by
  classical
  let S := {v | v ≠ c}
  let H := G.induce S
  let comp (a : S) : Set V := {x | ∃ hx : x ∈ S, H.Reachable a ⟨x,hx⟩}
  change ¬ ∀ a b : S, H.Reachable a b at h
  push Not at h
  obtain ⟨a,b,hab⟩ := h
  have choose : ∃ u v : S, ¬ H.Reachable u v ∧ r ∉ comp u := by
    by_cases hr : r ∈ comp a
    · refine ⟨b,a,fun e => hab e.symm,?_⟩
      obtain ⟨hr,ha⟩ := hr
      rintro ⟨_,hb⟩
      exact hab (ha.trans hb.symm)
    · exact ⟨a,b,hab,hr⟩
  obtain ⟨u,v,huv,hr⟩ := choose
  refine ⟨comp u, ⟨u,u.property,Reachable.refl u⟩, ?_, hr, ?_, ?_⟩
  · rintro ⟨hc,_⟩
    exact hc rfl
  · intro e
    have hv : v.val ∈ insert c (comp u) := e.symm ▸ Set.mem_univ _
    rcases Set.mem_insert_iff.mp hv with eq | ⟨_,hp⟩
    · exact v.property eq
    · exact huv hp
  · rintro x ⟨hx,hp⟩ y hadj
    by_cases hy : y = c
    · exact Set.mem_insert_iff.mpr (.inl hy)
    · have e : H.Adj ⟨x,hx⟩ ⟨y,hy⟩ := hadj
      exact Set.mem_insert_of_mem c ⟨hy,hp.trans e.reachable⟩

private lemma degree_card (x : V) [Fintype (G.neighborSet x)] :
    G.degree x = (G.neighborSet x).ncard := by
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

variable [Fintype V] [DecidableRel G.Adj]
open scoped Classical

private lemma inside (U : Set V) (x : U) :
    (G.induce U).degree x = (G.neighborSet x.val ∩ U).ncard := by
  rw [degree_card, ← Set.ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ U))),
    neighborSet_induce, Set.image_preimage_eq_inter_range, Subtype.range_coe]

private lemma unchanged (U : Set V) (x : U) (h : G.neighborSet x.val ⊆ U) :
    (G.induce U).degree x = G.degree x.val := by
  rw [inside, Set.inter_eq_left.mpr h, degree_card]

end CutSide

open CutSide

theorem OMA.solution : OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2.H1 := by
  classical
  intro V _ G _ r hd h
  obtain ⟨c,hc⟩ := not_forall.mp h
  obtain ⟨C,hn,hcC,hrC,hproper,hclosed⟩ := separate_side G r c hc
  have high (x : V) (hx : x ∈ C) : 3 ≤ G.degree x :=
    hd.2 x (fun e => hrC (e ▸ hx))
  by_cases two : 1 < (G.neighborSet c ∩ C).ncard
  · -- At least two edges back into C allow us to keep c as the marked vertex.
    let s : ↥(insert c C) := ⟨c, Set.mem_insert c C⟩
    refine ⟨insert c C,hproper,s,?_,?_⟩
    · rw [inside]
      exact two.trans_le (Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.subset_insert c C)))
    · intro x ne
      have hx : x.val ∈ C := (Set.mem_insert_iff.mp x.property).resolve_left
        (fun e => ne (Subtype.ext e))
      rw [unchanged G _ x (hclosed _ hx)]
      exact high _ hx
  · -- Otherwise only one vertex of C can lose a neighbor when c is discarded.
    have unique : (G.neighborSet c ∩ C).Subsingleton :=
      Set.ncard_le_one_iff_subsingleton.mp (le_of_not_gt two)
    have mark : ∃ s : C, ∀ y ∈ G.neighborSet c ∩ C, y = s.val := by
      by_cases h : (G.neighborSet c ∩ C).Nonempty
      · obtain ⟨x,hx⟩ := h
        exact ⟨⟨x,hx.2⟩,fun _ hy => unique hy hx⟩
      · obtain ⟨x,hx⟩ := hn
        exact ⟨⟨x,hx⟩,fun y hy => (h ⟨y,hy⟩).elim⟩
    obtain ⟨s,hs⟩ := mark
    refine ⟨C,fun e => hcC (by rw [e]; trivial),s,?_,?_⟩
    · have sub : G.neighborSet s.val ⊆ insert c (G.neighborSet s.val ∩ C) := by
        intro y hy
        rcases Set.mem_insert_iff.mp (hclosed _ s.property hy) with h|h
        · exact Set.mem_insert_iff.mpr (.inl h)
        · exact Set.mem_insert_iff.mpr (.inr ⟨hy,h⟩)
      have le := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le c _)
      have deg := high _ s.property
      rw [degree_card] at deg
      rw [inside]
      omega
    · intro x ne
      have sub : G.neighborSet x.val ⊆ C := by
        intro y hy
        apply (Set.mem_insert_iff.mp (hclosed _ x.property hy)).resolve_left
        rintro rfl
        exact ne (Subtype.ext (hs _ ⟨Adj.symm hy,x.property⟩))
      rw [unchanged G _ x sub]
      exact high _ x.property

