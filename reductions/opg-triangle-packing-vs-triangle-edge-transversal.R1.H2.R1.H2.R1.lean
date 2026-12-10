import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1

-- Credit: @para1lel

/-!
A maximal triangle packing meets every unpacked triangle in an edge. If each
packed triangle shares at most two of its edges with other triangles, taking
all its shared edges suffices, with one arbitrary edge for an isolated
triangle. The remaining cases distinguish packing number at most two from
packing number at least three.
-/

namespace OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1_H2_R1

open SimpleGraph
open scoped BigOperators

private def triangleEdges {V : Type} [DecidableEq V] (t : Finset V) : Finset (Sym2 V) :=
  t.offDiag.image fun p => s(p.1, p.2)

private theorem mem_triangleEdges {V : Type} [DecidableEq V] {t : Finset V} {e : Sym2 V} :
    e ∈ triangleEdges t ↔ ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ s(a, b) = e := by
  simp only [triangleEdges, Finset.mem_image, Finset.mem_offDiag]
  exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, he⟩ => ⟨a, ha, b, hb, hab, he⟩,
    fun ⟨a, ha, b, hb, hab, he⟩ => ⟨(a, b), ⟨ha, hb, hab⟩, he⟩⟩

private noncomputable def sharedEdges {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (t : Finset V) : Finset (Sym2 V) := by
  classical
  exact (triangleEdges t).filter fun e =>
    ∃ u : Finset V, G.IsNClique 3 u ∧ u ≠ t ∧ e ∈ triangleEdges u

private def IsPacking {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧
  ∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1

private def BoundedPacking {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ T, IsPacking G T → T.card ≤ k

private def Overlap {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ t u : Finset V, G.IsNClique 3 t ∧ G.IsNClique 3 u ∧ t ≠ u ∧ 1 < (t ∩ u).card

private def SmallSharedPacking {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ T, IsPacking G T ∧
    (∀ t ∉ T, ¬ IsPacking G (insert t T)) ∧
    ∀ t ∈ T, (sharedEdges G t).card ≤ 2

private def Cover {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧ (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

private theorem overlap_of_maximal {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {T : Finset (Finset V)} (pack : IsPacking G T)
    (maximal : ∀ t ∉ T, ¬ IsPacking G (insert t T))
    {t : Finset V} (htri : G.IsNClique 3 t) (hnot : t ∉ T) :
    ∃ u ∈ T, 1 < (t ∩ u).card := by
  by_contra! noOverlap
  apply maximal t hnot
  constructor
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact htri
    · exact pack.1 u hu
  · intro u hu v hv hne
    rcases Finset.mem_insert.mp hu with hEq | hu
    · subst u
      exact noOverlap v ((Finset.mem_insert.mp hv).resolve_left hne.symm)
    · rcases Finset.mem_insert.mp hv with hEq | hv
      · subst v
        rw [Finset.inter_comm]
        exact noOverlap u hu
      · exact pack.2 u hu v hv hne

private theorem cover_smallSharedPacking {V : Type} [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (bound : BoundedPacking G k) (good : SmallSharedPacking G) :
    Cover G k := by
  classical
  obtain ⟨T, pack, maximal, few⟩ := good
  have anEdge (t : Finset V) (ht : t ∈ T) : (triangleEdges t).Nonempty := by
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by
      rw [(pack.1 t ht).2]
      decide : 1 < t.card)
    exact ⟨s(a, b), mem_triangleEdges.mpr ⟨a, ha, b, hb, hab, rfl⟩⟩
  let chooseEdges (t : Finset V) : Finset (Sym2 V) :=
    if ht : t ∈ T then
      if (sharedEdges G t).Nonempty then sharedEdges G t
      else {Classical.choose (anEdge t ht)}
    else ∅
  have choose_bound (t : Finset V) (ht : t ∈ T) : (chooseEdges t).card ≤ 2 := by
    simp only [chooseEdges, dif_pos ht]
    split
    · exact few t ht
    · simp
  have included (t : Finset V) (ht : t ∈ T) {e : Sym2 V} (he : e ∈ sharedEdges G t) :
      e ∈ chooseEdges t := by
    simpa only [chooseEdges, dif_pos ht, if_pos (show (sharedEdges G t).Nonempty from ⟨e, he⟩)] using he
  let S := T.biUnion chooseEdges
  have size : S.card ≤ 2 * k := calc
    S.card ≤ ∑ t ∈ T, (chooseEdges t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, 2 := Finset.sum_le_sum choose_bound
    _ = 2 * T.card := by simp [Nat.mul_comm]
    _ ≤ 2 * k := Nat.mul_le_mul_left 2 (bound T pack)
  have hit (t : Finset V) (ht : G.IsNClique 3 t) :
      ∃ e ∈ S, e ∈ triangleEdges t := by
    by_cases htT : t ∈ T
    · by_cases hs : (sharedEdges G t).Nonempty
      · obtain ⟨e, he⟩ := hs
        exact ⟨e, Finset.mem_biUnion.mpr ⟨t, htT, included t htT he⟩,
          (Finset.mem_filter.mp he).1⟩
      · let e := Classical.choose (anEdge t htT)
        refine ⟨e, Finset.mem_biUnion.mpr ⟨t, htT, ?_⟩, Classical.choose_spec (anEdge t htT)⟩
        simp [chooseEdges, htT, hs, e]
    · obtain ⟨u, huT, huv⟩ := overlap_of_maximal pack maximal ht htT
      obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp huv
      have het : s(a, b) ∈ triangleEdges t := mem_triangleEdges.mpr
        ⟨a, (Finset.mem_inter.mp ha).1, b, (Finset.mem_inter.mp hb).1, hab, rfl⟩
      have heu : s(a, b) ∈ triangleEdges u := mem_triangleEdges.mpr
        ⟨a, (Finset.mem_inter.mp ha).2, b, (Finset.mem_inter.mp hb).2, hab, rfl⟩
      have hshared : s(a, b) ∈ sharedEdges G u := Finset.mem_filter.mpr
        ⟨heu, t, ht, fun e => htT (e ▸ huT), het⟩
      exact ⟨s(a, b), Finset.mem_biUnion.mpr ⟨u, huT, included u huT hshared⟩, het⟩
  refine ⟨S, size, fun t ht => ?_⟩
  obtain ⟨e, he, het⟩ := hit t (IsNClique.mono (deleteEdges_le _) ht)
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_triangleEdges.mp het
  exact (deleteEdges_adj.mp (ht.1 ha hb hab)).2 he

/-- The residual where the packing number is at most two. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    BoundedPacking G 2 → Overlap G → ¬ SmallSharedPacking G → Cover G 2

/-- The residual where there is a packing of at least three triangles. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    3 ≤ k → BoundedPacking G k → ¬ BoundedPacking G 2 → Overlap G →
    ¬ SmallSharedPacking G → Cover G k

theorem main : H1 → H2 → OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1.H2 := by
  intro closeSmall closeLarge V _ _ G k hk bound overlap
  have hbound : BoundedPacking G k := fun T hT => bound T hT.1 hT.2
  by_cases good : SmallSharedPacking G
  · exact cover_smallSharedPacking G hbound good
  by_cases small : BoundedPacking G 2
  · obtain ⟨S, hs, free⟩ := closeSmall V G small overlap good
    exact ⟨S, hs.trans (Nat.mul_le_mul_left 2 hk), free⟩
  · have hk' : 3 ≤ k := by
      by_contra! h
      exact small fun T hT => (hbound T hT).trans (by omega)
    exact closeLarge V G k hk' hbound small overlap good

end OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1_H2_R1
