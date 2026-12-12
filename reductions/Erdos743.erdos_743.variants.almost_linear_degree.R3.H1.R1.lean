import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R3

/-!
Reserve one host vertex. If all guests with one leaf removed pack in the other
vertices, restore each missing leaf at that reserved vertex. The resulting
candidate edges can coincide between guests: the parent reduction treats
the Hall condition separately. This step constructs the individual lists.
-/

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R3_H1_R1

open Filter SimpleGraph
open scoped Classical

/-- Pack the pruned guests in a complete graph with one fewer vertex. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((T k).maxDegree : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ)) →
    ∃ (z : Fin n) (l : (i : Set.Icc 2 n) → Fin i.val)
      (g : (i : Set.Icc 2 n) → {v : Fin i.val // v ≠ l i} ↪ Fin n),
      (∀ i, (T i.val).degree (l i) = 1) ∧
      (∀ i v, g i v ≠ z) ∧
      (∀ i j, i ≠ j → Disjoint
        (((T i.val).induce {v | v ≠ l i}).map (g i)).edgeSet
        (((T j.val).induce {v | v ≠ l j}).map (g j)).edgeSet)

/-- Restoring one leaf at a free host vertex adds exactly its parent edge. -/
def H2 : Prop :=
  ∀ (V W : Type) (G : SimpleGraph V) (l p : V) (z : W)
    (g : {v : V // v ≠ l} ↪ W),
    G.Adj l p → (∀ v, G.Adj l v → v = p) → (∀ v, g v ≠ z) →
    ∃ F : V ↪ W, F l = z ∧ (∀ v (h : v ≠ l), F v = g ⟨v, h⟩) ∧
      (G.map F).edgeSet =
        ((G.induce {v | v ≠ l}).map g).edgeSet ∪ {s(F p, z)}

theorem main : H1 → H2 →
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R3.H1 := by
  rintro ⟨c, hc, hpack⟩ extend
  refine ⟨c, hc, ?_⟩
  filter_upwards [hpack] with n hn
  intro T hT
  obtain ⟨z, l, g, hdeg, avoid, hd⟩ := hn T hT
  choose p hp huniq using fun i => degree_eq_one_iff_existsUnique_adj.mp (hdeg i)
  choose F hFl hFg hE using fun (i : Set.Icc 2 n) =>
    extend (Fin i.val) (Fin n) (T i.val) (l i) (p i) z (g i) (hp i) (huniq i) (avoid i)
  let C (i : Set.Icc 2 n) := (((T i.val).induce {v | v ≠ l i}).map (g i)).edgeSet
  let D (i : Set.Icc 2 n) := ({z} : Finset (Fin n)).image fun w => s(F i (p i), w)
  refine ⟨D, l, p, fun i => F i, C, fun _ => {z}, ?_, hp, huniq,
    fun i => (F i).injective, ?_, hd, fun _ => Finset.singleton_nonempty z, ?_, ?_, fun _ => rfl⟩
  · exact fun i => (hp i).ne.symm
  · intro i x y hx hy hxy
    have he : s(F i x, F i y) ∈ ((T i.val).map (F i)).edgeSet :=
      (map_adj _ _ _ _).mpr ⟨x, y, hxy, rfl, rfl⟩
    rw [hE i] at he
    rcases he with he | he
    · exact he
    · rcases Sym2.eq_iff.mp he with h | h
      · exact (avoid i ⟨y, hy⟩ ((hFg i y hy).symm.trans h.2)).elim
      · exact (avoid i ⟨x, hx⟩ ((hFg i x hx).symm.trans h.1)).elim
  · intro i w hw x hx
    have hwz : w = z := Finset.mem_singleton.mp hw
    change w ≠ F i x
    rw [hwz, hFg i x hx]
    exact (avoid i ⟨x, hx⟩).symm
  · intro i w hw j he
    have hwz : w = z := Finset.mem_singleton.mp hw
    change (((T j.val).induce {v | v ≠ l j}).map (g j)).Adj (F i (p i)) w at he
    obtain ⟨_, y, _, _, hy⟩ := (map_adj _ _ _ _).mp he
    exact avoid j y (hy.trans hwz)

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R3_H1_R1
