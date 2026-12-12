import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2

-- Reduction opg-odd-cycle-transversal-in-triangle-free-graphs.R2.H2.R1 of step opg-odd-cycle-transversal-in-triangle-free-graphs.R2.H2
-- Credit: @para1lel

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1

open SimpleGraph

/-!
In a minimum-order counterexample, deleting a vertex cannot save enough
budget to cover the smaller of its two neighbor color classes. With `n`
vertices the budget increases by `(2*n - 1)/25` when that vertex is put back.
At orders at most four, any remaining triangle-free graph has a bipartition
given by a vertex neighborhood. For larger orders, split by presence of a
5-cycle. Each hypothesis asks for a cut of its own high-degree class.
-/

private theorem extendCut {V : Type} [Fintype V] {G : SimpleGraph V} (v : V)
    (c : {u : V // u ≠ v} → Bool) (S : Finset (Sym2 {u : V // u ≠ v}))
    (hS : ∀ ⦃u w⦄, (G.induce {u | u ≠ v}).Adj u w → c u = c w → s(u, w) ∈ S) :
    ∃ (c' : V → Bool) (S' : Finset (Sym2 V)),
      S'.card ≤ S.card + (G.neighborSet v).ncard / 2 ∧
      ∀ ⦃u w : V⦄, G.Adj u w → c' u = c' w → s(u, w) ∈ S' := by
  classical
  let N := (G.neighborSet v).toFinset
  let oldColor (u : V) : Bool := if hu : u ≠ v then c ⟨u, hu⟩ else false
  have hn : N.card = (G.neighborSet v).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hpart := Finset.card_filter_add_card_filter_not (s := N) (p := fun u => oldColor u = true)
  have hfilters : (N.filter fun u => oldColor u = true).card +
      (N.filter fun u => oldColor u = false).card = N.card := by
    rw [← hpart]
    congr 1
    apply congrArg Finset.card
    ext u
    cases oldColor u <;> simp
  obtain ⟨b, hb⟩ : ∃ b : Bool, (N.filter fun u => oldColor u = b).card ≤ N.card / 2 := by
    by_cases h : (N.filter fun u => oldColor u = true).card ≤ N.card / 2
    · exact ⟨true, h⟩
    · exact ⟨false, by omega⟩
  let incl : {u : V // u ≠ v} ↪ V := Function.Embedding.subtype _
  let D := S.map incl.sym2Map
  let I := (N.filter fun u => oldColor u = b).image fun u => s(v, u)
  let newColor (u : V) : Bool := if u = v then b else oldColor u
  have hI {u : V} (hu : G.Adj v u) (hc : newColor v = newColor u) : s(v, u) ∈ I := by
    have huv : u ≠ v := hu.ne.symm
    have hColor : oldColor u = b := by
      simpa only [newColor, if_pos rfl, if_neg huv, eq_comm (a := b)] using hc
    exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨by simpa [N] using hu, hColor⟩, rfl⟩
  refine ⟨newColor, D ∪ I, ?_, ?_⟩
  · calc
      (D ∪ I).card ≤ D.card + I.card := Finset.card_union_le _ _
      _ ≤ S.card + N.card / 2 := Nat.add_le_add (Finset.card_map _).le
        (Finset.card_image_le.trans hb)
      _ = S.card + (G.neighborSet v).ncard / 2 := by rw [hn]
  · intro u w huw hColor
    by_cases hu : u = v
    · subst u
      exact Finset.mem_union_right _ (hI huw hColor)
    by_cases hw : w = v
    · subst w
      rw [Sym2.eq_swap]
      exact Finset.mem_union_right _ (hI huw.symm hColor.symm)
    have hOld : c ⟨u, hu⟩ = c ⟨w, hw⟩ := by
      simpa only [newColor, if_neg hu, if_neg hw, oldColor, dif_pos hu, dif_pos hw] using hColor
    have hAdj : (G.induce {x | x ≠ v}).Adj ⟨u, hu⟩ ⟨w, hw⟩ := huw
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, hS hAdj hOld, rfl⟩)

private theorem smallCut {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) (hn : Fintype.card V ≤ 4) (v : V)
    (hv : 2 ≤ (G.neighborSet v).ncard) :
    ∃ c : V → Bool, ∀ ⦃u w : V⦄, G.Adj u w → c u ≠ c w := by
  classical
  let N := (G.neighborSet v).toFinset
  have hmem (x : V) : x ∈ N ↔ G.Adj v x := by simp [N]
  have hSelf : v ∈ Nᶜ := Finset.mem_compl.mpr ((hmem v).not.mpr G.irrefl)
  have hLarge : 2 ≤ N.card := by simpa only [N, ← Set.ncard_eq_toFinset_card'] using hv
  have hSmall : (Nᶜ.erase v).card ≤ 1 := by
    have hcompl := Finset.card_add_card_compl N
    have herase := Finset.card_erase_add_one hSelf
    omega
  refine ⟨fun x => decide (x ∈ N), ?_⟩
  intro u w huw hColor
  by_cases hu : u ∈ N
  · have hw : w ∈ N := by simpa [hu] using hColor.symm
    exact hG {v, u, w} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(hmem u).mp hu, (hmem w).mp hw, huw⟩)
  · have hw : w ∉ N := by simpa [hu] using hColor.symm
    have huv : u ≠ v := fun h => hw ((hmem w).mpr (h ▸ huw))
    have hwv : w ≠ v := fun h => hu ((hmem u).mpr (h ▸ huw.symm))
    exact huw.ne (Finset.card_le_one.mp hSmall u (by simp [huv, hu]) w (by simp [hwv, hw]))

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → 5 ≤ Fintype.card V →
    (∀ v, 2 * Fintype.card V - 1 < 25 * ((G.neighborSet v).ncard / 2)) →
    (∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5) →
    ∃ (c : V → Bool) (S : Finset (Sym2 V)),
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ ⦃u v : V⦄, G.Adj u v → c u = c v → s(u, v) ∈ S

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → 5 ≤ Fintype.card V →
    (∀ v, 2 * Fintype.card V - 1 < 25 * ((G.neighborSet v).ncard / 2)) →
    (¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 5) →
    ∃ (c : V → Bool) (S : Finset (Sym2 V)),
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ ⦃u v : V⦄, G.Adj u v → c u = c v → s(u, v) ∈ S

theorem main : H1 → H2 → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2.H2 := by
  intro hFive hNoFive V _ G hG _
  classical
  suffices general : ∀ n : ℕ, ∀ (W : Type) [Fintype W], Fintype.card W = n →
      ∀ K : SimpleGraph W, K.CliqueFree 3 →
      ∃ (c : W → Bool) (S : Finset (Sym2 W)),
        (S.card : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 / 25 ∧
        ∀ ⦃x y : W⦄, K.Adj x y → c x = c y → s(x, y) ∈ S by
    obtain ⟨c, S, hSize, hCover⟩ := general (Fintype.card V) V rfl G hG
    refine ⟨S, hSize, ?_⟩
    let coloring : (G.deleteEdges (S : Set (Sym2 V))).Coloring Bool :=
      SimpleGraph.Coloring.mk c fun hAdj hEq =>
        (SimpleGraph.deleteEdges_adj.mp hAdj).2 (hCover (SimpleGraph.deleteEdges_adj.mp hAdj).1 hEq)
    intro v w _
    exact (coloring.even_length_iff_congr w).mpr Iff.rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ hn K hK
    by_cases hCheap : ∃ v : W, 25 * ((K.neighborSet v).ncard / 2) ≤ 2 * n - 1
    · obtain ⟨v, hv⟩ := hCheap
      have hnPos : 0 < n := hn ▸ Fintype.card_pos_iff.mpr ⟨v⟩
      have hSub : Fintype.card {u : W // u ≠ v} = n - 1 := by
        simpa only [Fintype.card_subtype_eq, hn] using
          (Fintype.card_subtype_compl (fun u : W => u = v))
      have hInduce : (K.induce {u | u ≠ v}).CliqueFree 3 :=
        hK.comap ⟨SimpleGraph.Copy.induce K _⟩
      obtain ⟨c, S, hS, hCover⟩ :=
        ih (n - 1) (by omega) {u : W // u ≠ v} hSub (K.induce {u | u ≠ v}) hInduce
      obtain ⟨c', S', hS', hCover'⟩ := extendCut v c S hCover
      refine ⟨c', S', ?_, hCover'⟩
      have hnStep : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
      have hvReal : 25 * (((K.neighborSet v).ncard / 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have hv' : 25 * ((K.neighborSet v).ncard / 2) + 1 ≤ 2 * n := by omega
        have hvCast : 25 * (((K.neighborSet v).ncard / 2 : ℕ) : ℝ) + 1 ≤ 2 * (n : ℝ) := by
          exact_mod_cast hv'
        linarith only [hvCast]
      have hSize : (S'.card : ℝ) ≤ (S.card : ℝ) + (((K.neighborSet v).ncard / 2 : ℕ) : ℝ) := by
        exact_mod_cast hS'
      rw [hSub] at hS
      rw [hn]
      rw [← hnStep] at hvReal ⊢
      nlinarith only [hS, hSize, hvReal]
    · push Not at hCheap
      rw [← hn] at hCheap
      by_cases hOrder : 5 ≤ Fintype.card W
      · by_cases hCycle : ∃ (v : W) (w : K.Walk v v), w.IsCycle ∧ w.length = 5
        · exact hFive W K hK hOrder hCheap hCycle
        · exact hNoFive W K hK hOrder hCheap hCycle
      · rcases isEmpty_or_nonempty W with hEmpty | hNonempty
        · refine ⟨fun _ => false, ∅, by simp, ?_⟩
          intro x
          exact (hEmpty.false x).elim
        · obtain ⟨v⟩ := hNonempty
          have hv := hCheap v
          obtain ⟨c, hc⟩ := smallCut hK (by omega) v (by omega)
          refine ⟨c, ∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity, ?_⟩
          intro x y hAdj hEq
          exact (hc hAdj hEq).elim

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1
