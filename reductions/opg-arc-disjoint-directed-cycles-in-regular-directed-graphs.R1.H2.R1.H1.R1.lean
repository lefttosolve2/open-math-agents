import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R1

/-!
A minimal nonempty set closed under outgoing arcs induces a strongly
connected digraph. Every vertex in the set keeps all its outgoing arcs.
Double counting the internal arcs gives full indegree at every vertex too.
The already established order-equality case applies within this component.
The remaining oriented components separate into tournaments and digraphs
with a nonadjacent pair.
-/

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R1_H1_R1

open Finset OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

private lemma internal_degrees {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V)
    (hclosed : ∀ ⦃x y⦄, x ∈ S → G.Adj x y → y ∈ S)
    (ho : ∀ v, (univ.filter (G.Adj v)).card = k)
    (hi : ∀ v, (univ.filter (fun w => G.Adj w v)).card = k) :
    (∀ v ∈ S, (S.filter (G.Adj v)).card = k) ∧
    (∀ v ∈ S, (S.filter (fun w => G.Adj w v)).card = k) := by
  have out_eq (v : V) (hv : v ∈ S) : S.filter (G.Adj v) = univ.filter (G.Adj v) := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨hclosed hv h, h⟩⟩
  have hOut v hv := (congrArg Finset.card (out_eq v hv)).trans (ho v)
  have hInLe (v : V) : (S.filter (fun w => G.Adj w v)).card ≤ k := by
    rw [← hi v]
    exact card_le_card (filter_subset_filter _ (subset_univ S))
  have hCount : (∑ v ∈ S, (S.filter (fun w => G.Adj w v)).card) = ∑ _v ∈ S, k := by
    calc
      _ = ∑ v ∈ S, ∑ w ∈ S, if G.Adj w v then 1 else 0 := by simp
      _ = ∑ w ∈ S, ∑ v ∈ S, if G.Adj w v then 1 else 0 := sum_comm
      _ = ∑ w ∈ S, (S.filter (G.Adj w)).card := by simp
      _ = ∑ _v ∈ S, k := sum_congr rfl hOut
  refine ⟨hOut, fun v hv => (hInLe v).antisymm ?_⟩
  by_contra! hlt
  have h := sum_lt_sum (fun w _ => hInLe w) ⟨v, hv, hlt⟩
  exact (ne_of_lt h) hCount

private lemma count_subtype {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (p : V → Prop) [DecidablePred p] :
    (univ.filter (fun v : {x // x ∈ S} => p v.val)).card = (S.filter p).card := by
  apply card_bij (fun v _ => v.val)
  · intro v hv
    exact mem_filter.mpr ⟨v.property, (mem_filter.mp hv).2⟩
  · intro v _ w _ h
    exact Subtype.ext h
  · intro v hv
    exact ⟨⟨v, (mem_filter.mp hv).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩, rfl⟩

/-- The strict-backward-bound case for regular tournaments. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ u v, u ≠ v → G.Adj u v ∨ G.Adj v u) →
    (∀ e : Fin (Fintype.card V) ≃ V,
      (k + 1).choose 2 < ∑ v, (univ.filter (fun u => v < u ∧ G.Adj (e u) (e v))).card) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- The strict-backward-bound case for strongly connected oriented non-tournaments. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (∀ e : Fin (Fintype.card V) ≃ V,
      (k + 1).choose 2 < ∑ v, (univ.filter (fun u => v < u ∧ G.Adj (e u) (e v))).card) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R1.H1 := by
  intro hTour hGeneral V _ _ _ G _ k hloops hout hin horient _
  classical
  have exists_closed : ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧ S.Nonempty ∧
      ∀ ⦃x y⦄, x ∈ S → G.Adj x y → y ∈ S :=
    ⟨univ.card, univ, rfl, univ_nonempty, fun _ _ _ _ => mem_univ _⟩
  obtain ⟨S, hSCard, ⟨root, hroot⟩, hSClosed⟩ := Nat.find_spec exists_closed
  let U := {v // v ∈ S}
  letI : Nonempty U := ⟨⟨root, hroot⟩⟩
  let J : Digraph U := ⟨fun x y => G.Adj x.val y.val⟩
  letI : DecidableRel J.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
  have hstrong (x y : U) : Relation.ReflTransGen J.Adj x y := by
    let T := S.filter (fun v => ∃ hv : v ∈ S, Relation.ReflTransGen J.Adj x ⟨v, hv⟩)
    have hTx : x.val ∈ T := mem_filter.mpr ⟨x.property, x.property, .refl⟩
    have hTClosed ⦃a b⦄ (ha : a ∈ T) (hab : G.Adj a b) : b ∈ T := by
      obtain ⟨haS, ha', hreach⟩ := mem_filter.mp ha
      have hbS := hSClosed haS hab
      exact mem_filter.mpr ⟨hbS, hbS, hreach.tail (show J.Adj ⟨a, ha'⟩ ⟨b, hbS⟩ from hab)⟩
    have hST : S.card ≤ T.card := hSCard.trans_le (Nat.find_min' exists_closed
      ⟨T, rfl, ⟨_, hTx⟩, @hTClosed⟩)
    have heq : T = S := eq_of_subset_of_card_le (filter_subset _ _) hST
    have hyT : y.val ∈ T := heq.symm ▸ y.property
    obtain ⟨_, hy, hyreach⟩ := mem_filter.mp hyT
    exact hyreach
  obtain ⟨hOut, hIn⟩ := internal_degrees G k S @hSClosed hout hin
  have hJOut (v : U) : (univ.filter (J.Adj v)).card = k :=
    (count_subtype S (G.Adj v.val)).trans (hOut v.val v.property)
  have hJIn (v : U) : (univ.filter (fun w => J.Adj w v)).card = k :=
    (count_subtype S (fun w => G.Adj w v.val)).trans (hIn v.val v.property)
  have hJLoops (v : U) : ¬ J.Adj v v := hloops v.val
  have hJOrient (u v : U) : J.Adj u v → ¬ J.Adj v u := horient u.val v.val
  have packed : ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → U),
      (∀ j, IsDirectedCycle J (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
    by_cases hstrict : ∀ e : Fin (Fintype.card U) ≃ U,
        (k + 1).choose 2 < ∑ v, (univ.filter (fun u => v < u ∧ J.Adj (e u) (e v))).card
    · by_cases hcomplete : ∀ u v : U, u ≠ v → J.Adj u v ∨ J.Adj v u
      · exact hTour U J k hJLoops hJOut hJIn hJOrient hcomplete hstrict
      · push Not at hcomplete
        exact hGeneral U J k hJLoops hJOut hJIn hJOrient hstrong hcomplete hstrict
    · push Not at hstrict
      obtain ⟨e, he⟩ := hstrict
      exact OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R1.packed_of_order
        J k hJLoops hJOut hJIn e he
  obtain ⟨len, cyc, hcyc, hdis⟩ := packed
  refine ⟨len, fun i j => (cyc i j).val, ?_, ?_⟩
  · intro i
    exact ⟨(hcyc i).1, Subtype.val_injective.comp (hcyc i).2.1, (hcyc i).2.2⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    have hArc : (cyc j b, cyc j (finRotate _ b)) = (cyc i a, cyc i (finRotate _ a)) :=
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    exact Set.disjoint_left.mp (hdis i j hij) ⟨a, rfl⟩ ⟨b, hArc⟩

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R1_H1_R1
