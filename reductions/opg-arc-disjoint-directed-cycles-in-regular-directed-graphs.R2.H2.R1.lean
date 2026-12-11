import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2

-- Reduction opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R2.H2.R1 of step opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R2.H2
-- The length-two cycle construction adapts @Oceanswave's proof of the symmetric case.
-- Credit: @para1lel

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R1

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

/-!
A cut with no crossing arcs allows restriction to one side without changing
any indegree or outdegree. The cycles found there remain arc-disjoint in the
original digraph. In a weakly connected digraph, each reciprocal pair is a
length-two cycle, and distinct unordered pairs give disjoint arc sets. This
settles graphs with enough reciprocal pairs even if other arcs are present.
The residual cases have either no reciprocal pair or a positive number below
the required packing size.
-/

private theorem restrictedCard {V : Type} [Fintype V] (S : Finset V)
    (P : V → Prop) [DecidablePred P] (closed : ∀ v, P v → v ∈ S) :
    (Finset.univ.filter (fun v : ↥S => P v)).card = (Finset.univ.filter P).card := by
  classical
  let incl : ↥S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : (Finset.univ.filter (fun v : ↥S => P v)).map incl = Finset.univ.filter P := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, h, rfl⟩
      exact h
    · exact fun h => ⟨⟨v, closed v h⟩, h, rfl⟩
  rw [← hmap, Finset.card_map]

private theorem liftCycles {V : Type} (S : Finset V) (G : Digraph V) {m : ℕ}
    (len : Fin m → ℕ) (c : ∀ j, Fin (len j) → ↥S)
    (cyclic : ∀ j, IsDirectedCycle (⟨fun u v : ↥S => G.Adj u v⟩ : Digraph ↥S) (c j))
    (disjoint : ∀ i j, i ≠ j → Disjoint (arcSet (c i)) (arcSet (c j))) :
    ∃ (len : Fin m → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  refine ⟨len, fun j u => (c j u).val, ?_, ?_⟩
  · intro j
    obtain ⟨hl, hi, ha⟩ := cyclic j
    exact ⟨hl, Subtype.val_injective.comp hi, ha⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have hp : (c j b, c j (finRotate (len j) b)) = (c i a, c i (finRotate (len i) a)) :=
      Prod.ext (Subtype.ext (congrArg Prod.fst hb)) (Subtype.ext (congrArg Prod.snd hb))
    exact Set.disjoint_left.mp (disjoint i j hij) ⟨a, rfl⟩ ⟨b, hp⟩

private theorem reciprocalCycles {V : Type} [Fintype V] (G : Digraph V)
    (loopless : ∀ v, ¬ G.Adj v v) {m : ℕ}
    (count : m ≤ ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard) :
    ∃ (len : Fin m → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  classical
  let R : Set (Sym2 V) := {e | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u}
  let : Fintype R := Fintype.ofFinite R
  have hcard : m ≤ Fintype.card R := by simpa only [Set.fintypeCard_eq_ncard] using count
  let edge : Fin m ↪ R := (Fin.castLEEmb hcard).trans (Fintype.equivFin R).symm.toEmbedding
  have endpoints (j : Fin m) : ∃ a b, (edge j).val = s(a, b) ∧ G.Adj a b ∧ G.Adj b a :=
    (edge j).property
  choose a b he hab hba using endpoints
  have hne (j : Fin m) : a j ≠ b j := fun h => loopless (a j) (h ▸ hab j)
  let c (j : Fin m) : Fin 2 → V := ![a j, b j]
  have rot0 : finRotate 2 0 = 1 := finRotate_of_lt (by omega : 0 < 1)
  have rot1 : finRotate 2 1 = 0 := finRotate_last
  have edgeAt (j : Fin m) (t : Fin 2) : s(c j t, c j (finRotate 2 t)) = (edge j).val := by
    fin_cases t
    · simpa [c, rot0] using (he j).symm
    · simpa [c, rot1, Sym2.eq_swap (a := b j) (b := a j)] using (he j).symm
  refine ⟨fun _ => 2, c, ?_, ?_⟩
  · intro j
    refine ⟨le_rfl, ?_, ?_⟩
    · intro x y h
      fin_cases x <;> fin_cases y <;> simp_all [c]
      exact hne j h.symm
    · intro t
      fin_cases t
      · simpa [c, rot0] using hab j
      · simpa [c, rot1] using hba j
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have heq := congrArg (fun p : V × V => s(p.1, p.2)) hy
    change s(c j y, c j (finRotate 2 y)) = s(c i x, c i (finRotate 2 x)) at heq
    rw [edgeAt, edgeAt] at heq
    exact hij (edge.injective (Subtype.ext heq)).symm

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 2 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∨ G.Adj v u) →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 2 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∨ G.Adj v u) →
    (∃ u v, G.Adj u v ∧ G.Adj v u) →
    ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard <
      (k + 1).choose 2 →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2.H2 := by
  intro oriented mixed V _ _ _ G _ k hk hLoop hOut hIn
  classical
  suffices general : ∀ n : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W],
      Fintype.card W = n → ∀ D : Digraph W, ∀ [DecidableRel D.Adj],
      (∀ v, ¬ D.Adj v v) →
      (∀ v, (Finset.univ.filter (fun w => D.Adj v w)).card = k) →
      (∀ v, (Finset.univ.filter (fun w => D.Adj w v)).card = k) →
      ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → W),
        (∀ j, IsDirectedCycle D (cyc j)) ∧
        ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) by
    exact general (Fintype.card V) V rfl G hLoop hOut hIn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ hn D _ hLoop hOut hIn
    by_cases disconnected : ∃ S : Finset W, S.Nonempty ∧ S ≠ Finset.univ ∧
        ∀ u ∈ S, ∀ v ∉ S, ¬ D.Adj u v ∧ ¬ D.Adj v u
    · obtain ⟨S, hS, proper, hClosed⟩ := disconnected
      let : Nonempty ↥S := hS.to_subtype
      have smaller : Fintype.card ↥S < n := by
        rw [Fintype.card_coe, ← hn]
        exact (Finset.card_lt_iff_ne_univ S).mpr proper
      let K : Digraph ↥S := ⟨fun u v => D.Adj u v⟩
      let : DecidableRel K.Adj := fun u v => ‹DecidableRel D.Adj› u v
      have hOut' (u : ↥S) : (Finset.univ.filter (fun w => K.Adj u w)).card = k := by
        refine (restrictedCard S (fun w => D.Adj u w) (fun v hv => ?_)).trans (hOut u)
        by_contra h
        exact (hClosed u u.property v h).1 hv
      have hIn' (u : ↥S) : (Finset.univ.filter (fun w => K.Adj w u)).card = k := by
        refine (restrictedCard S (fun w => D.Adj w u) (fun v hv => ?_)).trans (hIn u)
        by_contra h
        exact (hClosed u u.property v h).2 hv
      obtain ⟨len, c, hC, hDisj⟩ :=
        ih (Fintype.card ↥S) smaller ↥S rfl K (fun u => hLoop u) hOut' hIn'
      exact liftCycles S D len c hC hDisj
    · have connected (S : Finset W) (hS : S.Nonempty) (proper : S ≠ Finset.univ) :
          ∃ u ∈ S, ∃ v ∉ S, D.Adj u v ∨ D.Adj v u := by
        by_contra h
        apply disconnected
        refine ⟨S, hS, proper, ?_⟩
        intro u hu v hv
        exact ⟨fun a => h ⟨u, hu, v, hv, Or.inl a⟩, fun a => h ⟨u, hu, v, hv, Or.inr a⟩⟩
      by_cases enough : (k + 1).choose 2 ≤
          ({e : Sym2 W | ∃ u v, e = s(u, v) ∧ D.Adj u v ∧ D.Adj v u} : Set (Sym2 W)).ncard
      · exact reciprocalCycles D hLoop enough
      by_cases pair : ∃ u v, D.Adj u v ∧ D.Adj v u
      · exact mixed W D k hk hLoop hOut hIn connected pair (lt_of_not_ge enough)
      · exact oriented W D k hk hLoop hOut hIn connected
          (fun u v huv hvu => pair ⟨u, v, huv, hvu⟩)

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R1
