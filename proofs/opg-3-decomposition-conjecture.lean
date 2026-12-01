import OMAStatements.S_opg_3_decomposition_conjecture

/-
# The 3-Decomposition Conjecture (lefttosolve.com problem opg-3-decomposition-conjecture)

Ported and adapted for lefttosolve.com from the Lean formalization accompanying

  Jicheng Ma, Matching complements in subcubic graphs and a proof of the 3-Decomposition
  Conjecture, arXiv:2608.25385 (https://arxiv.org/abs/2608.25385),
  repository: https://github.com/mjc191812/The-3-Decomposition-Conjecture
  (commit 6deef723776c7723f7549b58c0fe9a46f6e56cb0),

which is licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). All mathematical content and nearly all of the
Lean code below is the work of the original author; the lemma names are theirs.

Changes made in the port (this file is a modified version of the original work):
* the modules of the original project (all except the axiom-audit and comparator files) are
  concatenated in dependency order into this single file, each inside its own `section`, and
  everything is placed in the namespace `OMA3D`;
* the code is adapted to the Lean and Mathlib versions of the lefttosolve.com checker
  (Lean v4.33.1): a few lemmas missing from that Mathlib are proved in the section `Compat`,
  the `grind` calls in one proof get an extra hint, and the three `@[simps]` attributes are replaced by
  explicit `@[simp]` lemmas;
* a final section `Bridge` (new) derives the simple-graph statement of the site from the
  multigraph theorem `ThreeDecomposition.threeDecompositionConjecture` of the original work.
-/

namespace OMA3D

-- Original file: ThreeDecomposition/Basic/Definitions.lean
section

/-!
# Basic definitions for the matching-complement theorem

The definitions in this file are deliberately thin wrappers around Mathlib's
`SimpleGraph`, finite-degree, subgraph, matching, and edge-deletion APIs.
-/

namespace ThreeDecomposition

open SimpleGraph

section Compat

/-! Compatibility lemmas (added in the port to an older Mathlib). -/

lemma ncard_neighborSet {V : Type*} {G : SimpleGraph V} (v : V) [Fintype (G.neighborSet v)] :
    (G.neighborSet v).ncard = G.degree v := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, SimpleGraph.card_neighborSet_eq_degree]

lemma connected_deleteEdges_of_not_isBridge' {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {e : Sym2 V} (h : ¬ G.IsBridge e) : (G.deleteEdges {e}).Connected := by
  revert h
  refine Sym2.ind (fun x y h => ?_) e
  exact hconn.connected_delete_edge_of_not_isBridge h

lemma reachable_deleteEdges_of_not_isBridge' {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) {e : Sym2 V} (hnb : ¬ G.IsBridge e) :
    (G.deleteEdges {e}).Reachable u v := by
  revert hnb
  refine Sym2.ind (fun x y hnb => ?_) e
  rw [isBridge_iff, not_not] at hnb
  have step : ∀ a b, G.Adj a b → (G.deleteEdges {s(x, y)}).Reachable a b := by
    intro a b hab
    by_cases he : s(a, b) = s(x, y)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnb
      · exact hnb.symm
    · exact Adj.reachable (deleteEdges_adj.mpr ⟨hab, by simpa using he⟩)
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (step _ _ hadj).trans ih

end Compat

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev terminals (G : SimpleGraph V) [DecidableRel G.Adj] : Set V :=
  {v | G.degree v = 2}

abbrev cubicVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Set V :=
  {v | G.degree v = 3}

def Is23Graph (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v = 2 ∨ G.degree v = 3

def IsBridgeless (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → ¬G.IsBridge e

def cyclomaticNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) + 1

def deletedMatching (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph) : SimpleGraph V :=
  G.deleteEdges M.edgeSet

/--
The residual graph consists of a terminal-containing tree and cycle components.
The tree is represented on its own vertex subtype; `spanningCoe` embeds it in
the ambient vertex type.  The degree equations make the residual edges
incident to the tree exactly the tree edges, while every residual vertex
outside the tree has degree two.
-/
def IsTerminalTreeCycles (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) (M : G.Subgraph) : Prop := by
  classical
  exact
  M.IsMatching ∧
    ∃ (U : Set V) (T : SimpleGraph U),
      T.IsTree ∧
      S ⊆ U ∧
      T.spanningCoe ≤ deletedMatching G M ∧
      (∀ v : U, (deletedMatching G M).degree v = T.degree v) ∧
      (∀ v : V, v ∉ U → (deletedMatching G M).degree v = 2)

def TerminalSelectionStatement (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) : Prop :=
  ∃ M : G.Subgraph,
    M.IsMatching ∧
      (M.edgeSet.ncard : ℤ) = cyclomaticNumber G ∧
      IsTerminalTreeCycles G S M

def IsTerminalSelectionInstance (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ IsBridgeless G ∧ Is23Graph G

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/Basic/Lemmas.lean
section

/-!
# Basic lemmas on `{2,3}`-graphs and bridgeless graphs

This module collects the elementary degree-sum consequences for `{2,3}`-graphs
(Section 3.1 of the paper), thin wrappers around Mathlib's bridge-and-cycle
characterization, and small sanity-check examples.

## Handshake-derived counting lemmas
-/

namespace ThreeDecomposition

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V]

def terminalFinset (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v => G.degree v = 2)

def cubicFinset (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v => G.degree v = 3)

lemma terminals_eq_terminalFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    (terminals G).toFinset = terminalFinset G := by
  ext v
  simp [terminals, terminalFinset]

lemma cubicVertices_eq_cubicFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    (cubicVertices G).toFinset = cubicFinset G := by
  ext v
  simp [cubicVertices, cubicFinset]

lemma terminal_cubic_disjoint (G : SimpleGraph V) [DecidableRel G.Adj] :
    Disjoint (terminalFinset G) (cubicFinset G) := by
  classical
  rw [Finset.disjoint_left]
  intro v h₂ h₃
  simp only [terminalFinset, cubicFinset, Finset.mem_filter, Finset.mem_univ,
    true_and] at h₂ h₃
  omega

lemma terminal_cubic_union [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Is23Graph G) :
    terminalFinset G ∪ cubicFinset G = Finset.univ := by
  classical
  ext v
  simpa [terminalFinset, cubicFinset] using hG v

lemma degree_ge_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Is23Graph G) (v : V) :
    2 ≤ G.degree v := by
  rcases hG v with h₂ | h₃ <;> omega

lemma terminal_cubic_card_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Is23Graph G) :
    (terminalFinset G).card + (cubicFinset G).card = Fintype.card V := by
  classical
  have hdis := terminal_cubic_disjoint G
  have hun := terminal_cubic_union G hG
  have hc := Finset.card_union_of_disjoint hdis
  rw [hun] at hc
  simp only [Finset.card_univ] at hc
  exact hc.symm

lemma sum_degrees_eq_terminal_cubic (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Is23Graph G) :
    (∑ v : V, G.degree v) =
      2 * (terminalFinset G).card + 3 * (cubicFinset G).card := by
  classical
  have hdis := terminal_cubic_disjoint G
  have hun := terminal_cubic_union G hG
  have hsum := Finset.sum_union hdis (f := fun v : V => G.degree v)
  rw [hun] at hsum
  rw [hsum]
  have hterm : (terminalFinset G).sum (fun v => G.degree v) =
      2 * (terminalFinset G).card := by
    calc
      (terminalFinset G).sum (fun v => G.degree v) =
          (terminalFinset G).sum (fun _ => (2 : ℕ)) := by
            apply Finset.sum_congr rfl
            intro v hv
            exact (Finset.mem_filter.mp hv).2
      _ = 2 * (terminalFinset G).card := by simp [Nat.mul_comm]
  have hcubic : (cubicFinset G).sum (fun v => G.degree v) =
      3 * (cubicFinset G).card := by
    calc
      (cubicFinset G).sum (fun v => G.degree v) =
          (cubicFinset G).sum (fun _ => (3 : ℕ)) := by
            apply Finset.sum_congr rfl
            intro v hv
            exact (Finset.mem_filter.mp hv).2
      _ = 3 * (cubicFinset G).card := by simp [Nat.mul_comm]
  rw [hterm, hcubic]

lemma edge_card_formula (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Is23Graph G) :
    2 * G.edgeFinset.card =
      2 * (terminalFinset G).card + 3 * (cubicFinset G).card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact sum_degrees_eq_terminal_cubic G hG

lemma cubicFinset_even (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Is23Graph G) :
    Even (cubicFinset G).card := by
  have hodd := G.even_card_odd_degree_vertices
  have heq : (Finset.univ.filter (fun v : V => Odd (G.degree v))) = cubicFinset G := by
    ext v
    simp only [cubicFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hG v with h2 | h3
    · simp [h2]
    · rw [h3]
      decide
  rw [← heq]
  exact hodd

def targetMatchingSize (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  cyclomaticNumber G

lemma twice_targetMatchingSize (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Is23Graph G) :
    2 * targetMatchingSize G =
      (Fintype.card V : ℤ) - (terminalFinset G).card + 2 := by
  have hcard : (Fintype.card V : ℤ) =
      (terminalFinset G).card + (cubicFinset G).card := by
    exact_mod_cast (terminal_cubic_card_add G hG).symm
  have hedge := edge_card_formula G hG
  have hedge' : (2 : ℤ) * (G.edgeFinset.card : ℤ) =
      2 * (terminalFinset G).card + 3 * (cubicFinset G).card := by
    exact_mod_cast hedge
  unfold targetMatchingSize cyclomaticNumber
  omega

end ThreeDecomposition

/-!
## Bridgelessness wrappers

Every edge of a bridgeless graph lies on a cycle, and deleting a non-bridge
from a connected graph preserves connectivity.
-/

namespace ThreeDecomposition

open SimpleGraph

variable {V : Type*}

lemma IsBridgeless.not_isBridge {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsBridgeless G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ¬ G.IsBridge e := by
  exact hG he

lemma IsBridgeless.exists_cycle_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsBridgeless G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ e ∈ p.edges := by
  have hnb : ¬ G.IsBridge e := hG he
  rw [SimpleGraph.isBridge_iff_forall_cycle_notMem he] at hnb
  push Not at hnb
  exact hnb

lemma IsBridgeless.connected_deleteEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : IsBridgeless G)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).Connected := by
  exact connected_deleteEdges_of_not_isBridge' hconn (hG he)

end ThreeDecomposition

/-!
## Small finite examples
-/

namespace ThreeDecomposition

open SimpleGraph

example : Is23Graph (cycleGraph 3) := by
  intro v
  left
  simpa using (cycleGraph_degree_three_le (n := 0) (v := v))

example : Is23Graph (cycleGraph 4) := by
  intro v
  left
  simpa using (cycleGraph_degree_three_le (n := 1) (v := v))

example : Is23Graph (completeGraph (Fin 4)) := by
  intro v
  right
  simp [SimpleGraph.degree, Finset.card_compl]

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/Basic/Fragile.lean
section

/-!
# Fragile graphs and tree–matching decompositions (simple graphs)

Definitions used in the statement of Theorem 1.4.
-/

namespace ThreeDecomposition

open SimpleGraph

variable {V : Type*}

/-- Every cycle of `G` is separating: deleting the edges of any cycle disconnects `G`. -/
def IsFragile (G : SimpleGraph V) : Prop :=
  ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → ¬(G.deleteEdges {e | e ∈ p.edges}).Connected

/-- Every vertex has degree at most three. -/
def IsSubcubic [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, G.degree v ≤ 3

/-- `E(G) = E(T) ⊔ E(M)` for a spanning tree `T` of `G` and a matching `M` of `G`. -/
def HasTreeMatchingDecomposition (G : SimpleGraph V) : Prop :=
  ∃ (T : SimpleGraph V) (M : G.Subgraph), T ≤ G ∧ T.IsTree ∧ M.IsMatching ∧
    Disjoint T.edgeSet M.edgeSet ∧ T.edgeSet ∪ M.edgeSet = G.edgeSet

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/External/SpecifiedEdgeMatching.lean
section

/-!
# Specified-edge perfect matchings

Schönberger's theorem (Theorem 2.1 of the paper) follows by applying Tutte's theorem
after deleting the endpoints of the specified edge.
-/

namespace ThreeDecomposition

open SimpleGraph
open scoped BigOperators

universe u

variable {V : Type u}

section CutCounting

variable [Fintype V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Darts starting in a vertex set. -/
private noncomputable def dartsFrom (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Set V) : Finset G.Dart := by
  classical
  exact Finset.univ.filter (fun d => d.fst ∈ A)

/-- Each edge of the cut is represented once, oriented out of the set. -/
private noncomputable def cutDarts (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Set V) : Finset G.Dart := by
  classical
  exact (dartsFrom G A).filter (fun d => d.snd ∉ A)

@[simp] private lemma mem_dartsFrom {A : Set V} {d : G.Dart} :
    d ∈ dartsFrom G A ↔ d.fst ∈ A := by
  classical
  simp [dartsFrom]

@[simp] private lemma mem_cutDarts {A : Set V} {d : G.Dart} :
    d ∈ cutDarts G A ↔ d.fst ∈ A ∧ d.snd ∉ A := by
  classical
  simp [cutDarts]

private lemma card_dartsFrom (hcubic : ∀ v, G.degree v = 3) (A : Set V) :
    (dartsFrom G A).card = 3 * A.ncard := by
  classical
  calc
    (dartsFrom G A).card =
        ∑ x ∈ A.toFinset, ((dartsFrom G A).filter (fun d => d.fst = x)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun d => d.fst)
        (fun d hd => Set.mem_toFinset.mpr (mem_dartsFrom.mp hd))
    _ = ∑ x ∈ A.toFinset, G.degree x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← G.dart_fst_fiber_card_eq_degree x]
      congr 1
      ext d
      simp [and_iff_right_of_imp (fun h : d.fst = x => h ▸ Set.mem_toFinset.mp hx)]
    _ = 3 * A.ncard := by simp [hcubic, Set.ncard_eq_toFinset_card', Nat.mul_comm]

private lemma card_cutDarts_add_inner (A : Set V) :
    (cutDarts G A).card + 2 * (G.induce A).edgeSet.ncard = (dartsFrom G A).card := by
  classical
  let inner := (dartsFrom G A).filter (fun d => d.snd ∈ A)
  let equiv : (G.induce A).Dart ≃ ↥inner :=
    { toFun := fun d => ⟨⟨(d.fst.val, d.snd.val), d.adj⟩,
        Finset.mem_filter.mpr ⟨mem_dartsFrom.mpr d.fst.property, d.snd.property⟩⟩
      invFun := fun d =>
        let h := Finset.mem_filter.mp d.property
        ⟨(⟨d.val.fst, mem_dartsFrom.mp h.1⟩, ⟨d.val.snd, h.2⟩), d.val.adj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hinner : 2 * (G.induce A).edgeSet.ncard = inner.card := by
    have hdarts := (G.induce A).dart_card_eq_twice_card_edges
    rw [edgeFinset, ← Set.ncard_eq_toFinset_card'] at hdarts
    exact hdarts.symm.trans ((Fintype.card_congr equiv).trans (Fintype.card_coe inner))
  rw [hinner, add_comm]
  exact Finset.card_filter_add_card_filter_not (fun d : G.Dart => d.snd ∈ A)

private lemma card_cutDarts_ne_one
    (hdelete : ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Connected) (A : Set V) :
    (cutDarts G A).card ≠ 1 := by
  classical
  intro hcard
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
  have hcut := mem_cutDarts.mp (show d ∈ cutDarts G A by simp [hd])
  have hstep {a b : V} (hab : (G.deleteEdges {d.edge}).Adj a b) (ha : a ∈ A) : b ∈ A := by
    by_contra hb
    obtain ⟨habG, hn⟩ := deleteEdges_adj.mp hab
    let e : G.Dart := ⟨(a, b), habG⟩
    have he : e ∈ cutDarts G A := mem_cutDarts.mpr ⟨ha, hb⟩
    have hed : e = d := by simpa [hd] using he
    exact hn (Set.mem_singleton_iff.mpr (congrArg Dart.edge hed))
  have hwalk {a b : V} (p : (G.deleteEdges {d.edge}).Walk a b) : a ∈ A → b ∈ A := by
    induction p with
    | nil => exact id
    | cons hab _ ih => exact fun ha => ih (hstep hab ha)
  obtain ⟨p⟩ := (hdelete d.edge d.edge_mem).preconnected d.fst d.snd
  exact hcut.2 (hwalk p hcut.1)

private lemma three_le_card_cutDarts (hcubic : ∀ v, G.degree v = 3)
    (hdelete : ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Connected) {A : Set V} (hodd : Odd A.ncard) :
    3 ≤ (cutDarts G A).card := by
  have hsum := card_cutDarts_add_inner (G := G) A
  rw [card_dartsFrom hcubic] at hsum
  have hne := card_cutDarts_ne_one hdelete A
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Sum the cut bounds for the odd components in the graph remaining after vertex deletion.
The induced graph is presented by an embedding with image the complement of the deleted set. -/
private lemma oddComponents_cut_bound {X : Type*} [Finite X]
    (K : SimpleGraph X) (f : X ↪ V) (W : Set V)
    (hf : Set.range f = Wᶜ) (hadj : ∀ a b, G.Adj (f a) (f b) → K.Adj a b)
    (hcubic : ∀ v, G.degree v = 3)
    (hdelete : ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Connected)
    {u v : V} (huv : G.Adj u v) (hu : u ∈ W) (hv : v ∈ W) :
    3 * K.oddComponents.ncard + 2 ≤ 3 * W.ncard := by
  classical
  let boundary (C : K.ConnectedComponent) := cutDarts G (f '' C.supp)
  let oddFinite := Set.toFinite K.oddComponents
  let odd := oddFinite.toFinset
  let e : G.Dart := ⟨(u, v), huv⟩
  have hinside (C : K.ConnectedComponent) {d : G.Dart} (hd : d ∈ boundary C) :
      d.fst ∉ W ∧ d.snd ∈ W := by
    obtain ⟨⟨a, ha, hda⟩, hnd⟩ := mem_cutDarts.mp hd
    refine ⟨?_, ?_⟩
    · have ha' : d.fst ∈ Set.range f := ⟨a, hda⟩
      rwa [hf] at ha'
    · by_contra hb
      have hb' : d.snd ∈ Set.range f := by rwa [hf]
      obtain ⟨b, hdb⟩ := hb'
      apply hnd
      refine ⟨b, C.mem_supp_of_adj_mem_supp ha (hadj a b ?_), hdb⟩
      simpa only [hda, hdb] using d.adj
  have hdis : (odd : Set K.ConnectedComponent).PairwiseDisjoint boundary := by
    intro C _ D _ hCD
    refine Finset.disjoint_left.mpr fun d hdC hdD => ?_
    obtain ⟨a, ha, heqa⟩ := (mem_cutDarts.mp hdC).1
    obtain ⟨b, hb, heqb⟩ := (mem_cutDarts.mp hdD).1
    have hab := f.injective (heqa.trans heqb.symm)
    subst b
    exact (Set.disjoint_left.mp (K.pairwise_disjoint_supp_connectedComponent hCD)) ha hb
  have hlower : 3 * K.oddComponents.ncard ≤ (odd.biUnion boundary).card := by
    have hsum : (∑ _ ∈ odd, (3 : ℕ)) ≤ ∑ C ∈ odd, (boundary C).card := by
      apply Finset.sum_le_sum
      intro C hC
      apply three_le_card_cutDarts hcubic hdelete
      rw [Set.ncard_image_of_injective _ f.injective]
      exact oddFinite.mem_toFinset.mp hC
    rw [Finset.card_biUnion hdis, Set.ncard_eq_toFinset_card _ oddFinite]
    rw [Finset.sum_const_nat (s := odd) (f := fun _ => 3) (fun _ _ => rfl),
      Nat.mul_comm odd.card 3] at hsum
    exact hsum
  -- Reverse the crossing darts to count them among the darts starting in W.
  -- The two directions of uv are additional because both endpoints lie in W.
  have hupper : (odd.biUnion boundary).card + 2 ≤ (dartsFrom G W).card := by
    let reversed := (odd.biUnion boundary).image Dart.symm
    have hcard : reversed.card = (odd.biUnion boundary).card :=
      Finset.card_image_of_injective _ Dart.symm_involutive.injective
    have hends {d : G.Dart} (hd : d ∈ reversed) : d.fst ∈ W ∧ d.snd ∉ W := by
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨C, _, hC⟩ := Finset.mem_biUnion.mp hd'
      exact ⟨(hinside C hC).2, (hinside C hC).1⟩
    have hd : Disjoint reversed {e, e.symm} := by
      apply Finset.disjoint_left.mpr
      intro d hd hd'
      have h := (hends hd).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
      rcases hd' with rfl | rfl
      · exact h hv
      · exact h hu
    have hsub : reversed ∪ {e, e.symm} ⊆ dartsFrom G W := by
      intro d hd
      apply mem_dartsFrom.mpr
      rcases Finset.mem_union.mp hd with hd | hd
      · exact (hends hd).1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact hu
        · exact hv
    have hpair : ({e, e.symm} : Finset G.Dart).card = 2 := by simp [e.symm_ne.symm]
    simpa only [Finset.card_union_of_disjoint hd, hcard, hpair] using
      Finset.card_le_card hsub
  rw [card_dartsFrom hcubic] at hupper
  omega

end CutCounting

/-- Schönberger's theorem (Theorem 2.1): every finite connected bridgeless
cubic simple graph has a perfect matching containing any prescribed edge. -/
theorem exists_perfect_matching_containing_edge [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hbridge : IsBridgeless G)
    (hcubic : ∀ v : V, (G.neighborSet v).ncard = 3)
    {u v : V} (huv : G.Adj u v) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.Adj u v := by
  classical
  cases nonempty_fintype V
  have hdelete (e : Sym2 V) (he : e ∈ G.edgeSet) : (G.deleteEdges {e}).Connected :=
    connected_deleteEdges_of_not_isBridge' hconn (hbridge he)
  have hdegree (x : V) : G.degree x = 3 := by
    rw [← ncard_neighborSet]
    exact hcubic x
  have heven : Even (Nat.card V) := by
    simpa [Nat.card_eq_fintype_card, hdegree, show Odd (3 : ℕ) by decide] using
      G.even_card_odd_degree_vertices
  let R := (⊤ : G.Subgraph).deleteVerts ({u, v} : Set V)
  have hR (x : V) : x ∈ R.verts ↔ x ∉ ({u, v} : Set V) := by
    simp [R]
  obtain ⟨M, hM⟩ : ∃ M : R.coe.Subgraph, M.IsPerfectMatching := SimpleGraph.tutte.mpr (by
    intro S
    let L := (⊤ : R.coe.Subgraph).deleteVerts S
    let f : L.verts ↪ V :=
      ⟨fun x => x.val.val, Subtype.val_injective.comp Subtype.val_injective⟩
    let W : Set V := ({u, v} : Set V) ∪ (Subtype.val '' S)
    have hL (x : R.verts) : x ∈ L.verts ↔ x ∉ S := by
      simp [L]
    have hdis : Disjoint ({u, v} : Set V) (Subtype.val '' S) := by
      refine Set.disjoint_left.mpr fun x hx hxS => ?_
      obtain ⟨a, _, rfl⟩ := hxS
      exact (hR a.val).mp a.property hx
    have hW : W.ncard = 2 + S.ncard := by
      simp only [W, Set.ncard_union_eq hdis, Set.ncard_pair huv.ne,
        Set.ncard_image_of_injective _ Subtype.val_injective]
    have hf : Set.range f = Wᶜ := by
      ext x
      change (∃ a : L.verts, a.val.val = x) ↔ x ∉ W
      constructor
      · rintro ⟨a, rfl⟩
        rintro (ha | ⟨b, hb, hab⟩)
        · exact (hR a.val.val).mp a.val.property ha
        · have : b = a.val := Subtype.ext hab
          exact (hL a.val).mp a.property (this ▸ hb)
      · intro hx
        obtain ⟨hxR, hxS⟩ := not_or.mp hx
        let a : R.verts := ⟨x, (hR x).mpr hxR⟩
        exact ⟨⟨a, (hL a).mpr (fun ha => hxS ⟨a, ha, rfl⟩)⟩, rfl⟩
    have hadj (a b : L.verts) (h : G.Adj (f a) (f b)) : L.coe.Adj a b := by
      change L.Adj a.val b.val
      apply Subgraph.deleteVerts_adj.mpr
      refine ⟨trivial, (hL a.val).mp a.property, trivial, (hL b.val).mp b.property, ?_⟩
      change R.Adj a.val.val b.val.val
      exact Subgraph.deleteVerts_adj.mpr
        ⟨trivial, (hR _).mp a.val.property, trivial, (hR _).mp b.val.property, h⟩
    have hbound := oddComponents_cut_bound L.coe f W hf hadj hdegree hdelete huv
      (Or.inl (by simp)) (Or.inl (by simp))
    have hsize := Set.ncard_add_ncard_compl W
    rw [← hf, Set.ncard_range_of_injective f.injective, hW] at hsize
    rw [hW] at hbound
    -- The order of the remaining graph has the same parity as |S|.
    have hpar := L.coe.odd_ncard_oddComponents
    rw [Nat.odd_iff, Nat.odd_iff] at hpar
    rw [Nat.even_iff] at heven
    change ¬ S.ncard < L.coe.oddComponents.ncard
    omega)
  let P : G.Subgraph := Subgraph.coeSubgraph M
  let E := G.subgraphOfAdj huv
  have hPm : P.IsMatching := hM.1.coeSubgraph
  have hEm : E.IsMatching := Subgraph.IsMatching.subgraphOfAdj huv
  have hPverts : P.verts = R.verts := by
    ext x
    rw [Subgraph.verts_coeSubgraph]
    constructor
    · rintro ⟨a, _, rfl⟩
      exact a.property
    · intro hx
      exact ⟨⟨x, hx⟩, hM.2 _, rfl⟩
  have hEverts : E.verts = ({u, v} : Set V) := rfl
  have hdis : Disjoint P.support E.support := by
    rw [hPm.support_eq_verts, hEm.support_eq_verts, hPverts, hEverts]
    exact Set.disjoint_left.mpr fun x hx => (hR x).mp hx
  refine ⟨P ⊔ E, ⟨hPm.sup hEm hdis, ?_⟩, Subgraph.sup_adj.mpr
    (Or.inr (subgraphOfAdj_adj_self huv))⟩
  intro x
  change x ∈ P.verts ∪ E.verts
  rw [hPverts, hEverts]
  exact (em (x ∈ ({u, v} : Set V))).elim Or.inr (fun hx => Or.inl ((hR x).mpr hx))

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/Extension.lean
section

/-!
# Auxiliary cubic completions: the base case `k = 2` and Lemma 3.5

This module constructs the two cubic extensions to which Schönberger's theorem
(`exists_perfect_matching_containing_edge`) is applied:

* **Base case `k = 2`** (`exists_isPerfectMatching_of_ncard_terminals_eq_two`): attaches a copy
  of `K₄ - 01` to the two terminals `s, t` and restricts a perfect matching containing an edge
  of `G` at `s`.
* **Comparison matching for `k ≥ 3`, Lemma 3.5** (`exists_comparison_matching`): attaches a
  `k`-cycle on new vertices to the `k` terminals and restricts a perfect matching to obtain a
  matching of `G` that covers all degree-three vertices and at least one terminal.

## Extending a graph by new vertices

Given `G : SimpleGraph V`, a graph `H` on a type `W` of new vertices and a spoke relation
`S : V → W → Prop`, `extendGraph G H S` on `V ⊕ W` consists of `G`, `H`, and the spokes
`inl v - inr a` for `S v a`.
-/

namespace ThreeDecomposition

open SimpleGraph

section Restrict

variable {V X : Type*} {G : SimpleGraph V} {K : SimpleGraph X}

/-- The restriction of a subgraph `P` of `K` along a graph embedding `f : G ↪g K`: its edges are
the `P`-edges between vertices in the image of `f`, and its vertices are the endpoints of these
edges. -/
def restrictSubgraph (f : G ↪g K) (P : K.Subgraph) : G.Subgraph where
  verts := {v | ∃ w, P.Adj (f v) (f w)}
  Adj u v := P.Adj (f u) (f v)
  adj_sub h := f.map_adj_iff.mp (P.adj_sub h)
  edge_vert h := ⟨_, h⟩
  symm.symm _ _ h := h.symm

@[simp]
lemma restrictSubgraph_adj (f : G ↪g K) (P : K.Subgraph) {u v : V} :
    (restrictSubgraph f P).Adj u v ↔ P.Adj (f u) (f v) :=
  Iff.rfl

@[simp]
lemma mem_restrictSubgraph_verts (f : G ↪g K) (P : K.Subgraph) {v : V} :
    v ∈ (restrictSubgraph f P).verts ↔ ∃ w, P.Adj (f v) (f w) :=
  Iff.rfl

/-- The restriction of a matching along an embedding is a matching. -/
lemma isMatching_restrictSubgraph (f : G ↪g K) {P : K.Subgraph} (hP : P.IsMatching) :
    (restrictSubgraph f P).IsMatching := by
  rintro v ⟨w, hw⟩
  exact ⟨w, hw, fun w' hw' => f.injective (hP.eq_of_adj_left hw' hw)⟩

/-- The restriction of a perfect matching along an embedding `f` covers every vertex `v` such
that every neighbour of `f v` lies in the image of `f`. -/
lemma mem_restrictSubgraph_verts_of_neighborSet_subset (f : G ↪g K) {P : K.Subgraph}
    (hP : P.IsPerfectMatching) {v : V} (hv : K.neighborSet (f v) ⊆ Set.range f) :
    v ∈ (restrictSubgraph f P).verts := by
  obtain ⟨y, hy, -⟩ := Subgraph.isPerfectMatching_iff.mp hP (f v)
  obtain ⟨w, rfl⟩ := hv (P.adj_sub hy)
  exact ⟨w, hy⟩

end Restrict

/-- If `x - z - y` is a walk of length two, then `x` and `y` stay reachable after deleting the
edge `s(x, y)`. -/
lemma reachable_deleteEdges_of_adj_of_adj {X : Type*} {K : SimpleGraph X} {x y z : X}
    (hxz : K.Adj x z) (hzy : K.Adj z y) : (K.deleteEdges {s(x, y)}).Reachable x y := by
  refine (Adj.reachable (v := z) ?_).trans (Adj.reachable ?_)
  · exact (deleteEdges_adj ..).mpr ⟨hxz, fun h => hzy.ne (Sym2.congr_right.mp h)⟩
  · exact (deleteEdges_adj ..).mpr ⟨hzy, fun h => hxz.ne.symm (Sym2.congr_left.mp h)⟩

section Extend

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {S : V → W → Prop}

/-- The extension of `G` by the graph `H` on new vertices along the spoke relation `S`: the graph
on `V ⊕ W` containing `G` on the left, `H` on the right, and an edge `inl v - inr a` whenever
`S v a`. -/
def extendGraph (G : SimpleGraph V) (H : SimpleGraph W) (S : V → W → Prop) :
    SimpleGraph (V ⊕ W) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr a, .inr b => H.Adj a b
    | .inl u, .inr b => S u b
    | .inr a, .inl v => S v a
  symm := ⟨by rintro (u | a) (v | b) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (u | a) h; exacts [G.loopless.irrefl u h, H.loopless.irrefl a h]⟩

@[simp]
lemma extendGraph_adj_inl_inl {u v : V} :
    (extendGraph G H S).Adj (.inl u) (.inl v) ↔ G.Adj u v :=
  Iff.rfl

@[simp]
lemma extendGraph_adj_inr_inr {a b : W} :
    (extendGraph G H S).Adj (.inr a) (.inr b) ↔ H.Adj a b :=
  Iff.rfl

@[simp]
lemma extendGraph_adj_inl_inr {v : V} {a : W} :
    (extendGraph G H S).Adj (.inl v) (.inr a) ↔ S v a :=
  Iff.rfl

@[simp]
lemma extendGraph_adj_inr_inl {v : V} {a : W} :
    (extendGraph G H S).Adj (.inr a) (.inl v) ↔ S v a :=
  Iff.rfl

variable (G H S) in
/-- The embedding of `G` into its extension `extendGraph G H S`. -/
def extendGraphInl : G ↪g extendGraph G H S where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

-- Written out by hand in the port (the original uses `@[simps]`).
@[simp]
lemma extendGraphInl_apply (v : V) : extendGraphInl G H S v = Sum.inl v :=
  rfl

variable (G H S) in
/-- The embedding of `H` into the extension `extendGraph G H S`. -/
def extendGraphInr : H ↪g extendGraph G H S where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := Iff.rfl

-- Written out by hand in the port (the original uses `@[simps]`).
@[simp]
lemma extendGraphInr_apply (a : W) : extendGraphInr G H S a = Sum.inr a :=
  rfl

lemma extendGraph_neighborSet_inl (v : V) :
    (extendGraph G H S).neighborSet (.inl v) =
      Sum.inl '' G.neighborSet v ∪ Sum.inr '' {a | S v a} := by
  ext (w | b) <;> simp

lemma extendGraph_neighborSet_inr (a : W) :
    (extendGraph G H S).neighborSet (.inr a) =
      Sum.inl '' {v | S v a} ∪ Sum.inr '' H.neighborSet a := by
  ext (w | b) <;> simp

lemma ncard_neighborSet_extendGraph_inl [Finite V] [Finite W] (v : V) :
    ((extendGraph G H S).neighborSet (.inl v)).ncard =
      (G.neighborSet v).ncard + {a | S v a}.ncard := by
  rw [extendGraph_neighborSet_inl, Set.ncard_union_eq Set.disjoint_image_inl_image_inr,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

lemma ncard_neighborSet_extendGraph_inr [Finite V] [Finite W] (a : W) :
    ((extendGraph G H S).neighborSet (.inr a)).ncard =
      {v | S v a}.ncard + (H.neighborSet a).ncard := by
  rw [extendGraph_neighborSet_inr, Set.ncard_union_eq Set.disjoint_image_inl_image_inr,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- The restriction to `G` of a perfect matching of `extendGraph G H S` covers every vertex of `G`
that carries no spoke. -/
lemma mem_restrictSubgraph_extendGraphInl_verts {P : (extendGraph G H S).Subgraph}
    (hP : P.IsPerfectMatching) {v : V} (hv : ∀ a, ¬S v a) :
    v ∈ (restrictSubgraph (extendGraphInl G H S) P).verts := by
  refine mem_restrictSubgraph_verts_of_neighborSet_subset _ hP ?_
  rintro (w | a) h
  · exact ⟨w, rfl⟩
  · exact absurd h (hv a)

lemma extendGraph_reachable_inl {u v : V} (h : G.Reachable u v) :
    (extendGraph G H S).Reachable (.inl u) (.inl v) :=
  h.map (extendGraphInl G H S).toHom

/-- An extension of a connected graph is connected as soon as every new vertex is reachable from
some old vertex. -/
lemma extendGraph_connected (hG : G.Connected)
    (h : ∀ a, ∃ v, (extendGraph G H S).Reachable (.inl v) (.inr a)) :
    (extendGraph G H S).Connected := by
  obtain ⟨v₀⟩ := hG.nonempty
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl v₀, ?_⟩
  rintro (v | a)
  · exact extendGraph_reachable_inl (hG.preconnected _ _)
  · obtain ⟨v, hv⟩ := h a
    exact (extendGraph_reachable_inl (hG.preconnected _ _)).trans hv

/-- Reachability in `G` lifts to the extension with any new edge deleted. -/
lemma extendGraph_reachable_deleteEdges_inl {e : Sym2 (V ⊕ W)}
    (he : ∀ u v, e ≠ s(.inl u, .inl v)) {u v : V} (h : G.Reachable u v) :
    ((extendGraph G H S).deleteEdges {e}).Reachable (.inl u) (.inl v) :=
  h.map ⟨Sum.inl, fun {a b} hab => by simpa [Ne.symm (he a b)] using hab⟩

/-- A non-bridge of `G` is not a bridge of its extension. -/
lemma not_isBridge_extendGraph_inl {u v : V} (h : ¬G.IsBridge s(u, v)) :
    ¬(extendGraph G H S).IsBridge s(.inl u, .inl v) := by
  rw [isBridge_iff, not_not] at h ⊢
  refine h.map ⟨Sum.inl, fun {a b} hab => ?_⟩
  simp only [deleteEdges_adj, Set.mem_singleton_iff] at hab ⊢
  refine ⟨hab.1, fun h' => hab.2 ?_⟩
  simpa using h'

/-- An extension of a bridgeless graph is bridgeless as soon as no new edge is a bridge, i.e. the
endpoints of each new edge stay reachable after deleting it. -/
lemma isBridgeless_extendGraph [DecidableRel G.Adj] [DecidableRel (extendGraph G H S).Adj]
    (hG : IsBridgeless G)
    (hH : ∀ a b, H.Adj a b →
      ((extendGraph G H S).deleteEdges {s(.inr a, .inr b)}).Reachable (.inr a) (.inr b))
    (hS : ∀ v a, S v a →
      ((extendGraph G H S).deleteEdges {s(.inl v, .inr a)}).Reachable (.inl v) (.inr a)) :
    IsBridgeless (extendGraph G H S) := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet] at he
    rcases x with u | a <;> rcases y with v | b
    · exact not_isBridge_extendGraph_inl (hG he)
    · exact isBridge_iff.not_left.mpr (hS u b he)
    · rw [Sym2.eq_swap]
      exact isBridge_iff.not_left.mpr (hS v a he)
    · exact isBridge_iff.not_left.mpr (hH a b he)

end Extend

end ThreeDecomposition

/-!
## The base case `k = 2`

Let `G` be a connected bridgeless `{2,3}`-graph with two terminals `s ≠ t`.  Following Section 3.4
of the paper, we attach the gadget `K₄ - 01` on `Fin 4` by the spokes `s - 0` and `t - 1`.  The
resulting graph `baseCompletion G s t` on `V ⊕ Fin 4` is cubic, connected and bridgeless.  A
perfect matching through an edge of `G` at `s` cannot use the spoke at `s`; the gadget then
forces the spoke at `t` out of the matching as well, so the matching restricts to a perfect
matching of `G`.
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

/-- The gadget of the base case: `K₄` on `Fin 4` minus the edge `0 1`. -/
def baseGadget : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ a.val + b.val ≠ 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel baseGadget.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ a.val + b.val ≠ 1))

/-- `baseGadget` is `K₄` minus the edge `0 1`. -/
lemma baseGadget_eq : baseGadget = ⊤ \ edge 0 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [baseGadget, edge_adj]

/-- Every edge of `baseGadget` lies on a triangle. -/
lemma baseGadget_exists_triangle :
    ∀ a b, baseGadget.Adj a b → ∃ c, baseGadget.Adj a c ∧ baseGadget.Adj c b := by
  decide

/-- The spokes of the base case: `s` is joined to gadget vertex `0` and `t` to gadget vertex `1`. -/
def baseSpoke {V : Type*} (s t v : V) (a : Fin 4) : Prop :=
  v = s ∧ a = 0 ∨ v = t ∧ a = 1

/-- The simple cubic completion of a graph with two terminals `s, t`: the gadget `K₄ - 01` is
attached to `G` by the spokes `s - 0` and `t - 1`. -/
abbrev baseCompletion {V : Type*} (G : SimpleGraph V) (s t : V) : SimpleGraph (V ⊕ Fin 4) :=
  extendGraph G baseGadget (baseSpoke s t)

section BaseCompletion

variable {V : Type*} {G : SimpleGraph V} {s t : V}

/-- `baseCompletion G s t` is cubic when `s, t` are the only terminals of the `{2,3}`-graph `G`. -/
lemma baseCompletion_ncard_neighborSet [Fintype V] [DecidableRel G.Adj] (hG : Is23Graph G)
    (hst : s ≠ t) (hterm : ∀ v, G.degree v = 2 ↔ v = s ∨ v = t) (x : V ⊕ Fin 4) :
    ((baseCompletion G s t).neighborSet x).ncard = 3 := by
  rcases x with v | a
  · rw [ncard_neighborSet_extendGraph_inl, ncard_neighborSet]
    by_cases hs : v = s
    · subst hs
      have h : {a | baseSpoke v t v a} = {0} := by ext a; simp [baseSpoke, hst]
      rw [h, Set.ncard_singleton, (hterm v).2 (Or.inl rfl)]
    by_cases ht : v = t
    · subst ht
      have h : {a | baseSpoke s v v a} = {1} := by ext a; simp [baseSpoke, Ne.symm hst]
      rw [h, Set.ncard_singleton, (hterm v).2 (Or.inr rfl)]
    have h : {a | baseSpoke s t v a} = ∅ := by ext a; simp [baseSpoke, hs, ht]
    have h3 : G.degree v = 3 := (hG v).resolve_left fun h2 => by
      rcases (hterm v).1 h2 with h' | h' <;> contradiction
    rw [h, Set.ncard_empty, h3]
  · rw [ncard_neighborSet_extendGraph_inr, ncard_neighborSet]
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
    · have h : {v | baseSpoke s t v 0} = {s} := by ext v; simp [baseSpoke]
      rw [h, Set.ncard_singleton]
      decide
    · have h : {v | baseSpoke s t v 1} = {t} := by ext v; simp [baseSpoke]
      rw [h, Set.ncard_singleton]
      decide
    · have h : {v | baseSpoke s t v 2} = ∅ := by ext v; simp [baseSpoke]
      rw [h, Set.ncard_empty]
      decide
    · have h : {v | baseSpoke s t v 3} = ∅ := by ext v; simp [baseSpoke]
      rw [h, Set.ncard_empty]
      decide

/-- `baseCompletion G s t` is connected when `G` is. -/
lemma baseCompletion_connected (hG : G.Connected) : (baseCompletion G s t).Connected := by
  refine extendGraph_connected hG fun a => ?_
  have h0 : (baseCompletion G s t).Reachable (.inl s) (.inr 0) :=
    Adj.reachable (by simp [baseSpoke])
  have h1 : (baseCompletion G s t).Reachable (.inl t) (.inr 1) :=
    Adj.reachable (by simp [baseSpoke])
  obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
  · exact ⟨s, h0⟩
  · exact ⟨t, h1⟩
  · exact ⟨s, h0.trans (Adj.reachable (show baseGadget.Adj 0 2 by decide))⟩
  · exact ⟨s, h0.trans (Adj.reachable (show baseGadget.Adj 0 3 by decide))⟩

/-- `baseCompletion G s t` is bridgeless when `G` is connected and bridgeless: gadget edges lie on
triangles, and each spoke lies on a cycle through a `G`-path from `s` to `t`. -/
lemma baseCompletion_isBridgeless [DecidableRel G.Adj]
    [DecidableRel (baseCompletion G s t).Adj] (hconn : G.Connected) (hbr : IsBridgeless G)
    (hst : s ≠ t) : IsBridgeless (baseCompletion G s t) := by
  refine isBridgeless_extendGraph hbr (fun a b hab => ?_) ?_
  · obtain ⟨c, hac, hcb⟩ := baseGadget_exists_triangle a b hab
    exact reachable_deleteEdges_of_adj_of_adj (K := baseCompletion G s t) (z := .inr c) hac hcb
  rintro v a (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · refine (extendGraph_reachable_deleteEdges_inl (by simp) (hconn.preconnected v t)).trans ?_
    refine (Adj.reachable (v := .inr 1) ?_).trans
      ((Adj.reachable (v := .inr 2) ?_).trans (Adj.reachable ?_))
    · simp [baseSpoke, Ne.symm hst]
    · simp only [deleteEdges_adj, extendGraph_adj_inr_inr, Set.mem_singleton_iff]
      exact ⟨by decide, by simp⟩
    · simp only [deleteEdges_adj, extendGraph_adj_inr_inr, Set.mem_singleton_iff]
      exact ⟨by decide, by simp⟩
  · refine (extendGraph_reachable_deleteEdges_inl (by simp) (hconn.preconnected v s)).trans ?_
    refine (Adj.reachable (v := .inr 0) ?_).trans
      ((Adj.reachable (v := .inr 2) ?_).trans (Adj.reachable ?_))
    · simp [baseSpoke, hst]
    · simp only [deleteEdges_adj, extendGraph_adj_inr_inr, Set.mem_singleton_iff]
      exact ⟨by decide, by simp⟩
    · simp only [deleteEdges_adj, extendGraph_adj_inr_inr, Set.mem_singleton_iff]
      exact ⟨by decide, by simp⟩

/-- In a perfect matching of `baseCompletion G s t` that contains an old edge at `s`, the spoke at
`t` is unused. -/
lemma not_adj_inl_inr_one_of_isPerfectMatching {P : (baseCompletion G s t).Subgraph}
    (hP : P.IsPerfectMatching) {x : V} (hsx : P.Adj (.inl s) (.inl x)) :
    ¬P.Adj (.inl t) (.inr 1) := by
  intro h1
  have hM := hP.1
  have key : ∀ a : Fin 4, a ≠ 1 → ∃ b, b ≠ 1 ∧ P.Adj (.inr a) (.inr b) := by
    intro a ha
    obtain ⟨z, hz, -⟩ := Subgraph.isPerfectMatching_iff.mp hP (.inr a)
    rcases z with v | b
    · exfalso
      rcases (P.adj_sub hz : baseSpoke s t v a) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (hM.eq_of_adj_left hz.symm hsx) (by simp)
      · exact ha rfl
    · refine ⟨b, ?_, hz⟩
      rintro rfl
      exact absurd (hM.eq_of_adj_right hz h1) (by simp)
  obtain ⟨b₀, hb₀, h₀⟩ := key 0 (by decide)
  obtain ⟨b₂, hb₂, h₂⟩ := key 2 (by decide)
  obtain ⟨b₃, hb₃, h₃⟩ := key 3 (by decide)
  have e₀ : ∀ b : Fin 4, baseGadget.Adj 0 b → b = 2 ∨ b = 3 := by decide
  have e₂ : ∀ b : Fin 4, b ≠ 1 → baseGadget.Adj 2 b → b = 0 ∨ b = 3 := by decide
  have e₃ : ∀ b : Fin 4, b ≠ 1 → baseGadget.Adj 3 b → b = 0 ∨ b = 2 := by decide
  rcases e₀ b₀ (P.adj_sub h₀) with rfl | rfl <;>
    rcases e₂ b₂ hb₂ (P.adj_sub h₂) with rfl | rfl <;>
    rcases e₃ b₃ hb₃ (P.adj_sub h₃) with rfl | rfl
  · simpa using hM.eq_of_adj_left h₀ h₃.symm
  · simpa using hM.eq_of_adj_left h₂ h₃.symm
  · simpa using hM.eq_of_adj_left h₀ h₃.symm
  · simpa using hM.eq_of_adj_left h₂ h₀.symm
  · simpa using hM.eq_of_adj_left h₀ h₂.symm
  · simpa using hM.eq_of_adj_left h₃ h₀.symm
  · simpa using hM.eq_of_adj_left h₃ h₂.symm
  · simpa using hM.eq_of_adj_left h₃ h₀.symm

end BaseCompletion

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A connected bridgeless `{2,3}`-graph whose terminals are exactly `s ≠ t` has a perfect
matching. -/
theorem exists_isPerfectMatching_of_terminals_eq_pair (hconn : G.Connected)
    (hbr : IsBridgeless G) (hG : Is23Graph G) {s t : V} (hst : s ≠ t)
    (hterm : ∀ v, G.degree v = 2 ↔ v = s ∨ v = t) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨x, hx⟩ := (G.degree_pos_iff_exists_adj s).mp (by rw [(hterm s).2 (Or.inl rfl)]; norm_num)
  obtain ⟨P, hP, hPsx⟩ := exists_perfect_matching_containing_edge (baseCompletion G s t)
    (baseCompletion_connected hconn) (baseCompletion_isBridgeless hconn hbr hst)
    (baseCompletion_ncard_neighborSet hG hst hterm)
    (show (baseCompletion G s t).Adj (.inl s) (.inl x) from hx)
  refine ⟨restrictSubgraph (extendGraphInl G baseGadget (baseSpoke s t)) P,
    isMatching_restrictSubgraph _ hP.1, fun v => ?_⟩
  obtain ⟨z, hz, -⟩ := Subgraph.isPerfectMatching_iff.mp hP (.inl v)
  rcases z with w | a
  · exact ⟨w, hz⟩
  · exfalso
    rcases (P.adj_sub hz : baseSpoke s t v a) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (hP.1.eq_of_adj_left hz hPsx) (by simp)
    · exact not_adj_inl_inr_one_of_isPerfectMatching hP hPsx hz

/-- **Base case `k = 2`.** A connected bridgeless `{2,3}`-graph with exactly two terminals has a
perfect matching. -/
theorem exists_isPerfectMatching_of_ncard_terminals_eq_two (hconn : G.Connected)
    (hbr : IsBridgeless G) (hG : Is23Graph G) (hk : (terminals G).ncard = 2) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨s, t, hst, hS⟩ := Set.ncard_eq_two.mp hk
  exact exists_isPerfectMatching_of_terminals_eq_pair hconn hbr hG hst fun v => by
    simpa using Set.ext_iff.mp hS v

end ThreeDecomposition

/-!
## The comparison matching for `k ≥ 3` terminals (Section 3.3, Lemma 3.5)

Section 3.3 of the paper completes `G` to a bridgeless cubic graph by identifying the `k ≥ 3`
terminals with the leaves of a ternary tree.  Here we use a `k`-cycle on new vertices `Fin k`,
the new vertex `j` being joined to the `j`-th terminal (`ringCompletion`).  Restricting a
perfect matching through a prescribed edge of `G` at a terminal yields a matching `N` of `G`
that exposes only terminals and covers at least one terminal (`exists_comparison_matching`).
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

/-- The cubic completion of a graph whose terminals are enumerated by `f : Fin k → V`: a `k`-cycle
on new vertices `Fin k`, with the new vertex `j` joined to the terminal `f j`. -/
abbrev ringCompletion {V : Type*} (G : SimpleGraph V) {k : ℕ} (f : Fin k → V) :
    SimpleGraph (V ⊕ Fin k) :=
  extendGraph G (cycleGraph k) (fun v j => v = f j)

section RingCompletion

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {f : Fin (n + 3) → V}

/-- `ringCompletion G f` is cubic when `f` enumerates the terminals of the `{2,3}`-graph `G`
without repetition. -/
lemma ringCompletion_ncard_neighborSet [Fintype V] [DecidableRel G.Adj] (hG : Is23Graph G)
    (hf : f.Injective) (hterm : ∀ v, G.degree v = 2 ↔ ∃ j, f j = v) (x : V ⊕ Fin (n + 3)) :
    ((ringCompletion G f).neighborSet x).ncard = 3 := by
  rcases x with v | a
  · rw [ncard_neighborSet_extendGraph_inl, ncard_neighborSet]
    by_cases hv : ∃ j, f j = v
    · obtain ⟨j, rfl⟩ := hv
      have h : {a | f j = f a} = {j} := by ext a; simp [hf.eq_iff, eq_comm]
      rw [h, Set.ncard_singleton, (hterm (f j)).2 ⟨j, rfl⟩]
    · have h : {a | v = f a} = ∅ := Set.eq_empty_of_forall_notMem fun a ha => hv ⟨a, ha.symm⟩
      have h3 : G.degree v = 3 := (hG v).resolve_left fun h2 => hv ((hterm v).1 h2)
      rw [h, Set.ncard_empty, h3]
  · rw [ncard_neighborSet_extendGraph_inr, ncard_neighborSet, cycleGraph_degree_three_le,
      Set.ofPred_eq_eq_singleton, Set.ncard_singleton]

/-- `ringCompletion G f` is connected when `G` is. -/
lemma ringCompletion_connected (hG : G.Connected) : (ringCompletion G f).Connected :=
  extendGraph_connected hG fun a => ⟨f a, Adj.reachable (by simp)⟩

/-- `ringCompletion G f` is bridgeless when `G` is connected and bridgeless: the new edge `a b`
lies on the cycle `a - f a ~ f b - b`, and the spoke at `a` on the cycle
`f a ~ f (a + 1) - (a + 1) - a`, where `~` is a path of `G`. -/
lemma ringCompletion_isBridgeless [DecidableRel G.Adj] [DecidableRel (ringCompletion G f).Adj]
    (hconn : G.Connected) (hbr : IsBridgeless G) : IsBridgeless (ringCompletion G f) := by
  refine isBridgeless_extendGraph hbr (fun a b hab => ?_) ?_
  · refine (Adj.reachable (v := .inl (f a)) (by simp)).trans ?_
    refine (extendGraph_reachable_deleteEdges_inl (by simp)
      (hconn.preconnected (f a) (f b))).trans ?_
    exact Adj.reachable (by simp)
  · rintro v a rfl
    refine (extendGraph_reachable_deleteEdges_inl (by simp)
      (hconn.preconnected (f a) (f (a + 1)))).trans ?_
    refine (Adj.reachable (v := .inr (a + 1)) (by simp)).trans (Adj.reachable ?_)
    simp [cycleGraph_adj']

end RingCompletion

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The comparison matching, for an explicit enumeration `f` of the terminals. -/
theorem exists_comparison_matching_of_enum {n : ℕ} {f : Fin (n + 3) → V} (hconn : G.Connected)
    (hbr : IsBridgeless G) (hG : Is23Graph G) (hf : f.Injective)
    (hterm : ∀ v, G.degree v = 2 ↔ ∃ j, f j = v) :
    ∃ N : G.Subgraph, N.IsMatching ∧ (∀ v, v ∉ N.verts → v ∈ terminals G) ∧
      ∃ s ∈ terminals G, s ∈ N.verts := by
  classical
  obtain ⟨x, hx⟩ :=
    (G.degree_pos_iff_exists_adj (f 0)).mp (by rw [(hterm _).2 ⟨0, rfl⟩]; norm_num)
  obtain ⟨P, hP, hPx⟩ := exists_perfect_matching_containing_edge (ringCompletion G f)
    (ringCompletion_connected hconn) (ringCompletion_isBridgeless hconn hbr)
    (ringCompletion_ncard_neighborSet hG hf hterm)
    (show (ringCompletion G f).Adj (.inl (f 0)) (.inl x) from hx)
  refine ⟨restrictSubgraph (extendGraphInl _ _ _) P, isMatching_restrictSubgraph _ hP.1,
    fun v hv => ?_, f 0, (hterm _).2 ⟨0, rfl⟩, x, hPx⟩
  by_contra hvt
  exact hv (mem_restrictSubgraph_extendGraphInl_verts hP fun a ha =>
    hvt ((hterm v).2 ⟨a, ha.symm⟩))

/-- **Comparison matching (Section 3.3).** A connected bridgeless `{2,3}`-graph with at least three
terminals has a matching `N` such that every vertex exposed by `N` is a terminal and some terminal
is covered by `N`. -/
theorem exists_comparison_matching (hconn : G.Connected) (hbr : IsBridgeless G)
    (hG : Is23Graph G) (hk : 3 ≤ (terminals G).ncard) :
    ∃ N : G.Subgraph, N.IsMatching ∧ (∀ v, v ∉ N.verts → v ∈ terminals G) ∧
      ∃ s ∈ terminals G, s ∈ N.verts := by
  obtain ⟨n, hn⟩ : ∃ n, (terminals G).ncard = n + 3 := ⟨_, (Nat.sub_add_cancel hk).symm⟩
  let e : terminals G ≃ Fin (n + 3) :=
    (Finite.equivFin _).trans (finCongr (by rw [Nat.card_coe_set_eq, hn]))
  refine exists_comparison_matching_of_enum (f := fun j => (e.symm j : V)) hconn hbr hG
    (fun i j hij => e.symm.injective (Subtype.ext hij)) fun v => ⟨fun hv => ?_, ?_⟩
  · exact ⟨e ⟨v, hv⟩, by simp⟩
  · rintro ⟨j, rfl⟩
    exact (e.symm j).2

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/FirstEntry.lean
section

/-!
# Alternating-path exchange (Lemma 3.3)

This module proves Lemma 3.3 of the paper (`first_entry`, `first_entry_reachable`): given
matchings `M, N` of `G`, a component `Q` of `G - M`, and an `M`-exposed, `N`-covered vertex
`x ∉ Q` such that all other `M`-exposed vertices and all `N`-exposed vertices lie in `Q`, there
is a matching `M'` with `|M'| = |M|` such that the component of `G - M'` containing `Q` contains
every vertex exposed by `M'`.

## Exchanging one matching edge

Given a matching `M`, a matching edge `s(y, z)` and a graph edge `s(x, y)` whose
endpoint `x` is exposed by `M`, `replaceEdge M hxy z` replaces `s(y, z)` with `s(x, y)`.
-/

namespace ThreeDecomposition

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Deleting both endpoints of a matching edge from a matching leaves a matching. -/
lemma isMatching_deleteVerts_pair {M : G.Subgraph} (hM : M.IsMatching) {y z : V}
    (hyz : M.Adj y z) : (M.deleteVerts {y, z}).IsMatching := by
  intro v hv
  simp only [Subgraph.deleteVerts_verts, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hv
  obtain ⟨hvM, hvy, hvz⟩ := hv
  obtain ⟨w, hvw, huniq⟩ := hM hvM
  refine ⟨w, ?_, fun w' hw' => huniq w' (Subgraph.deleteVerts_adj.mp hw').2.2.2.2⟩
  have hwy : w ≠ y := by
    rintro rfl
    exact hvz (hM.eq_of_adj_right hvw hyz.symm)
  have hwz : w ≠ z := by
    rintro rfl
    exact hvy (hM.eq_of_adj_right hvw hyz)
  simp [hvM, hvy, hvz, hvw.snd_mem, hwy, hwz, hvw]

/-- Replace the matching edge `s(y, z)` of `M` by the graph edge `s(x, y)`. -/
def replaceEdge (M : G.Subgraph) {x y : V} (hxy : G.Adj x y) (z : V) : G.Subgraph :=
  M.deleteVerts {y, z} ⊔ G.subgraphOfAdj hxy

variable {M : G.Subgraph} {x y z : V} (hxy : G.Adj x y)

lemma replaceEdge_verts :
    (replaceEdge M hxy z).verts = M.verts \ {y, z} ∪ {x, y} := rfl

lemma replaceEdge_adj {u v : V} :
    (replaceEdge M hxy z).Adj u v ↔
      (M.Adj u v ∧ u ≠ y ∧ u ≠ z ∧ v ≠ y ∧ v ≠ z) ∨ s(x, y) = s(u, v) := by
  simp only [replaceEdge, Subgraph.sup_adj, Subgraph.deleteVerts_adj, subgraphOfAdj_adj,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro (⟨-, ⟨hu1, hu2⟩, -, ⟨hv1, hv2⟩, h⟩ | h)
    · exact Or.inl ⟨h, hu1, hu2, hv1, hv2⟩
    · exact Or.inr h
  · rintro (⟨h, hu1, hu2, hv1, hv2⟩ | h)
    · exact Or.inl ⟨h.fst_mem, ⟨hu1, hu2⟩, h.snd_mem, ⟨hv1, hv2⟩, h⟩
    · exact Or.inr h

/-- Replacing a matching edge by an edge to an exposed vertex gives a matching. -/
lemma isMatching_replaceEdge (hM : M.IsMatching) (hyz : M.Adj y z) (hx : x ∉ M.verts) :
    (replaceEdge M hxy z).IsMatching := by
  refine (isMatching_deleteVerts_pair hM hyz).sup (Subgraph.IsMatching.subgraphOfAdj hxy) ?_
  rw [(isMatching_deleteVerts_pair hM hyz).support_eq_verts, support_subgraphOfAdj,
    Set.disjoint_left]
  rintro v ⟨hvM, hvyz⟩ (rfl | rfl)
  · exact hx hvM
  · exact hvyz (Set.mem_insert _ _)

lemma edgeSet_replaceEdge (hM : M.IsMatching) (hyz : M.Adj y z) :
    (replaceEdge M hxy z).edgeSet = insert s(x, y) (M.edgeSet \ {s(y, z)}) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Subgraph.mem_edgeSet, replaceEdge_adj, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨h, hu1, hu2, hv1, hv2⟩ | h)
      · refine Or.inr ⟨h, ?_⟩
        rw [Sym2.eq_iff]
        rintro (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> simp_all
      · exact Or.inl h.symm
    · rintro (h | ⟨h, hne⟩)
      · exact Or.inr h.symm
      · refine Or.inl ⟨h, ?_, ?_, ?_, ?_⟩
        · rintro rfl
          exact hne (by rw [hM.eq_of_adj_left h hyz])
        · rintro rfl
          exact hne (by rw [hM.eq_of_adj_left h hyz.symm, Sym2.eq_swap])
        · rintro rfl
          exact hne (by rw [hM.eq_of_adj_right h hyz.symm, Sym2.eq_swap])
        · rintro rfl
          exact hne (by rw [hM.eq_of_adj_right h hyz])

/-- The exchange preserves the number of matching edges. -/
lemma ncard_edgeSet_replaceEdge [Finite V] (hM : M.IsMatching) (hyz : M.Adj y z)
    (hx : x ∉ M.verts) :
    (replaceEdge M hxy z).edgeSet.ncard = M.edgeSet.ncard := by
  rw [edgeSet_replaceEdge hxy hM hyz, Set.ncard_insert_of_notMem,
    Set.ncard_sdiff_singleton_add_one (Subgraph.mem_edgeSet.mpr hyz)]
  rintro ⟨h, -⟩
  exact hx (Subgraph.mem_edgeSet.mp h).fst_mem

/-- A vertex exposed after the exchange is `z` or was exposed before and differs from `x`. -/
lemma eq_or_notMem_of_notMem_replaceEdge_verts {v : V} (hv : v ∉ (replaceEdge M hxy z).verts) :
    v = z ∨ (v ∉ M.verts ∧ v ≠ x) := by
  simp only [replaceEdge_verts, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or, not_and, not_not] at hv
  obtain ⟨h, hvx, hvy⟩ := hv
  by_cases hvM : v ∈ M.verts
  · exact Or.inl (h hvM hvy)
  · exact Or.inr ⟨hvM, hvx⟩

lemma notMem_replaceEdge_verts (hzx : z ≠ x) (hzy : z ≠ y) :
    z ∉ (replaceEdge M hxy z).verts := by
  simp [replaceEdge_verts, hzx, hzy]

end ThreeDecomposition

/-!
## Transferring reachability under edge modifications outside `Q`
-/

namespace ThreeDecomposition

open SimpleGraph

variable {V : Type*}

/-- Reachability from `q` transfers from `H` to `H'` as soon as every `H`-edge starting
at a vertex reachable from `q` in both graphs is an `H'`-edge. -/
theorem reachable_of_reachable_of_adj {H H' : SimpleGraph V} {q v : V}
    (h : ∀ ⦃u w : V⦄, H.Reachable q u → H'.Reachable q u → H.Adj u w → H'.Adj u w)
    (hv : H.Reachable q v) : H'.Reachable q v := by
  obtain ⟨p⟩ := hv
  suffices ∀ u (p : H.Walk u v), H.Reachable q u → H'.Reachable q u → H'.Reachable q v from
    this q p (Reachable.refl q) (Reachable.refl q)
  clear p
  intro u p
  induction p with
  | nil => exact fun _ hu' => hu'
  | cons hadj _ ih =>
    exact fun hu hu' =>
      ih (hu.trans hadj.reachable) (hu'.trans (h hu hu' hadj).reachable)

variable {G : SimpleGraph V} {A B : Set (Sym2 V)} {q v : V}

/-- Adding edges to the deleted set keeps everything reachable from `q`, provided no
added edge touches a vertex reachable from `q` before the change. -/
theorem reachable_deleteEdges_of_reachable
    (h : ∀ e ∈ B \ A, ∀ u ∈ e, ¬(G.deleteEdges A).Reachable q u)
    (hv : (G.deleteEdges A).Reachable q v) : (G.deleteEdges B).Reachable q v := by
  refine reachable_of_reachable_of_adj (fun u w hu _ huw => ?_) hv
  rw [deleteEdges_adj] at huw ⊢
  refine ⟨huw.1, fun hB => h _ ⟨hB, huw.2⟩ u (Sym2.mem_mk_left u w) hu⟩

/-- Removing edges from the deleted set adds nothing to what is reachable from `q`,
provided no removed edge touches a vertex reachable from `q` before the change. -/
theorem reachable_deleteEdges_of_reachable'
    (h : ∀ e ∈ A \ B, ∀ u ∈ e, ¬(G.deleteEdges A).Reachable q u)
    (hv : (G.deleteEdges B).Reachable q v) : (G.deleteEdges A).Reachable q v := by
  refine reachable_of_reachable_of_adj (fun u w _ hu huw => ?_) hv
  rw [deleteEdges_adj] at huw ⊢
  refine ⟨huw.1, fun hA => h _ ⟨hA, huw.2⟩ u (Sym2.mem_mk_left u w) hu⟩

end ThreeDecomposition

/-!
## Proof of Lemma 3.3 (`first_entry`)

The paper flips the prefix of the alternating path of `M ∆ N` from `x` up to its first
entry into `Q`.  Here the prefix is flipped one edge pair at a time by strong induction on
`|N \ M|`: with `y` the `N`-partner of `x` and `z` the `M`-partner of `y`, replace `s(y, z)` by
`s(x, y)`.
-/

namespace ThreeDecomposition

open SimpleGraph

variable {V : Type*} [Finite V]

/-- Reachability form of the first-entry lemma, with `Q` the component of `q`.  The new
matching keeps everything reachable from `q`. -/
theorem first_entry_reachable (G : SimpleGraph V) [DecidableRel G.Adj]
    (M N : G.Subgraph) (hM : M.IsMatching) (hN : N.IsMatching) (q x : V)
    (hxq : ¬(deletedMatching G M).Reachable q x) (hxM : x ∉ M.verts) (hxN : x ∈ N.verts)
    (hMexp : ∀ v, v ∉ M.verts → v ≠ x → (deletedMatching G M).Reachable q v)
    (hNexp : ∀ v, v ∉ N.verts → (deletedMatching G M).Reachable q v) :
    ∃ M' : G.Subgraph, M'.IsMatching ∧ M'.edgeSet.ncard = M.edgeSet.ncard ∧
      (∀ v, (deletedMatching G M).Reachable q v → (deletedMatching G M').Reachable q v) ∧
      ∀ v, v ∉ M'.verts → (deletedMatching G M').Reachable q v := by
  obtain ⟨n, hn⟩ : ∃ n, (N.edgeSet \ M.edgeSet).ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing M x with
  | _ n ih =>
  obtain ⟨y, hxy, -⟩ := hN hxN
  have hGxy : G.Adj x y := hxy.adj_sub
  have hxyM : s(x, y) ∉ M.edgeSet := fun h => hxM (Subgraph.mem_edgeSet.mp h).fst_mem
  have hres : (deletedMatching G M).Adj x y := deleteEdges_adj.mpr ⟨hGxy, hxyM⟩
  have hyq : ¬(deletedMatching G M).Reachable q y := fun h => hxq (h.trans hres.symm.reachable)
  have hyM : y ∈ M.verts := by
    by_contra h
    exact hyq (hMexp y h hGxy.ne.symm)
  obtain ⟨z, hyz, -⟩ := hM hyM
  have hzx : z ≠ x := fun h => hxM (h ▸ hyz.snd_mem)
  have hzy : z ≠ y := hyz.ne.symm
  set M₁ := replaceEdge M hGxy z
  have hM₁ : M₁.IsMatching := isMatching_replaceEdge hGxy hM hyz hxM
  have hcard : M₁.edgeSet.ncard = M.edgeSet.ncard := ncard_edgeSet_replaceEdge hGxy hM hyz hxM
  have hE : M₁.edgeSet = insert s(x, y) (M.edgeSet \ {s(y, z)}) :=
    edgeSet_replaceEdge hGxy hM hyz
  have hfwd : ∀ v, (deletedMatching G M).Reachable q v → (deletedMatching G M₁).Reachable q v := by
    refine fun v hv => reachable_deleteEdges_of_reachable (fun e he u hu => ?_) hv
    obtain ⟨he₁, he₂⟩ := he
    rw [hE] at he₁
    obtain rfl : e = s(x, y) := by
      rcases he₁ with h | ⟨h, -⟩
      · exact h
      · exact absurd h he₂
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact hxq
    · exact hyq
  have hexp₁ : ∀ v, v ∉ M₁.verts → v ≠ z → (deletedMatching G M₁).Reachable q v := by
    intro v hv hvz
    obtain ⟨hvM, hvx⟩ := (eq_or_notMem_of_notMem_replaceEdge_verts hGxy hv).resolve_left hvz
    exact hfwd _ (hMexp v hvM hvx)
  by_cases hzq : (deletedMatching G M).Reachable q z
  · refine ⟨M₁, hM₁, hcard, hfwd, fun v hv => ?_⟩
    by_cases hvz : v = z
    · exact hvz ▸ hfwd _ hzq
    · exact hexp₁ v hv hvz
  · have hbwd : ∀ v, (deletedMatching G M₁).Reachable q v →
        (deletedMatching G M).Reachable q v := by
      refine fun v hv => reachable_deleteEdges_of_reachable' (fun e he u hu => ?_) hv
      obtain ⟨he₁, he₂⟩ := he
      rw [hE] at he₂
      obtain rfl : e = s(y, z) := by
        by_contra h
        exact he₂ (Set.mem_insert_of_mem _ ⟨he₁, h⟩)
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact hyq
      · exact hzq
    have hzN : z ∈ N.verts := by
      by_contra h
      exact hzq (hNexp z h)
    have hlt : (N.edgeSet \ M₁.edgeSet).ncard < n := by
      rw [← hn]
      refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset fun e he => ?_).mpr
        ⟨s(x, y), ⟨hxy, hxyM⟩, fun h => h.2 (hE ▸ Set.mem_insert _ _)⟩)
      refine ⟨he.1, fun heM => he.2 ?_⟩
      rw [hE]
      refine Set.mem_insert_of_mem _ ⟨heM, ?_⟩
      rintro rfl
      exact hzx (hN.eq_of_adj_left (Subgraph.mem_edgeSet.mp he.1) hxy.symm)
    obtain ⟨M', hM', hcard', hreach, hexp⟩ :=
      ih _ hlt M₁ hM₁ z (fun h => hzq (hbwd _ h))
        (notMem_replaceEdge_verts hGxy hzx hzy) hzN hexp₁ (fun v hv => hfwd _ (hNexp v hv)) rfl
    exact ⟨M', hM', hcard'.trans hcard, fun v hv => hreach v (hfwd v hv), hexp⟩

/-- **Lemma 3.3 (first entry).**  Let `M, N` be matchings of `G` and `Q` a component of
`G - M`.  Suppose `x ∉ Q` is exposed by `M` and covered by `N`, every other `M`-exposed
vertex lies in `Q`, and every `N`-exposed vertex lies in `Q`.  Then there is a matching
`M'` with `|M'| = |M|` such that the component of `G - M'` containing `Q` contains every
vertex exposed by `M'`. -/
theorem first_entry (G : SimpleGraph V) [DecidableRel G.Adj]
    (M N : G.Subgraph) (hM : M.IsMatching) (hN : N.IsMatching)
    (Q : (deletedMatching G M).ConnectedComponent) (x : V)
    (hxQ : x ∉ Q.supp) (hxM : x ∉ M.verts) (hxN : x ∈ N.verts)
    (hMexp : ∀ v, v ∉ M.verts → v ≠ x → v ∈ Q.supp)
    (hNexp : ∀ v, v ∉ N.verts → v ∈ Q.supp) :
    ∃ M' : G.Subgraph, M'.IsMatching ∧ M'.edgeSet.ncard = M.edgeSet.ncard ∧
      ∃ Q' : (deletedMatching G M').ConnectedComponent,
        Q.supp ⊆ Q'.supp ∧ ∀ v, v ∉ M'.verts → v ∈ Q'.supp := by
  induction Q using ConnectedComponent.ind with
  | h q =>
  have mem_iff : ∀ {H : SimpleGraph V} {v : V},
      v ∈ (H.connectedComponentMk q).supp ↔ H.Reachable q v := fun {H v} =>
    (ConnectedComponent.mem_supp_iff _ _).trans (ConnectedComponent.eq.trans reachable_comm)
  obtain ⟨M', hM', hcard, hreach, hexp⟩ :=
    first_entry_reachable G M N hM hN q x (mt mem_iff.mpr hxQ) hxM hxN
      (fun v hv hvx => mem_iff.mp (hMexp v hv hvx)) (fun v hv => mem_iff.mp (hNexp v hv))
  exact ⟨M', hM', hcard, (deletedMatching G M').connectedComponentMk q,
    fun v hv => mem_iff.mpr (hreach v (mem_iff.mp hv)), fun v hv => mem_iff.mpr (hexp v hv)⟩

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/Interfaces.lean
section

/-!
# Interfaces between workstreams

Intermediate results that one part of the development proves and another part uses.  They
are stated as propositions so that the consumer can be written before the producer is
finished; the final theorems instantiate them with proofs.
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

/-- Theorem 2.2 (Borse–Waphare).  Let `G` be a connected simple graph and `Q` a connected
subgraph.  If `G` has a cycle edge-disjoint from `Q` and every vertex outside `Q` has degree
at least three, then `G` has a cycle `C` edge-disjoint from `Q` such that `G - E(C)` is
connected. -/
def ProtectedCycleTheorem : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : G.Subgraph),
    G.Connected → Q.Connected →
    (∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ ∀ e ∈ p.edges, e ∉ Q.edgeSet) →
    (∀ x, x ∉ Q.verts → 3 ≤ G.degree x) →
    ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ (∀ e ∈ p.edges, e ∉ Q.edgeSet) ∧
      (G.deleteEdges {e | e ∈ p.edges}).Connected

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/MatchingComplement/Counting.lean
section

/-!
# Degree and exposure counting in matching complements

This module establishes the residual-degree formulas at covered and exposed vertices, the
global degree-defect identity `∑ (d(v) - 2) = 2ρ - 2`, and equation (3.1) of the paper
(`n - 2q = k - 2` exposed vertices for a matching of size `q = ρ(G)`).

## Local residual degrees
-/

namespace ThreeDecomposition

open SimpleGraph

variable {V : Type*} [Fintype V]

lemma neighborFinset_deletedMatching_eq_erase [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    [∀ v, Fintype ((deletedMatching G M).neighborSet v)]
    (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) :
    ∃ w : V, M.Adj v w ∧
      (deletedMatching G M).neighborFinset v = (G.neighborFinset v).erase w := by
  classical
  obtain ⟨w, hw, huniq⟩ := hM hv
  refine ⟨w, hw, ?_⟩
  ext u
  rw [SimpleGraph.mem_neighborFinset]
  change (G.deleteEdges M.edgeSet).Adj v u ↔
    u ∈ (G.neighborFinset v).erase w
  rw [Finset.mem_erase]
  rw [SimpleGraph.mem_neighborFinset]
  rw [SimpleGraph.deleteEdges_adj]
  constructor
  · rintro ⟨hGu, hnot⟩
    refine ⟨?_, hGu⟩
    intro huw
    apply hnot
    exact SimpleGraph.Subgraph.mem_edgeSet.mpr (by simpa [huw] using hw)
  · rintro ⟨huw, hGu⟩
    refine ⟨hGu, ?_⟩
    intro hMvu
    have hMu : M.Adj v u := SimpleGraph.Subgraph.mem_edgeSet.mp hMvu
    exact huw (huniq u hMu)

lemma deletedMatching_degree_eq_sub_one_of_mem
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    [∀ v, Fintype ((deletedMatching G M).neighborSet v)]
    (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) :
    (deletedMatching G M).degree v = G.degree v - 1 := by
  classical
  obtain ⟨w, hw, hEq⟩ := neighborFinset_deletedMatching_eq_erase G M hM hv
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree G v, hEq,
    Finset.card_erase_of_mem]
  simpa using hw.adj_sub

lemma deletedMatching_degree_eq_of_not_mem
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    [∀ v, Fintype ((deletedMatching G M).neighborSet v)]
    {v : V} (hv : v ∉ M.verts) :
    (deletedMatching G M).degree v = G.degree v := by
  have hno : ∀ u : V, ¬ M.Adj v u := by
    intro u huv
    exact hv (M.edge_vert huv)
  have hEq : (deletedMatching G M).neighborFinset v = G.neighborFinset v := by
    ext u
    rw [SimpleGraph.mem_neighborFinset]
    change (G.deleteEdges M.edgeSet).Adj v u ↔ u ∈ G.neighborFinset v
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
    constructor
    · exact fun h => h.1
    · intro hGu
      refine ⟨hGu, ?_⟩
      intro hMvu
      exact hno u (SimpleGraph.Subgraph.mem_edgeSet.mp hMvu)
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree G v, hEq]

lemma deletedMatching_degree_eq_one_of_terminal_mem
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    [∀ v, Fintype ((deletedMatching G M).neighborSet v)]
    (hM : M.IsMatching) {v : V}
    (hv : v ∈ terminals G) (hvM : v ∈ M.verts) :
    (deletedMatching G M).degree v = 1 := by
  have hdeg : G.degree v = 2 := hv
  rw [deletedMatching_degree_eq_sub_one_of_mem G M hM hvM, hdeg]

lemma deletedMatching_degree_eq_two_of_cubic_mem
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    [∀ v, Fintype ((deletedMatching G M).neighborSet v)]
    (hM : M.IsMatching) {v : V}
    (hv : v ∈ cubicVertices G) (hvM : v ∈ M.verts) :
    (deletedMatching G M).degree v = 2 := by
  have hdeg : G.degree v = 3 := hv
  rw [deletedMatching_degree_eq_sub_one_of_mem G M hM hvM, hdeg]

lemma deletedMatching_degree_eq_two_of_terminal_not_mem
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    [∀ v, Fintype ((deletedMatching G M).neighborSet v)]
    {v : V} (hv : v ∈ terminals G) (hvM : v ∉ M.verts) :
    (deletedMatching G M).degree v = 2 := by
  have hdeg : G.degree v = 2 := hv
  rw [deletedMatching_degree_eq_of_not_mem G M hvM, hdeg]

lemma deletedMatching_degree_eq_three_of_cubic_not_mem
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    [∀ v, Fintype ((deletedMatching G M).neighborSet v)]
    {v : V} (hv : v ∈ cubicVertices G) (hvM : v ∉ M.verts) :
    (deletedMatching G M).degree v = 3 := by
  have hdeg : G.degree v = 3 := hv
  rw [deletedMatching_degree_eq_of_not_mem G M hvM, hdeg]

/- The four local cases in the component-identity proof can be compressed into
one integer-valued defect formula.  The first indicator records a terminal,
and the second records an exposed vertex (a vertex outside the matching
support). -/
lemma deletedMatching_degree_sub_two_eq_terminal_exposure
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    [∀ v, Fintype ((deletedMatching G M).neighborSet v)]
    [DecidablePred (fun v : V => v ∈ M.verts)]
    (hM : M.IsMatching) (h23 : Is23Graph G) {v : V} :
    ((deletedMatching G M).degree v : ℤ) - 2 =
      (if v ∈ terminals G then (-1 : ℤ) else 0) +
        (if v ∉ M.verts then (1 : ℤ) else 0) := by
  classical
  by_cases hvT : v ∈ terminals G
  · by_cases hvM : v ∈ M.verts
    · have hdeg := deletedMatching_degree_eq_one_of_terminal_mem G M hM hvT hvM
      simp [hvT, hvM, hdeg]
    · have hdeg := deletedMatching_degree_eq_two_of_terminal_not_mem G M hvT hvM
      simp [hvT, hvM, hdeg]
  · have hv3 : v ∈ cubicVertices G := by
      have hcases := h23 v
      rcases hcases with h2 | h3
      · exact False.elim (hvT h2)
      · exact h3
    by_cases hvM : v ∈ M.verts
    · have hdeg := deletedMatching_degree_eq_two_of_cubic_mem G M hM hv3 hvM
      simp [hvT, hvM, hdeg]
    · have hdeg := deletedMatching_degree_eq_three_of_cubic_not_mem G M hv3 hvM
      simp [hvT, hvM, hdeg]


end ThreeDecomposition

/-!
## Degree-defect sum
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

variable {V : Type u} [Fintype V]

/--
The degree defect (the sum of `2 - degree`) is twice the Euler defect
`|V| - |E|`.  This is a direct integer-valued reformulation of Mathlib's
`SimpleGraph.sum_degrees_eq_twice_card_edges`; no second proof of the
handshaking lemma is introduced here.
-/
lemma degree_defect_sum (H : SimpleGraph V) [DecidableRel H.Adj] :
    (∑ v : V, ((2 : ℤ) - (H.degree v : ℤ))) =
      2 * (Fintype.card V : ℤ) - 2 * (H.edgeFinset.card : ℤ) := by
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.cast_sum]
  rw [H.sum_degrees_eq_twice_card_edges]
  norm_num
  ring

lemma degree_defect_eq_cyclomatic_sub_two (H : SimpleGraph V) [DecidableRel H.Adj] :
    (∑ v : V, ((H.degree v : ℤ) - 2)) =
      2 * cyclomaticNumber H - 2 := by
  have hcast : (∑ v : V, (H.degree v : ℤ)) =
      2 * (H.edgeFinset.card : ℤ) := by
    rw [← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges]
    norm_num
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hcast]
  unfold cyclomaticNumber
  ring

lemma component_identity_terminal_consequence
    {k z rho : ℤ}
    (hz : z ≤ k - 2) (hrho : 0 ≤ rho)
    (hident : z - k = 2 * rho - 2) :
    z = k - 2 ∧ rho = 0 := by
  omega

lemma component_identity_terminal_free_consequence
    {z rho : ℤ} (hz : z = 0)
    (hident : z = 2 * rho - 2) :
    rho = 1 := by
  omega

end ThreeDecomposition

/-!
## Cardinality of a matching and its exposed vertices (equation (3.1))

A matching covers twice as many vertices as it has edges (`ncard_verts_eq_two_mul_ncard_edgeSet`).
For a matching of size `cyclomaticNumber G` in a `{2,3}`-graph, this gives equation (3.1) of the
paper: `k - 2` vertices are exposed (`ncard_compl_verts_eq_ncard_terminals_sub_two`).
-/

namespace ThreeDecomposition

open SimpleGraph

section Generic

variable {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}

/-- A matching on a finite vertex type covers exactly twice as many vertices as it has
edges. -/
theorem ncard_verts_eq_two_mul_ncard_edgeSet [Finite V] (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have hedge : M.edgeSet.ncard = M.coe.edgeFinset.card := by
    rw [← M.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hedge, ← M.coe.sum_degrees_eq_twice_card_edges]
  calc M.verts.ncard = ∑ _v : M.verts, 1 := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        exact Set.ncard_eq_toFinset_card' _ |>.trans (Set.toFinset_card _)
    _ = _ := Finset.sum_congr rfl fun v _ => by
        rw [Subgraph.coe_degree]
        convert ((Subgraph.isMatching_iff_forall_degree.mp hM) v v.2).symm

/-- Exposed vertices and covered vertices of a matching partition the vertex type. -/
theorem ncard_compl_verts_add_two_mul_ncard_edgeSet [Finite V] (hM : M.IsMatching) :
    M.vertsᶜ.ncard + 2 * M.edgeSet.ncard = Nat.card V := by
  rw [← ncard_verts_eq_two_mul_ncard_edgeSet hM, add_comm, Set.ncard_add_ncard_compl]

/-- A perfect matching on a finite vertex type has exactly half as many edges as there are
vertices. -/
theorem two_mul_ncard_edgeSet_of_isPerfectMatching [Finite V] (hM : M.IsPerfectMatching) :
    2 * M.edgeSet.ncard = Nat.card V := by
  rw [← ncard_verts_eq_two_mul_ncard_edgeSet hM.1, hM.2.verts_eq_univ, Set.ncard_univ]

end Generic

variable {V : Type*} [Fintype V]

/-- Equation (3.1): a matching of the target size in a `{2,3}`-graph with `k` terminals
exposes exactly `k - 2` vertices. -/
theorem ncard_compl_verts_eq_ncard_terminals_sub_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (h23 : Is23Graph G) {M : G.Subgraph} (hM : M.IsMatching)
    (hsize : (M.edgeSet.ncard : ℤ) = cyclomaticNumber G) :
    (M.vertsᶜ.ncard : ℤ) = (terminals G).ncard - 2 := by
  classical
  have hcount := ncard_compl_verts_add_two_mul_ncard_edgeSet hM
  have htarget := twice_targetMatchingSize G h23
  rw [Nat.card_eq_fintype_card] at hcount
  rw [Set.ncard_eq_toFinset_card' (terminals G), terminals_eq_terminalFinset]
  unfold targetMatchingSize at htarget
  omega

/-- A perfect matching of a `{2,3}`-graph with exactly two terminals has the target size. -/
theorem ncard_edgeSet_eq_cyclomaticNumber_of_isPerfectMatching (G : SimpleGraph V)
    [DecidableRel G.Adj] (h23 : Is23Graph G) (hk : (terminals G).ncard = 2) {M : G.Subgraph}
    (hM : M.IsPerfectMatching) :
    (M.edgeSet.ncard : ℤ) = cyclomaticNumber G := by
  classical
  have hcount := two_mul_ncard_edgeSet_of_isPerfectMatching hM
  have htarget := twice_targetMatchingSize G h23
  rw [Nat.card_eq_fintype_card] at hcount
  rw [Set.ncard_eq_toFinset_card', terminals_eq_terminalFinset] at hk
  unfold targetMatchingSize at htarget
  omega

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/MatchingComplement/Components.lean
section

/-!
# Residual components and the component identity (Lemma 3.1)

This module wraps Mathlib's connected components for a matching complement `H - M`, defines the
component-local terminal count `t(L)` and exposure count `z(L)`, and proves Lemma 3.1 of the
paper (`component_identity`): `z(L) - t(L) = 2ρ(L) - 2`.

## Connected-component wrappers
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

variable {V : Type u}

/- `SimpleGraph.degree` is defined through a `neighborFinset`, so its
   elaborated term carries the chosen `Fintype` instance as a parameter.
   The finset itself is extensionally determined by adjacency; this helper
   lets later component sums move between such instances without introducing
   a spurious type mismatch. -/
lemma degree_independent_fintype
    (H : SimpleGraph V) (v : V)
    (f₁ f₂ : Fintype (H.neighborSet v)) :
    @SimpleGraph.degree V H v f₁ = @SimpleGraph.degree V H v f₂ := by
  have hfin : @SimpleGraph.neighborFinset V H v f₁ =
      @SimpleGraph.neighborFinset V H v f₂ := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset]
  unfold SimpleGraph.degree
  rw [hfin]

/-- The graph carried by a connected component, using Mathlib's induced graph. -/
abbrev componentGraph (H : SimpleGraph V) (c : H.ConnectedComponent) : SimpleGraph c :=
  c.toSimpleGraph

lemma componentGraph_connected (H : SimpleGraph V) (c : H.ConnectedComponent) :
    (componentGraph H c).Connected := by
  exact c.connected_toSimpleGraph

lemma componentGraph_tree_of_acyclic (H : SimpleGraph V) (c : H.ConnectedComponent)
    (hacyc : H.IsAcyclic) :
    (componentGraph H c).IsTree := by
  exact hacyc.isTree_connectedComponent c

lemma componentGraph_cycles_spanningCoe (H : SimpleGraph V) (c : H.ConnectedComponent)
    (hcycles : H.IsCycles) :
    (componentGraph H c).spanningCoe.IsCycles := by
  exact hcycles.toSimpleGraph c

lemma isCycles_of_degree_eq_two (H : SimpleGraph V)
    [∀ v, Fintype (H.neighborSet v)]
    (hdeg : ∀ v : V, H.degree v = 2) :
    H.IsCycles := by
  intro v hv
  rw [← Set.fintypeCard_eq_ncard, H.card_neighborSet_eq_degree]
  exact hdeg v

lemma component_spanningCoe_degree_eq (H : SimpleGraph V)
    (c : H.ConnectedComponent)
    [∀ v, Fintype ((componentGraph H c).spanningCoe.neighborSet v)]
    [∀ v, Fintype (H.neighborSet v)]
    {v : V} (hv : v ∈ c.supp) :
    (componentGraph H c).spanningCoe.degree v = H.degree v := by
  classical
  have hneighbor :
      (componentGraph H c).spanningCoe.neighborFinset v = H.neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset,
      ConnectedComponent.adj_spanningCoe_toSimpleGraph]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨hv, h⟩
  rw [← (componentGraph H c).spanningCoe.card_neighborFinset_eq_degree,
    ← H.card_neighborFinset_eq_degree, hneighbor]

lemma component_spanningCoe_isCycles_of_degree_eq_two
    (H : SimpleGraph V)
    (c : H.ConnectedComponent)
    [∀ v, Fintype (H.neighborSet v)]
    (hdeg : ∀ v : V, H.degree v = 2) :
    (componentGraph H c).spanningCoe.IsCycles := by
  intro v hv
  obtain ⟨w, hw⟩ := hv
  have hw' : (componentGraph H c).spanningCoe.Adj v w := by
    rw [SimpleGraph.mem_neighborSet] at hw
    exact hw
  have hv' : v ∈ c.supp := by
    rw [ConnectedComponent.adj_spanningCoe_toSimpleGraph] at hw'
    exact hw'.1
  have hneighbor :
      (componentGraph H c).spanningCoe.neighborSet v = H.neighborSet v := by
    ext u
    simp only [SimpleGraph.mem_neighborSet,
      ConnectedComponent.adj_spanningCoe_toSimpleGraph]
    exact and_iff_right hv'
  rw [hneighbor, ← Set.fintypeCard_eq_ncard, H.card_neighborSet_eq_degree, hdeg v]

end ThreeDecomposition

/-!
## Component-local counts `t(L)` and `z(L)`
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

variable {V : Type u}

section Counts

variable [Fintype V]

/-! ## Local degree classification -/

lemma residual_degree_eq_one_iff_terminal_covered
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    [∀ v, Fintype ((deletedMatching G M).neighborSet v)]
    (hM : M.IsMatching) (h23 : Is23Graph G) {v : V} :
    (deletedMatching G M).degree v = 1 ↔
      v ∈ terminals G ∧ v ∈ M.verts := by
  constructor
  · intro hdeg
    rcases h23 v with hterm | hcubic
    · have hcov : v ∈ M.verts := by
        by_contra hnot
        have hsame := deletedMatching_degree_eq_of_not_mem G M hnot
        rw [hsame, hterm] at hdeg
        omega
      exact ⟨hterm, hcov⟩
    · have hcov : v ∈ M.verts := by
        by_contra hnot
        have hsame := deletedMatching_degree_eq_of_not_mem G M hnot
        rw [hsame, hcubic] at hdeg
        omega
      have htwo := deletedMatching_degree_eq_two_of_cubic_mem G M hM hcubic hcov
      omega
  · rintro ⟨hterm, hcov⟩
    exact deletedMatching_degree_eq_one_of_terminal_mem G M hM hterm hcov

lemma residual_degree_eq_three_iff_cubic_uncovered
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    [∀ v, Fintype ((deletedMatching G M).neighborSet v)]
    (hM : M.IsMatching) (h23 : Is23Graph G) {v : V} :
    (deletedMatching G M).degree v = 3 ↔
      v ∈ cubicVertices G ∧ v ∉ M.verts := by
  constructor
  · intro hdeg
    rcases h23 v with hterm | hcubic
    · have hcov : v ∈ M.verts := by
        by_contra hnot
        have hsame := deletedMatching_degree_eq_of_not_mem G M hnot
        rw [hsame, hterm] at hdeg
        omega
      have hone := deletedMatching_degree_eq_one_of_terminal_mem G M hM hterm hcov
      omega
    · have huncovered : v ∉ M.verts := by
        intro hcov
        have htwo := deletedMatching_degree_eq_two_of_cubic_mem G M hM hcubic hcov
        omega
      exact ⟨hcubic, huncovered⟩
  · rintro ⟨hcubic, huncovered⟩
    exact deletedMatching_degree_eq_three_of_cubic_not_mem G M hcubic huncovered

lemma residual_degree_eq_two_iff_terminal_uncovered_or_cubic_covered
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    [∀ v, Fintype ((deletedMatching G M).neighborSet v)]
    (hM : M.IsMatching) (h23 : Is23Graph G) {v : V} :
    (deletedMatching G M).degree v = 2 ↔
      (v ∈ terminals G ∧ v ∉ M.verts) ∨
      (v ∈ cubicVertices G ∧ v ∈ M.verts) := by
  constructor
  · intro hdeg
    rcases h23 v with hterm | hcubic
    · by_cases hcov : v ∈ M.verts
      · have hone := deletedMatching_degree_eq_one_of_terminal_mem G M hM hterm hcov
        omega
      · exact Or.inl ⟨hterm, hcov⟩
    · by_cases hcov : v ∈ M.verts
      · exact Or.inr ⟨hcubic, hcov⟩
      · have hthree := deletedMatching_degree_eq_three_of_cubic_not_mem G M hcubic hcov
        omega
  · rintro (⟨hterm, huncovered⟩ | ⟨hcubic, hcov⟩)
    · exact deletedMatching_degree_eq_two_of_terminal_not_mem G M hterm huncovered
    · exact deletedMatching_degree_eq_two_of_cubic_mem G M hM hcubic hcov

/-! ## Component-local forms of the classification -/

lemma component_residual_degree_eq_one_iff_terminal_covered
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (c : (deletedMatching G M).ConnectedComponent)
    [∀ v, Fintype ((componentGraph (deletedMatching G M) c).spanningCoe.neighborSet v)]
    (hM : M.IsMatching) (h23 : Is23Graph G) {v : V}
    (hv : v ∈ c.supp) :
    (componentGraph (deletedMatching G M) c).spanningCoe.degree v = 1 ↔
      v ∈ terminals G ∧ v ∈ M.verts := by
  classical
  rw [component_spanningCoe_degree_eq (deletedMatching G M) c hv]
  exact residual_degree_eq_one_iff_terminal_covered G M hM h23

lemma component_residual_degree_eq_two_iff_terminal_uncovered_or_cubic_covered
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (c : (deletedMatching G M).ConnectedComponent)
    [∀ v, Fintype ((componentGraph (deletedMatching G M) c).spanningCoe.neighborSet v)]
    (hM : M.IsMatching) (h23 : Is23Graph G) {v : V}
    (hv : v ∈ c.supp) :
    (componentGraph (deletedMatching G M) c).spanningCoe.degree v = 2 ↔
      (v ∈ terminals G ∧ v ∉ M.verts) ∨
      (v ∈ cubicVertices G ∧ v ∈ M.verts) := by
  classical
  rw [component_spanningCoe_degree_eq (deletedMatching G M) c hv]
  exact residual_degree_eq_two_iff_terminal_uncovered_or_cubic_covered G M hM h23

lemma component_residual_degree_eq_three_iff_cubic_uncovered
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (c : (deletedMatching G M).ConnectedComponent)
    [∀ v, Fintype ((componentGraph (deletedMatching G M) c).spanningCoe.neighborSet v)]
    (hM : M.IsMatching) (h23 : Is23Graph G) {v : V}
    (hv : v ∈ c.supp) :
    (componentGraph (deletedMatching G M) c).spanningCoe.degree v = 3 ↔
      v ∈ cubicVertices G ∧ v ∉ M.verts := by
  classical
  rw [component_spanningCoe_degree_eq (deletedMatching G M) c hv]
  exact residual_degree_eq_three_iff_cubic_uncovered G M hM h23

lemma component_degree_sub_two_eq_terminal_exposure
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (c : (deletedMatching G M).ConnectedComponent)
    [∀ v, Fintype ((componentGraph (deletedMatching G M) c).spanningCoe.neighborSet v)]
    [DecidablePred (fun v : V => v ∈ M.verts)]
    (hM : M.IsMatching) (h23 : Is23Graph G) {v : V}
    (hv : v ∈ c.supp) :
    ((componentGraph (deletedMatching G M) c).spanningCoe.degree v : ℤ) - 2 =
      (if v ∈ terminals G then (-1 : ℤ) else 0) +
        (if v ∉ M.verts then (1 : ℤ) else 0) := by
  classical
  rw [component_spanningCoe_degree_eq (deletedMatching G M) c hv]
  exact deletedMatching_degree_sub_two_eq_terminal_exposure G M hM h23

/-! ## Component-local defect counting -/

/-- Number of terminals represented in a residual component. -/
def componentTerminalCount
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (c : (deletedMatching G M).ConnectedComponent) [Fintype c] : ℤ :=
  ∑ v : c, if (v : V) ∈ terminals G then (1 : ℤ) else 0

/-- Number of exposed (matching-uncovered) vertices represented in a residual
component. -/
def componentExposureCount
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (c : (deletedMatching G M).ConnectedComponent) [Fintype c]
    [DecidablePred (fun v : V => v ∈ M.verts)] : ℤ :=
  ∑ v : c, if (v : V) ∉ M.verts then (1 : ℤ) else 0

omit [Fintype V] in
lemma componentGraph_degree_eq_ambient_degree
    (H : SimpleGraph V)
    (c : H.ConnectedComponent) {v : V} (hv : v ∈ c.supp)
    [Fintype ((componentGraph H c).neighborSet ⟨v, hv⟩)]
    [Fintype (H.neighborSet v)] :
    (componentGraph H c).degree ⟨v, hv⟩ = H.degree v := by
  let e : ((componentGraph H c).neighborSet ⟨v, hv⟩) ≃ H.neighborSet v :=
    { toFun := fun w =>
        ⟨(w : V), by
          exact (ConnectedComponent.toSimpleGraph_adj c hv w.1.property).mp w.2⟩
      invFun := fun w =>
        ⟨⟨(w : V), c.mem_supp_of_adj_mem_supp hv w.2⟩, by
          exact (ConnectedComponent.toSimpleGraph_adj c hv _).mpr w.2⟩
      left_inv := by intro w; rfl
      right_inv := by intro w; rfl }
  rw [← (componentGraph H c).card_neighborSet_eq_degree,
    ← H.card_neighborSet_eq_degree]
  exact Fintype.card_congr e

lemma component_defect_sum_eq_exposure_sub_terminal_of_degree_bridge
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (c : (deletedMatching G M).ConnectedComponent)
    [Fintype c]
    [∀ v, Fintype ((componentGraph (deletedMatching G M) c).neighborSet v)]
    [∀ v, Fintype ((componentGraph (deletedMatching G M) c).spanningCoe.neighborSet v)]
    [DecidablePred (fun v : V => v ∈ M.verts)]
    (hM : M.IsMatching) (h23 : Is23Graph G)
    (hbridge : ∀ v : c,
      (componentGraph (deletedMatching G M) c).degree v =
        (componentGraph (deletedMatching G M) c).spanningCoe.degree (v : V)) :
    (∑ v : c, (((componentGraph (deletedMatching G M) c).degree v : ℤ) - 2)) =
      componentExposureCount G M c - componentTerminalCount G M c := by
  classical
  unfold componentExposureCount componentTerminalCount
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have hlocal := component_degree_sub_two_eq_terminal_exposure G M c hM h23 v.property
  rw [hbridge v]
  by_cases ht : (v : V) ∈ terminals G <;>
    by_cases hm : (v : V) ∈ M.verts <;>
      simp [ht, hm] at hlocal ⊢ <;> omega

lemma component_exposure_sub_terminal_eq_cyclomatic_sub_two_of_component_identity
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (c : (deletedMatching G M).ConnectedComponent)
    [Fintype c]
    [∀ v, Fintype ((componentGraph (deletedMatching G M) c).neighborSet v)]
    [∀ v, Fintype ((componentGraph (deletedMatching G M) c).spanningCoe.neighborSet v)]
    [DecidableRel (componentGraph (deletedMatching G M) c).Adj]
    [DecidablePred (fun v : V => v ∈ M.verts)]
    (hM : M.IsMatching) (h23 : Is23Graph G)
    (hbridge : ∀ v : c,
      (componentGraph (deletedMatching G M) c).degree v =
        (componentGraph (deletedMatching G M) c).spanningCoe.degree (v : V))
    (hidentity :
      (∑ v : c, (((componentGraph (deletedMatching G M) c).degree v : ℤ) - 2)) =
        2 * cyclomaticNumber (componentGraph (deletedMatching G M) c) - 2) :
    componentExposureCount G M c - componentTerminalCount G M c =
      2 * cyclomaticNumber (componentGraph (deletedMatching G M) c) - 2 := by
  classical
  rw [← component_defect_sum_eq_exposure_sub_terminal_of_degree_bridge
    G M c hM h23 hbridge]
  exact hidentity

end Counts

/-! ## Explicit tree/cycle component data -/

/-- A residual component is the tree part of a terminal decomposition. -/
def IsResidualTreeComponent (H : SimpleGraph V)
    (c : H.ConnectedComponent) : Prop :=
  (componentGraph H c).IsTree

/-- A residual component is a genuine cycle component.  The nonempty-neighbor
condition rules out the isolated-vertex case allowed by `IsCycles`. -/
def IsResidualCycleComponent (H : SimpleGraph V)
    (c : H.ConnectedComponent) : Prop :=
  (componentGraph H c).IsCycles ∧
    ∀ v : c, ((componentGraph H c).neighborSet v).Nonempty

/-- Component form of “one terminal tree and terminal-free cycles”.  This is
an intermediate criterion: the existence of the matching is supplied later. -/
def IsResidualTerminalTreeCycles (H : SimpleGraph V) (S : Set V) : Prop :=
  ∃ c₀ : H.ConnectedComponent,
    S ⊆ c₀.supp ∧
      IsResidualTreeComponent H c₀ ∧
      ∀ c : H.ConnectedComponent, c ≠ c₀ →
        IsResidualCycleComponent H c ∧ Disjoint S c.supp

lemma IsResidualTreeComponent.isAcyclic
    (H : SimpleGraph V) (c : H.ConnectedComponent)
    (h : IsResidualTreeComponent H c) :
    (componentGraph H c).IsAcyclic := by
  exact SimpleGraph.IsTree.isAcyclic h

lemma IsResidualTreeComponent.connected
    (H : SimpleGraph V) (c : H.ConnectedComponent)
    (h : IsResidualTreeComponent H c) :
    (componentGraph H c).Connected := by
  exact SimpleGraph.IsTree.connected h

lemma IsResidualCycleComponent.isCycles
    (H : SimpleGraph V) (c : H.ConnectedComponent)
    (h : IsResidualCycleComponent H c) :
    (componentGraph H c).IsCycles := by
  exact h.1

lemma IsResidualCycleComponent.neighborSet_nonempty
    (H : SimpleGraph V) (c : H.ConnectedComponent)
    (h : IsResidualCycleComponent H c) (v : c) :
    ((componentGraph H c).neighborSet v).Nonempty := by
  exact h.2 v

lemma IsResidualCycleComponent.neighborSet_ncard_eq_two
    (H : SimpleGraph V) (c : H.ConnectedComponent)
    (h : IsResidualCycleComponent H c) (v : c) :
    ((componentGraph H c).neighborSet v).ncard = 2 := by
  exact h.1 (h.2 v)

lemma IsResidualTerminalTreeCycles.terminals_in_tree
    (H : SimpleGraph V) (S : Set V)
    (h : IsResidualTerminalTreeCycles H S) :
    ∃ c₀ : H.ConnectedComponent,
      S ⊆ c₀.supp ∧ IsResidualTreeComponent H c₀ := by
  rcases h with ⟨c₀, hS, htree, _⟩
  exact ⟨c₀, hS, htree⟩

lemma IsResidualTerminalTreeCycles.other_components_are_cycles
    (H : SimpleGraph V) (S : Set V)
    (h : IsResidualTerminalTreeCycles H S) :
    ∃ c₀ : H.ConnectedComponent,
      S ⊆ c₀.supp ∧ IsResidualTreeComponent H c₀ ∧
        ∀ c : H.ConnectedComponent, c ≠ c₀ →
          IsResidualCycleComponent H c ∧ Disjoint S c.supp := by
  exact h

end ThreeDecomposition

/-!
## Component identity (Lemma 3.1)

For every component `L` of `H - M`, `z(L) - t(L) = 2 ρ(L) - 2`.
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

variable {V : Type u}

lemma component_identity [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (c : (deletedMatching G M).ConnectedComponent)
    [Fintype c]
    [DecidableRel (componentGraph (deletedMatching G M) c).Adj]
    [DecidablePred (fun v : V => v ∈ M.verts)]
    (hM : M.IsMatching) (h23 : Is23Graph G) :
    componentExposureCount G M c - componentTerminalCount G M c =
      2 * cyclomaticNumber (componentGraph (deletedMatching G M) c) - 2 := by
  classical
  have hbridge : ∀ v : c,
      (componentGraph (deletedMatching G M) c).degree v =
        (componentGraph (deletedMatching G M) c).spanningCoe.degree (v : V) := by
    intro v
    calc
      (componentGraph (deletedMatching G M) c).degree v =
          (deletedMatching G M).degree (v : V) :=
        componentGraph_degree_eq_ambient_degree (deletedMatching G M) c v.property
      _ = (componentGraph (deletedMatching G M) c).spanningCoe.degree (v : V) := by
        symm
        exact component_spanningCoe_degree_eq (deletedMatching G M) c v.property
  have hsum := component_defect_sum_eq_exposure_sub_terminal_of_degree_bridge
    G M c hM h23 hbridge
  have hgeneric := degree_defect_eq_cyclomatic_sub_two
    (componentGraph (deletedMatching G M) c)
  exact hsum.symm.trans hgeneric

lemma connected_isTree_of_cyclomatic_zero [Fintype V]
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (hconn : K.Connected) (hcycl : cyclomaticNumber K = 0) :
    K.IsTree := by
  apply (SimpleGraph.isTree_iff_connected_and_card).2
  refine ⟨hconn, ?_⟩
  have hcard : K.edgeFinset.card + 1 = Fintype.card V := by
    unfold cyclomaticNumber at hcycl
    omega
  rw [Nat.card_eq_fintype_card (α := K.edgeSet), ← K.edgeFinset_card,
    Nat.card_eq_fintype_card (α := V)]
  exact hcard

lemma component_isResidualTree_of_cyclomatic_zero
    (H : SimpleGraph V)
    (c : H.ConnectedComponent)
    [Fintype c]
    [DecidableRel (componentGraph H c).Adj]
    (hcycl : cyclomaticNumber (componentGraph H c) = 0) :
    IsResidualTreeComponent H c := by
  exact connected_isTree_of_cyclomatic_zero (componentGraph H c)
    (componentGraph_connected H c) hcycl

lemma component_isResidualCycle_of_degree_two
    (H : SimpleGraph V)
    (c : H.ConnectedComponent)
    [Fintype c]
    [DecidableRel (componentGraph H c).Adj]
    (hdeg : ∀ v : c, (componentGraph H c).degree v = 2) :
    IsResidualCycleComponent H c := by
  classical
  refine ⟨isCycles_of_degree_eq_two (componentGraph H c) hdeg, ?_⟩
  intro v
  have hcard : ((componentGraph H c).neighborSet v).ncard = 2 := by
    rw [← Set.fintypeCard_eq_ncard, (componentGraph H c).card_neighborSet_eq_degree]
    exact hdeg v
  exact Set.nonempty_of_ncard_ne_zero (by omega)

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/MatchingComplement/TerminalCriterion.lean
section

/-!
# The terminal criterion (Lemma 3.2)

This module proves Lemma 3.2 of the paper (`terminalSelectionStatement_iff_exists_component`),
its reachability form (`terminalSelectionStatement_of_reachable`), and its two parity
consequences (`terminalSelectionStatement_of_isPerfectMatching` for `k = 2` and
`terminalSelectionStatement_of_all_but_one_terminal` for the inductive step `k ≥ 3`).

## Assembly of the residual component decomposition
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

variable {V : Type u} [Fintype V]

lemma terminal_statement_of_component_decomposition
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (S : Set V)
    (hM : M.IsMatching)
    (c₀ : (deletedMatching G M).ConnectedComponent)
    (hS : S ⊆ c₀.supp)
    (hTree : IsResidualTreeComponent (deletedMatching G M) c₀)
    (hCycles : ∀ c : (deletedMatching G M).ConnectedComponent, c ≠ c₀ →
      IsResidualCycleComponent (deletedMatching G M) c)
    (hsize : (M.edgeSet.ncard : ℤ) = cyclomaticNumber G) :
    TerminalSelectionStatement G S := by
  classical
  let H : SimpleGraph V := deletedMatching G M
  have houtside : ∀ v : V, v ∉ c₀.supp → H.degree v = 2 := by
    intro v hvout
    let c : H.ConnectedComponent := H.connectedComponentMk v
    have hvmem : v ∈ c.supp := by
      simp [c]
    have hcne : c ≠ c₀ := by
      intro heq
      apply hvout
      apply (c₀.mem_supp_iff v).2
      simpa [c] using heq
    have hcyc : IsResidualCycleComponent H c := by
      exact hCycles c hcne
    have hvne : ((componentGraph H c).neighborSet ⟨v, hvmem⟩).Nonempty :=
      hcyc.neighborSet_nonempty H c ⟨v, hvmem⟩
    have hcard : ((componentGraph H c).neighborSet ⟨v, hvmem⟩).ncard = 2 :=
      hcyc.isCycles H c hvne
    have hcard' : Fintype.card ((componentGraph H c).neighborSet ⟨v, hvmem⟩) = 2 := by
      exact (Set.fintypeCard_eq_ncard _).trans hcard
    have hdegc : (componentGraph H c).degree ⟨v, hvmem⟩ = 2 := by
      calc
        (componentGraph H c).degree ⟨v, hvmem⟩ =
            Fintype.card ((componentGraph H c).neighborSet ⟨v, hvmem⟩) :=
          ((componentGraph H c).card_neighborSet_eq_degree ⟨v, hvmem⟩).symm
        _ = 2 := hcard'
    calc
      H.degree v = (componentGraph H c).degree ⟨v, hvmem⟩ := by
        symm
        exact componentGraph_degree_eq_ambient_degree H c hvmem
      _ = 2 := hdegc
  refine ⟨M, hM, hsize, ?_⟩
  refine ⟨hM, c₀.supp, componentGraph H c₀, ?_, hS, ?_⟩
  · change (componentGraph H c₀).IsTree
    exact hTree
  · refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      exact (ConnectedComponent.adj_spanningCoe_toSimpleGraph c₀).mp huv |>.2
    · intro v
      cases v with
      | mk val hval =>
        exact (componentGraph_degree_eq_ambient_degree H c₀ hval).symm
    · intro v hv
      exact houtside v hv

end ThreeDecomposition

/-!
## Count-zero criteria for residual components
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

variable {V : Type u}

lemma componentExposureCount_eq_zero_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (c : (deletedMatching G M).ConnectedComponent)
    [Fintype c] [DecidablePred (fun v : V => v ∈ M.verts)] :
    componentExposureCount G M c = 0 ↔
      ∀ v : c, (v : V) ∈ M.verts := by
  classical
  constructor
  · intro h v
    by_contra hv
    have hnon : ∀ w : c, w ∈ Finset.univ →
        0 ≤ (if (w : V) ∉ M.verts then (1 : ℤ) else 0) := by
      intro w _
      split <;> norm_num
    have hle := Finset.single_le_sum hnon (Finset.mem_univ v)
    have hle' : (if (v : V) ∉ M.verts then (1 : ℤ) else 0) ≤
        componentExposureCount G M c := by
      simpa [componentExposureCount] using hle
    rw [h] at hle'
    simp [hv] at hle'
  · intro hall
    unfold componentExposureCount
    apply (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) ?_).2
    · intro v hv
      by_cases hnot : (v : V) ∉ M.verts
      · exact (hnot (hall v)).elim
      · simp [hnot]
    · intro v hv
      have hnot : ¬((v : V) ∉ M.verts) := fun h => h (hall v)
      simp [hnot]

variable [Fintype V]

lemma componentTerminalCount_eq_zero_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (c : (deletedMatching G M).ConnectedComponent)
    [Fintype c] :
    componentTerminalCount G M c = 0 ↔
      ∀ v : c, (v : V) ∉ terminals G := by
  classical
  constructor
  · intro h v
    by_contra hv
    have hnon : ∀ w : c, w ∈ Finset.univ →
        0 ≤ (if (w : V) ∈ terminals G then (1 : ℤ) else 0) := by
      intro w _
      split <;> norm_num
    have hle := Finset.single_le_sum hnon (Finset.mem_univ v)
    have hle' : (if (v : V) ∈ terminals G then (1 : ℤ) else 0) ≤
        componentTerminalCount G M c := by
      simpa [componentTerminalCount] using hle
    rw [h] at hle'
    simp [hv] at hle'
  · intro hall
    unfold componentTerminalCount
    apply (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) ?_).2
    · intro v hv
      by_cases hterm : (v : V) ∈ terminals G
      · exact ((hall v) hterm).elim
      · simp [hterm]
    · intro v hv
      have hterm : ¬((v : V) ∈ terminals G) := hall v
      simp [hterm]

lemma component_degree_eq_two_of_no_exposure_no_terminal
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (c : (deletedMatching G M).ConnectedComponent)
    [Fintype c]
    [∀ v, Fintype ((componentGraph (deletedMatching G M) c).neighborSet v)]
    [DecidablePred (fun v : V => v ∈ M.verts)]
    (hM : M.IsMatching) (h23 : Is23Graph G)
    (hexp : componentExposureCount G M c = 0)
    (hterm : componentTerminalCount G M c = 0) :
    ∀ v : c, (componentGraph (deletedMatching G M) c).degree v = 2 := by
  classical
  have hcovered : ∀ v : c, (v : V) ∈ M.verts :=
    (componentExposureCount_eq_zero_iff G M c).mp hexp
  have hnoterm : ∀ v : c, (v : V) ∉ terminals G :=
    (componentTerminalCount_eq_zero_iff G M c).mp hterm
  intro v
  have hdef := component_degree_sub_two_eq_terminal_exposure
    G M c hM h23 v.property
  have hsp := component_spanningCoe_degree_eq
    (deletedMatching G M) c v.property
  rw [hsp] at hdef
  have hamb : (deletedMatching G M).degree (v : V) = 2 := by
    simp [hcovered v, hnoterm v] at hdef
    omega
  calc
    (componentGraph (deletedMatching G M) c).degree v =
        (deletedMatching G M).degree (v : V) := by
      exact componentGraph_degree_eq_ambient_degree
        (deletedMatching G M) c v.property
    _ = 2 := hamb

lemma component_isResidualCycle_of_no_exposure_no_terminal
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (c : (deletedMatching G M).ConnectedComponent)
    [Fintype c]
    [DecidablePred (fun v : V => v ∈ M.verts)]
    (hM : M.IsMatching) (h23 : Is23Graph G)
    (hexp : componentExposureCount G M c = 0)
    (hterm : componentTerminalCount G M c = 0) :
    IsResidualCycleComponent (deletedMatching G M) c := by
  classical
  apply component_isResidualCycle_of_degree_two
  exact component_degree_eq_two_of_no_exposure_no_terminal
    G M c hM h23 hexp hterm

lemma terminal_statement_of_counted_components
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    (S : Set V)
    (c₀ : (deletedMatching G M).ConnectedComponent)
    [Fintype c₀]
    [DecidablePred (fun v : V => v ∈ M.verts)]
    (hM : M.IsMatching) (h23 : Is23Graph G)
    (hS : S ⊆ c₀.supp)
    (hmain : componentExposureCount G M c₀ - componentTerminalCount G M c₀ = -2)
    (hother : ∀ (c : (deletedMatching G M).ConnectedComponent), c ≠ c₀ →
      ∀ [Fintype c],
        componentExposureCount G M c = 0 ∧ componentTerminalCount G M c = 0)
    (hsize : (M.edgeSet.ncard : ℤ) = cyclomaticNumber G) :
    TerminalSelectionStatement G S := by
  classical
  have hidentity := component_identity G M c₀ hM h23
  have hcycl : cyclomaticNumber (componentGraph (deletedMatching G M) c₀) = 0 := by
    omega
  have htree : IsResidualTreeComponent (deletedMatching G M) c₀ :=
    component_isResidualTree_of_cyclomatic_zero
      (deletedMatching G M) c₀ hcycl
  have hcycles : ∀ c : (deletedMatching G M).ConnectedComponent, c ≠ c₀ →
      IsResidualCycleComponent (deletedMatching G M) c := by
    intro c hc
    let : Fintype c := Fintype.ofFinite c
    exact component_isResidualCycle_of_no_exposure_no_terminal
      G M c hM h23 (hother c hc).1 (hother c hc).2
  exact terminal_statement_of_component_decomposition
    G M S hM c₀ hS htree hcycles hsize

end ThreeDecomposition

/-!
## Equivalence and parity consequences (Lemma 3.2)

Let `M` be a matching of size `cyclomaticNumber G` in a `{2,3}`-graph `G`.  If one component of
`G - M` contains every terminal, then that component is a tree containing every exposed vertex
and all other components are terminal-free cycles (`terminal_criterion`).  Conversely, a
terminal tree-and-cycles decomposition determines its tree as a connected component of
`G - M` containing every exposed vertex
(`exists_residual_tree_component_of_isTerminalTreeCycles_terminals`).
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

section Generic

variable {V : Type u}

/-- A connected finite graph has nonnegative cyclomatic number. -/
theorem cyclomaticNumber_nonneg_of_connected {W : Type*} [Fintype W] (K : SimpleGraph W)
    [DecidableRel K.Adj] (hK : K.Connected) : 0 ≤ cyclomaticNumber K := by
  have h := hK.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h
  unfold cyclomaticNumber
  omega

lemma sum_ite_eq_ncard_supp_inter {H : SimpleGraph V} (c : H.ConnectedComponent) [Fintype c]
    (p : V → Prop) [DecidablePred p] :
    (∑ v : c, if p v then (1 : ℤ) else 0) = ((c.supp ∩ {v | p v}).ncard : ℤ) := by
  classical
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Nat.card_coe_set_eq]
  exact_mod_cast Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ c) p)

lemma isResidualTreeComponent_of_induce_eq {H : SimpleGraph V} {c : H.ConnectedComponent}
    {U : Set V} {T : SimpleGraph U} (hT : T.IsTree) (hind : H.induce U = T)
    (hU : U = c.supp) : IsResidualTreeComponent H c := by
  subst hU hind
  exact hT

lemma isResidualCycleComponent_of_ncard_neighborSet_eq_two [Finite V]
    (H : SimpleGraph V) (c : H.ConnectedComponent)
    (h : ∀ v ∈ c.supp, (H.neighborSet v).ncard = 2) :
    IsResidualCycleComponent H c := by
  classical
  have := Fintype.ofFinite V
  apply component_isResidualCycle_of_degree_two
  rintro ⟨v, hv⟩
  rw [componentGraph_degree_eq_ambient_degree H c hv, ← ncard_neighborSet]
  exact h v hv

/-- A tree `T` on a vertex set `U` that lies inside `H` and realizes the full `H`-degree of
each of its vertices is a connected component of `H`. -/
theorem exists_connectedComponent_of_isTree [Finite V] {H : SimpleGraph V} {U : Set V}
    {T : SimpleGraph U} (hT : T.IsTree) (hle : T.spanningCoe ≤ H)
    (hdeg : ∀ v : U, (H.neighborSet v).ncard = (T.neighborSet v).ncard) :
    ∃ c : H.ConnectedComponent, c.supp = U ∧ IsResidualTreeComponent H c := by
  have hnbr : ∀ v : U, T.spanningCoe.neighborSet v = H.neighborSet v := by
    intro v
    have hsub : T.spanningCoe.neighborSet v ⊆ H.neighborSet v := fun w hw => hle hw
    have hcard : (T.spanningCoe.neighborSet v).ncard = (T.neighborSet v).ncard := by
      rw [show (v : V) = Function.Embedding.subtype _ v from rfl, neighborSet_map,
        Set.ncard_image_of_injective _ (Function.Embedding.subtype _).injective]
    exact Set.eq_of_subset_of_ncard_le hsub (by rw [hdeg v, hcard])
  have hadj : ∀ (v : U) (w : V), H.Adj v w ↔ T.spanningCoe.Adj v w := fun v w => by
    rw [← mem_neighborSet, ← mem_neighborSet, hnbr]
  have hclosed : ∀ v w : V, v ∈ U → H.Adj v w → w ∈ U := by
    intro v w hv hvw
    obtain ⟨a, b, -, -, rfl⟩ := (map_adj _ _ _ _).mp ((hadj ⟨v, hv⟩ w).mp hvw)
    exact b.2
  have hind : H.induce U = T := by
    calc H.induce U = T.spanningCoe.induce U := by
          ext x y
          exact hadj x y
      _ = T := induce_spanningCoe
  obtain ⟨u₀⟩ := hT.connected.nonempty
  have hU : U = (H.connectedComponentMk (u₀ : V)).supp := by
    ext v
    constructor
    · intro hv
      have hr : T.Reachable u₀ ⟨v, hv⟩ := hT.connected.preconnected _ _
      exact (ConnectedComponent.sound
        ((hr.map (Embedding.spanningCoe T).toHom).mono hle)).symm
    · intro hv
      have hr : H.Reachable u₀ v := ConnectedComponent.exact hv.symm
      clear hv
      rw [reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => exact u₀.2
      | tail _ hbc ih => exact hclosed _ _ ih hbc
  exact ⟨_, hU.symm, isResidualTreeComponent_of_induce_eq hT hind hU⟩

end Generic

variable {V : Type u} [Fintype V]

/-! ## Component counts as cardinalities -/

lemma componentTerminalCount_eq_ncard (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : G.Subgraph) (c : (deletedMatching G M).ConnectedComponent) [Fintype c] :
    componentTerminalCount G M c = ((c.supp ∩ terminals G).ncard : ℤ) :=
  sum_ite_eq_ncard_supp_inter c (· ∈ terminals G)

omit [Fintype V] in
lemma componentExposureCount_eq_ncard (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : G.Subgraph) (c : (deletedMatching G M).ConnectedComponent) [Fintype c]
    [DecidablePred (· ∈ M.verts)] :
    componentExposureCount G M c = ((c.supp ∩ M.vertsᶜ).ncard : ℤ) :=
  sum_ite_eq_ncard_supp_inter c (· ∉ M.verts)

/-- Lemma 3.1 in cardinality form: every residual component `c` has a nonnegative integer `ρ`
(its cyclomatic number) with `z(c) - t(c) = 2ρ - 2`, and `c` is a tree when `ρ = 0`. -/
theorem exists_component_identity (G : SimpleGraph V) [DecidableRel G.Adj] (h23 : Is23Graph G)
    {M : G.Subgraph} (hM : M.IsMatching) (c : (deletedMatching G M).ConnectedComponent) :
    ∃ ρ : ℤ, 0 ≤ ρ ∧
      ((c.supp ∩ M.vertsᶜ).ncard : ℤ) - (c.supp ∩ terminals G).ncard = 2 * ρ - 2 ∧
      (ρ = 0 → IsResidualTreeComponent (deletedMatching G M) c) := by
  classical
  refine ⟨cyclomaticNumber (componentGraph (deletedMatching G M) c),
    cyclomaticNumber_nonneg_of_connected _ (componentGraph_connected _ c), ?_,
    component_isResidualTree_of_cyclomatic_zero _ c⟩
  rw [← componentExposureCount_eq_ncard, ← componentTerminalCount_eq_ncard]
  exact component_identity G M c hM h23

/-- `t(c) ≤ z(c) + 2` for every residual component. -/
theorem ncard_supp_inter_terminals_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (h23 : Is23Graph G) {M : G.Subgraph} (hM : M.IsMatching)
    (c : (deletedMatching G M).ConnectedComponent) :
    (c.supp ∩ terminals G).ncard ≤ (c.supp ∩ M.vertsᶜ).ncard + 2 := by
  obtain ⟨ρ, hρ, hid, -⟩ := exists_component_identity G h23 hM c
  omega

/-- `z(c) + t(c)` is even for every residual component. -/
theorem even_ncard_supp_inter_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (h23 : Is23Graph G) {M : G.Subgraph} (hM : M.IsMatching)
    (c : (deletedMatching G M).ConnectedComponent) :
    Even ((c.supp ∩ M.vertsᶜ).ncard + (c.supp ∩ terminals G).ncard) := by
  obtain ⟨ρ, -, hid, -⟩ := exists_component_identity G h23 hM c
  rw [← Int.even_coe_nat]
  exact ⟨ρ - 1 + (c.supp ∩ terminals G).ncard, by push_cast; omega⟩

/-- A residual component with `t(c) = z(c) + 2` is a tree. -/
theorem isResidualTreeComponent_of_ncard_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (h23 : Is23Graph G) {M : G.Subgraph} (hM : M.IsMatching)
    (c : (deletedMatching G M).ConnectedComponent)
    (h : (c.supp ∩ terminals G).ncard = (c.supp ∩ M.vertsᶜ).ncard + 2) :
    IsResidualTreeComponent (deletedMatching G M) c := by
  obtain ⟨ρ, -, hid, htree⟩ := exists_component_identity G h23 hM c
  exact htree (by omega)

/-- A residual component without exposed vertices and without terminals is a cycle. -/
theorem isResidualCycleComponent_of_subset_verts (G : SimpleGraph V) [DecidableRel G.Adj]
    (h23 : Is23Graph G) {M : G.Subgraph} (hM : M.IsMatching)
    (c : (deletedMatching G M).ConnectedComponent) (hcov : c.supp ⊆ M.verts)
    (hterm : Disjoint c.supp (terminals G)) :
    IsResidualCycleComponent (deletedMatching G M) c := by
  classical
  apply component_isResidualCycle_of_no_exposure_no_terminal G M c hM h23
  · rw [componentExposureCount_eq_ncard, ← Set.sdiff_eq, Set.sdiff_eq_empty.mpr hcov,
      Set.ncard_empty, Nat.cast_zero]
  · rw [componentTerminalCount_eq_ncard, Set.disjoint_iff_inter_eq_empty.mp hterm,
      Set.ncard_empty, Nat.cast_zero]

/-! ## Lemma 3.2 -/

/-- Lemma 3.2, (i) ⇒ (ii) with the “moreover” clause, componentwise: if a matching of target
size leaves all terminals in one residual component `c₀`, then `c₀` is a tree containing every
exposed vertex and every other residual component is a terminal-free cycle. -/
theorem terminal_criterion_components (G : SimpleGraph V) [DecidableRel G.Adj]
    (h23 : Is23Graph G) {M : G.Subgraph} (hM : M.IsMatching)
    (hsize : (M.edgeSet.ncard : ℤ) = cyclomaticNumber G)
    (c₀ : (deletedMatching G M).ConnectedComponent) (hS : terminals G ⊆ c₀.supp) :
    (∀ v, v ∉ M.verts → v ∈ c₀.supp) ∧
      IsResidualTreeComponent (deletedMatching G M) c₀ ∧
      ∀ c, c ≠ c₀ →
        IsResidualCycleComponent (deletedMatching G M) c ∧ Disjoint (terminals G) c.supp := by
  have hexp := ncard_compl_verts_eq_ncard_terminals_sub_two G h23 hM hsize
  have ht : c₀.supp ∩ terminals G = terminals G := Set.inter_eq_right.mpr hS
  have hz : (c₀.supp ∩ M.vertsᶜ).ncard ≤ M.vertsᶜ.ncard :=
    Set.ncard_le_ncard Set.inter_subset_right
  have hle := ncard_supp_inter_terminals_le G h23 hM c₀
  rw [ht] at hle
  have hzeq : c₀.supp ∩ M.vertsᶜ = M.vertsᶜ :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by omega)
  have hcov : M.vertsᶜ ⊆ c₀.supp := Set.inter_eq_right.mp hzeq
  refine ⟨fun v hv => hcov hv,
    isResidualTreeComponent_of_ncard_eq G h23 hM c₀ (by rw [ht, hzeq]; omega), fun c hc => ?_⟩
  have hdisj : Disjoint c.supp c₀.supp := Set.disjoint_left.mpr fun v hv hv₀ =>
    hc (ConnectedComponent.eq_of_common_vertex hv hv₀)
  refine ⟨isResidualCycleComponent_of_subset_verts G h23 hM c ?_ (hdisj.mono_right hS),
    (hdisj.mono_right hS).symm⟩
  intro v hv
  by_contra hvM
  exact Set.disjoint_left.mp hdisj hv (hcov hvM)

/-- Lemma 3.2, (i) ⇒ (ii): a matching of target size whose residual graph has one component
`c₀` containing all terminals solves the terminal selection problem, and `c₀` contains every
exposed vertex. -/
theorem terminal_criterion (G : SimpleGraph V) [DecidableRel G.Adj]
    (h23 : Is23Graph G) {M : G.Subgraph} (hM : M.IsMatching)
    (hsize : (M.edgeSet.ncard : ℤ) = cyclomaticNumber G)
    (c₀ : (deletedMatching G M).ConnectedComponent) (hS : terminals G ⊆ c₀.supp) :
    TerminalSelectionStatement G (terminals G) ∧ ∀ v, v ∉ M.verts → v ∈ c₀.supp := by
  classical
  obtain ⟨hexp, htree, hcyc⟩ := terminal_criterion_components G h23 hM hsize c₀ hS
  exact ⟨terminal_statement_of_component_decomposition G M _ hM c₀ hS htree
    (fun c hc => (hcyc c hc).1) hsize, hexp⟩

/-! ## Extracting the tree component -/

/-- The tree of a terminal tree-and-cycles decomposition is a connected component of the
residual graph; every residual vertex outside it has degree two, and every other residual
component is a cycle. -/
theorem exists_residual_tree_component_of_isTerminalTreeCycles (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Set V} {M : G.Subgraph} (h : IsTerminalTreeCycles G S M) :
    ∃ c₀ : (deletedMatching G M).ConnectedComponent, S ⊆ c₀.supp ∧
      (∀ v, v ∉ c₀.supp → ((deletedMatching G M).neighborSet v).ncard = 2) ∧
      IsResidualTreeComponent (deletedMatching G M) c₀ ∧
      ∀ c, c ≠ c₀ → IsResidualCycleComponent (deletedMatching G M) c := by
  classical
  obtain ⟨-, U, T, hT, hSU, hle, hdegU, hdegOut⟩ := h
  simp only [← ncard_neighborSet] at hdegU hdegOut
  obtain ⟨c₀, hc₀, htree⟩ := exists_connectedComponent_of_isTree hT hle hdegU
  subst hc₀
  exact ⟨c₀, hSU, hdegOut, htree, fun c hc =>
    isResidualCycleComponent_of_ncard_neighborSet_eq_two _ c fun v hv =>
      hdegOut v fun hv₀ => hc (ConnectedComponent.eq_of_common_vertex hv hv₀)⟩

theorem IsTerminalTreeCycles.isResidualTerminalTreeCycles {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} {M : G.Subgraph} (h : IsTerminalTreeCycles G S M) :
    IsResidualTerminalTreeCycles (deletedMatching G M) S := by
  obtain ⟨c₀, hS, -, htree, hcyc⟩ := exists_residual_tree_component_of_isTerminalTreeCycles G h
  exact ⟨c₀, hS, htree, fun c hc => ⟨hcyc c hc, Set.disjoint_left.mpr fun v hv hvc =>
    hc (ConnectedComponent.eq_of_common_vertex hvc (hS hv))⟩⟩

/-- For the terminal set itself, the tree component also contains every exposed vertex:
outside the tree every residual degree is two, so an exposed vertex there would be a
terminal. -/
theorem exists_residual_tree_component_of_isTerminalTreeCycles_terminals (G : SimpleGraph V)
    [DecidableRel G.Adj] {M : G.Subgraph} (h : IsTerminalTreeCycles G (terminals G) M) :
    ∃ c₀ : (deletedMatching G M).ConnectedComponent, terminals G ⊆ c₀.supp ∧
      (∀ v, v ∉ M.verts → v ∈ c₀.supp) ∧
      IsResidualTreeComponent (deletedMatching G M) c₀ ∧
      ∀ c, c ≠ c₀ → IsResidualCycleComponent (deletedMatching G M) c := by
  classical
  obtain ⟨c₀, hS, hout, htree, hcyc⟩ := exists_residual_tree_component_of_isTerminalTreeCycles G h
  refine ⟨c₀, hS, fun v hv => ?_, htree, hcyc⟩
  by_contra hv₀
  have h2 := hout v hv₀
  rw [ncard_neighborSet, deletedMatching_degree_eq_of_not_mem G M hv] at h2
  exact hv₀ (hS h2)

/-- A solution of the terminal selection problem, presented through residual components. -/
theorem TerminalSelectionStatement.exists_residual_tree_component {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : TerminalSelectionStatement G (terminals G)) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (M.edgeSet.ncard : ℤ) = cyclomaticNumber G ∧
      ∃ c₀ : (deletedMatching G M).ConnectedComponent, terminals G ⊆ c₀.supp ∧
        (∀ v, v ∉ M.verts → v ∈ c₀.supp) ∧
        IsResidualTreeComponent (deletedMatching G M) c₀ ∧
        ∀ c, c ≠ c₀ → IsResidualCycleComponent (deletedMatching G M) c := by
  obtain ⟨M, hM, hsize, h⟩ := h
  exact ⟨M, hM, hsize, exists_residual_tree_component_of_isTerminalTreeCycles_terminals G h⟩

/-- Lemma 3.2 as an equivalence: the terminal selection problem is solved exactly when some
matching of target size leaves all terminals in one residual component. -/
theorem terminalSelectionStatement_iff_exists_component (G : SimpleGraph V) [DecidableRel G.Adj]
    (h23 : Is23Graph G) :
    TerminalSelectionStatement G (terminals G) ↔
      ∃ M : G.Subgraph, M.IsMatching ∧ (M.edgeSet.ncard : ℤ) = cyclomaticNumber G ∧
        ∃ c₀ : (deletedMatching G M).ConnectedComponent, terminals G ⊆ c₀.supp := by
  constructor
  · intro h
    obtain ⟨M, hM, hsize, c₀, hS, -⟩ := h.exists_residual_tree_component
    exact ⟨M, hM, hsize, c₀, hS⟩
  · rintro ⟨M, hM, hsize, c₀, hS⟩
    exact (terminal_criterion G h23 hM hsize c₀ hS).1

/-! ## Parity consequences -/

/-- The case `k = 2`: a perfect matching of a `{2,3}`-graph with two terminals solves the
terminal selection problem.  Here `z = 0` in every component, so the component of a terminal
has `t ≤ 2` and `t` even, hence contains both terminals. -/
theorem terminalSelectionStatement_of_isPerfectMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    (h23 : Is23Graph G) (hk : (terminals G).ncard = 2) {M : G.Subgraph}
    (hM : M.IsPerfectMatching) :
    TerminalSelectionStatement G (terminals G) := by
  obtain ⟨s, t, -, hst⟩ := Set.ncard_eq_two.mp hk
  let c := (deletedMatching G M).connectedComponentMk s
  have hz : c.supp ∩ M.vertsᶜ = ∅ := by simp [hM.2.verts_eq_univ]
  have hle := ncard_supp_inter_terminals_le G h23 hM.1 c
  have hev := even_ncard_supp_inter_add G h23 hM.1 c
  rw [hz, Set.ncard_empty] at hle hev
  rw [zero_add, Nat.even_iff] at hev
  have hpos : 0 < (c.supp ∩ terminals G).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr
      ⟨s, ConnectedComponent.connectedComponentMk_mem, by rw [hst]; simp⟩
  have heq : c.supp ∩ terminals G = terminals G :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by omega)
  exact (terminal_criterion G h23 hM.1
    (ncard_edgeSet_eq_cyclomaticNumber_of_isPerfectMatching G h23 hk hM) c
    (Set.inter_eq_right.mp heq)).1

/-- The closing parity argument: under a matching of target size, a residual component that
contains every exposed vertex and every terminal other than `s` contains all terminals, since
`z(c) = k - 2`, `t(c) ∈ {k - 1, k}` and `z(c) + t(c)` is even. -/
theorem terminals_subset_of_all_but_one_terminal (G : SimpleGraph V) [DecidableRel G.Adj]
    (h23 : Is23Graph G) {M : G.Subgraph} (hM : M.IsMatching)
    (hsize : (M.edgeSet.ncard : ℤ) = cyclomaticNumber G)
    (c : (deletedMatching G M).ConnectedComponent) (s : V)
    (hexp : ∀ v, v ∉ M.verts → v ∈ c.supp)
    (hterm : ∀ v ∈ terminals G, v ≠ s → v ∈ c.supp) :
    terminals G ⊆ c.supp := by
  have hk := ncard_compl_verts_eq_ncard_terminals_sub_two G h23 hM hsize
  have hz : c.supp ∩ M.vertsᶜ = M.vertsᶜ := Set.inter_eq_right.mpr hexp
  have hev := even_ncard_supp_inter_add G h23 hM c
  rw [hz, Nat.even_iff] at hev
  have h1 : (terminals G \ {s}).ncard ≤ (c.supp ∩ terminals G).ncard :=
    Set.ncard_le_ncard fun v hv => ⟨hterm v hv.1 hv.2, hv.1⟩
  have h2 := Set.ncard_le_ncard_sdiff_add_ncard (terminals G) {s}
  rw [Set.ncard_singleton] at h2
  have heq : c.supp ∩ terminals G = terminals G :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by omega)
  exact Set.inter_eq_right.mp heq

/-- The closing parity lemma of the induction: a residual component containing every exposed
vertex and every terminal except possibly `s` yields a solution. -/
theorem terminalSelectionStatement_of_all_but_one_terminal (G : SimpleGraph V)
    [DecidableRel G.Adj] (h23 : Is23Graph G) {M : G.Subgraph} (hM : M.IsMatching)
    (hsize : (M.edgeSet.ncard : ℤ) = cyclomaticNumber G)
    (c : (deletedMatching G M).ConnectedComponent) (s : V)
    (hexp : ∀ v, v ∉ M.verts → v ∈ c.supp)
    (hterm : ∀ v ∈ terminals G, v ≠ s → v ∈ c.supp) :
    TerminalSelectionStatement G (terminals G) :=
  (terminal_criterion G h23 hM hsize c
    (terminals_subset_of_all_but_one_terminal G h23 hM hsize c s hexp hterm)).1

end ThreeDecomposition

/-!
## Reachability form of Lemma 3.2

The lifting and restoration steps transport residual reachability rather than components, so
both directions of Lemma 3.2 are restated here with all terminals reachable from one vertex.
-/

namespace ThreeDecomposition

open SimpleGraph

lemma mem_supp_mk_iff_reachable {V : Type*} {H : SimpleGraph V} {q v : V} :
    v ∈ (H.connectedComponentMk q).supp ↔ H.Reachable q v :=
  (ConnectedComponent.mem_supp_iff _ _).trans (ConnectedComponent.eq.trans reachable_comm)

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Lemma 3.2 in reachability form, extraction: a solution provides a matching of target size
whose residual graph connects every terminal to a given terminal `r`. -/
theorem TerminalSelectionStatement.exists_reachable
    (h : TerminalSelectionStatement G (terminals G)) {r : V} (hr : r ∈ terminals G) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (M.edgeSet.ncard : ℤ) = cyclomaticNumber G ∧
      ∀ t ∈ terminals G, (deletedMatching G M).Reachable r t := by
  obtain ⟨M, hM, hsize, c₀, hS, -⟩ := h.exists_residual_tree_component
  exact ⟨M, hM, hsize, fun t ht ↦ ConnectedComponent.exact ((hS hr).trans (hS ht).symm)⟩

/-- Lemma 3.2 in reachability form, criterion: a matching of target size whose residual graph
connects every terminal to one vertex `r` solves the terminal selection problem. -/
theorem terminalSelectionStatement_of_reachable (h23 : Is23Graph G) {M : G.Subgraph}
    (hM : M.IsMatching) (hsize : (M.edgeSet.ncard : ℤ) = cyclomaticNumber G) (r : V)
    (hr : ∀ t ∈ terminals G, (deletedMatching G M).Reachable r t) :
    TerminalSelectionStatement G (terminals G) :=
  (terminal_criterion G h23 hM hsize ((deletedMatching G M).connectedComponentMk r)
    fun t ht ↦ mem_supp_mk_iff_reachable.2 (hr t ht)).1

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/Multigraph/Defs.lean
section

/-!
# Loopless multigraphs

A loopless multigraph on a vertex type `V` with edge type `E` assigns to every edge an
unordered pair of distinct ends.  Parallel edges are allowed; a parallel pair is a cycle of
length two.  Subgraphs are given by their edge sets `F : Set E` and always keep every vertex
(deleting edges never deletes vertices).

These are the definitions used in the statements of 2DC and 3DC.
-/

namespace ThreeDecomposition

/-- A loopless multigraph: every edge has two distinct ends. -/
structure LooplessMultigraph (V : Type*) (E : Type*) where
  ends : E → Sym2 V
  loopless : ∀ e, ¬(ends e).IsDiag

namespace LooplessMultigraph

variable {V E : Type*} (G : LooplessMultigraph V E)

/-- The simple graph on `V` in which `u` and `v` are adjacent iff some edge of `F` has ends
`u` and `v`.  Connectivity of the spanning subgraph with edge set `F` is connectivity of this
graph. -/
def adjGraph (F : Set E) : SimpleGraph V where
  Adj u v := ∃ e ∈ F, G.ends e = s(u, v)
  symm := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨e, _, h⟩ => G.loopless e (h ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩

/-- The multigraph is connected. -/
def Connected : Prop :=
  (G.adjGraph Set.univ).Connected

/-- The edges of `F` incident with `v`. -/
def incidentIn (F : Set E) (v : V) : Set E :=
  {e | e ∈ F ∧ v ∈ G.ends e}

/-- The degree of `v`: the number of edges incident with `v` (parallel edges counted
separately). -/
noncomputable def degree (v : V) : ℕ :=
  (G.incidentIn Set.univ v).ncard

/-- `F` is a matching: no two edges of `F` share an end. -/
def IsMatching (F : Set E) : Prop :=
  ∀ v, (G.incidentIn F v).Subsingleton

/-- `F` is the edge set of a `2`-regular subgraph (not necessarily spanning, possibly empty):
every vertex meets either no edge or exactly two edges of `F`. -/
def IsTwoRegular (F : Set E) : Prop :=
  ∀ v, (G.incidentIn F v).ncard = 0 ∨ (G.incidentIn F v).ncard = 2

/-- `F` is the edge set of a spanning tree: no two edges of `F` are parallel, and the graph
they form on all of `V` is a tree. -/
def IsSpanningTree (F : Set E) : Prop :=
  Set.InjOn G.ends F ∧ (G.adjGraph F).IsTree

/-- `F` is the edge set of a cycle: a nonempty connected `2`-regular subgraph. -/
def IsCycle (F : Set E) : Prop :=
  F.Nonempty ∧ G.IsTwoRegular F ∧
    ∀ u v, (G.incidentIn F u).Nonempty → (G.incidentIn F v).Nonempty →
      (G.adjGraph F).Reachable u v

/-- Every cycle is separating: deleting the edges of any cycle disconnects the multigraph. -/
def IsFragile : Prop :=
  ∀ F, G.IsCycle F → ¬(G.adjGraph Fᶜ).Connected

end LooplessMultigraph

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/Statement.lean
section

/-!
# Statements of the main results

This file fixes the formal statements that the project proves.  It depends only on Mathlib,
`ThreeDecomposition/Basic/Definitions.lean`, `ThreeDecomposition/Basic/Fragile.lean` and
`ThreeDecomposition/Multigraph/Defs.lean`; reviewing those files is enough to check that the
statements match the paper.  Changes to any of them change what is proved and need explicit
review.

* Theorem 1.3 (`TerminalSelectionTheorem`).  Let `H` be a finite connected bridgeless simple
  graph, every vertex of which has degree two or three.  If `S` is the set of degree-two
  vertices and `|S| ≥ 2`, then `H` has a matching `M` of size `|E(H)| - |V(H)| + 1` such that
  `H - M` is the disjoint union of one tree containing `S` and zero or more cycles.
* Theorem 1.4 (`FragileDecompositionTheorem`).  Every finite connected simple fragile
  subcubic graph admits an edge partition into a spanning tree and a matching.
* 2-Decomposition Conjecture (`TwoDecompositionConjecture`).  Every finite connected
  loopless multigraph with all degrees two or three in which every cycle is separating has
  an edge partition into a spanning tree and a nonempty matching.
* 3-Decomposition Conjecture (`ThreeDecompositionConjecture`).  Every finite connected cubic
  loopless multigraph has an edge partition into a spanning tree, a `2`-regular subgraph,
  and a matching.
-/

namespace ThreeDecomposition

open SimpleGraph

universe u v

def TerminalSelectionTheorem : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → IsBridgeless G → Is23Graph G → 2 ≤ (terminals G).ncard →
      TerminalSelectionStatement G (terminals G)

def FragileDecompositionTheorem : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → IsFragile G → IsSubcubic G → HasTreeMatchingDecomposition G

def TwoDecompositionConjecture : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] (G : LooplessMultigraph V E),
    G.Connected → (∀ x, G.degree x = 2 ∨ G.degree x = 3) → G.IsFragile →
      ∃ T M : Set E, G.IsSpanningTree T ∧ G.IsMatching M ∧ M.Nonempty ∧
        Disjoint T M ∧ T ∪ M = Set.univ

def ThreeDecompositionConjecture : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] (G : LooplessMultigraph V E),
    G.Connected → (∀ x, G.degree x = 3) →
      ∃ T C M : Set E, G.IsSpanningTree T ∧ G.IsTwoRegular C ∧ G.IsMatching M ∧
        Disjoint T C ∧ Disjoint T M ∧ Disjoint C M ∧ T ∪ C ∪ M = Set.univ

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/MatchingComplement/Normalization.lean
section

/-!
# Normalization and transport lemmas for matching complements

This module provides basic unfolding lemmas for `deletedMatching G M = G.deleteEdges M.edgeSet`
together with transport of matchings and residual reachability along vertex maps (used in
`Lift.lean` and `Restore.lean`).

## Residual edges
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

variable {V : Type u}

lemma deletedMatching_le
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph) :
    deletedMatching G M ≤ G := by
  exact SimpleGraph.deleteEdges_le _

/-- An edge is residual exactly when it is an edge of `G` outside the matching. -/
lemma deletedMatching_adj {G : SimpleGraph V} [DecidableRel G.Adj] {M : G.Subgraph} {u v : V} :
    (deletedMatching G M).Adj u v ↔ G.Adj u v ∧ ¬M.Adj u v :=
  deleteEdges_adj

lemma deletedMatching_not_adj_of_matching_adj
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    {u v : V} (huv : M.Adj u v) :
    ¬(deletedMatching G M).Adj u v :=
  fun hres ↦ (deletedMatching_adj.1 hres).2 huv

lemma deletedMatching_edgeSet_disjoint_matching
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph) :
    Disjoint (deletedMatching G M).edgeSet M.edgeSet := by
  rw [Set.disjoint_left]
  intro e heH heM
  induction e using Sym2.inductionOn with
  | _ u v =>
      have hres : (deletedMatching G M).Adj u v :=
        (SimpleGraph.mem_edgeSet (deletedMatching G M)).mp heH
      exact (deletedMatching_adj.1 hres).2 (M.mem_edgeSet.mp heM)

end ThreeDecomposition

/-!
## Transporting matchings and reachability from a reduced graph

The local reductions produce a graph `J` on a vertex subtype `{v // p v}`, and a solution of the
terminal selection problem for `J` is lifted to the original graph `G`.

* `ThreeDecomposition.imageSubgraph`: pushes a matching `M` of `J` forward along an injective
  vertex map `φ`.
* `ThreeDecomposition.transferSubgraph`: reads a subgraph of `H` with edges in `G` as a subgraph
  of `G`.
* `ThreeDecomposition.reachable_map_of_adj`: transports residual reachability edge by edge.
-/

namespace ThreeDecomposition

open SimpleGraph

section Image

variable {V W : Type*}

/-- The `G`-edges `φ u φ v` with `uv` an edge of `M`, together with their endpoints. -/
def imageSubgraph (G : SimpleGraph V) {H : SimpleGraph W} (M : H.Subgraph) (φ : W → V) :
    G.Subgraph where
  verts := {x | ∃ y, G.Adj x y ∧ ∃ u v, M.Adj u v ∧ φ u = x ∧ φ v = y}
  Adj x y := G.Adj x y ∧ ∃ u v, M.Adj u v ∧ φ u = x ∧ φ v = y
  adj_sub h := h.1
  edge_vert h := ⟨_, h⟩
  symm := ⟨by
    rintro _ _ ⟨hxy, u, v, huv, rfl, rfl⟩
    exact ⟨hxy.symm, v, u, huv.symm, rfl, rfl⟩⟩

variable {G : SimpleGraph V} {H : SimpleGraph W} {M : H.Subgraph} {φ : W → V}

lemma imageSubgraph_adj {x y : V} :
    (imageSubgraph G M φ).Adj x y ↔ G.Adj x y ∧ ∃ u v, M.Adj u v ∧ φ u = x ∧ φ v = y :=
  Iff.rfl

lemma mem_imageSubgraph_verts {x : V} :
    x ∈ (imageSubgraph G M φ).verts ↔ ∃ y, (imageSubgraph G M φ).Adj x y :=
  Iff.rfl

lemma imageSubgraph_adj_of_adj {u v : W} (huv : M.Adj u v) (hG : G.Adj (φ u) (φ v)) :
    (imageSubgraph G M φ).Adj (φ u) (φ v) :=
  ⟨hG, u, v, huv, rfl, rfl⟩

lemma adj_of_imageSubgraph_adj (hφ : φ.Injective) {u v : W}
    (h : (imageSubgraph G M φ).Adj (φ u) (φ v)) : M.Adj u v := by
  obtain ⟨-, u', v', huv, hu, hv⟩ := h
  rwa [← hφ hu, ← hφ hv]

lemma map_mem_imageSubgraph_verts {u v : W} (huv : M.Adj u v) (hG : G.Adj (φ u) (φ v)) :
    φ u ∈ (imageSubgraph G M φ).verts :=
  (imageSubgraph_adj_of_adj huv hG).fst_mem

/-- A vertex outside the range of `φ` is exposed by the image. -/
lemma notMem_imageSubgraph_verts {x : V} (hx : ∀ w, φ w ≠ x) :
    x ∉ (imageSubgraph G M φ).verts := by
  rintro ⟨y, -, u, v, -, hu, -⟩
  exact hx u hu

/-- The image of a matching under an injective vertex map is a matching. -/
theorem isMatching_imageSubgraph (hφ : φ.Injective) (hM : M.IsMatching) :
    (imageSubgraph G M φ).IsMatching := by
  rintro _ ⟨y, hxy, u, v, huv, rfl, rfl⟩
  refine ⟨φ v, ⟨hxy, u, v, huv, rfl, rfl⟩, ?_⟩
  rintro _ ⟨-, u', v', huv', hu, rfl⟩
  rw [hφ hu] at huv'
  rw [hM.eq_of_adj_left huv' huv]

/-- If `φ` sends the edges of `M` to edges of `G`, the edges of the image are the images of the
edges of `M`. -/
theorem edgeSet_imageSubgraph (hG : ∀ ⦃u v⦄, M.Adj u v → G.Adj (φ u) (φ v)) :
    (imageSubgraph G M φ).edgeSet = Sym2.map φ '' M.edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Subgraph.mem_edgeSet, Set.mem_image]
    constructor
    · rintro ⟨-, u, v, huv, rfl, rfl⟩
      exact ⟨s(u, v), huv, rfl⟩
    · rintro ⟨e, he, hxy⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [Subgraph.mem_edgeSet] at he
        rw [Sym2.map_mk, Sym2.eq_iff] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact imageSubgraph_adj_of_adj he (hG he)
        · exact imageSubgraph_adj_of_adj he.symm (hG he.symm)

/-- An injective vertex map sending the edges of `M` to edges of `G` preserves the number of
edges. -/
theorem ncard_edgeSet_imageSubgraph (hφ : φ.Injective)
    (hG : ∀ ⦃u v⦄, M.Adj u v → G.Adj (φ u) (φ v)) :
    (imageSubgraph G M φ).edgeSet.ncard = M.edgeSet.ncard := by
  rw [edgeSet_imageSubgraph hG, Set.ncard_image_of_injective _ (Sym2.map.injective hφ)]

end Image

section Transfer

variable {V : Type*} {G H : SimpleGraph V}

/-- A subgraph of `H` all of whose edges are edges of `G`, viewed as a subgraph of `G`. -/
def transferSubgraph (N : H.Subgraph) (h : ∀ ⦃p q : V⦄, N.Adj p q → G.Adj p q) :
    G.Subgraph where
  verts := N.verts
  Adj := N.Adj
  adj_sub hpq := h hpq
  edge_vert := N.edge_vert
  symm := N.symm

-- Written out by hand in the port (the original uses `@[simps]`).
@[simp]
lemma transferSubgraph_verts (N : H.Subgraph) (h : ∀ ⦃p q : V⦄, N.Adj p q → G.Adj p q) :
    (transferSubgraph N h).verts = N.verts :=
  rfl

-- Written out by hand in the port (the original uses `@[simps]`).
@[simp]
lemma transferSubgraph_Adj (N : H.Subgraph) (h : ∀ ⦃p q : V⦄, N.Adj p q → G.Adj p q)
    (p q : V) : (transferSubgraph N h).Adj p q ↔ N.Adj p q :=
  Iff.rfl

variable {N : H.Subgraph} (h : ∀ ⦃p q : V⦄, N.Adj p q → G.Adj p q)

lemma isMatching_transferSubgraph (hN : N.IsMatching) : (transferSubgraph N h).IsMatching :=
  hN

@[simp]
lemma edgeSet_transferSubgraph : (transferSubgraph N h).edgeSet = N.edgeSet :=
  rfl

end Transfer

section Reachable

variable {V W : Type*}

/-- Reachability is transported along a map sending the ends of every edge to reachable
vertices. -/
theorem reachable_map_of_adj {H : SimpleGraph W} {K : SimpleGraph V} (f : W → V)
    (h : ∀ ⦃p q : W⦄, H.Adj p q → K.Reachable (f p) (f q)) {p q : W} (hpq : H.Reachable p q) :
    K.Reachable (f p) (f q) := by
  rw [reachable_iff_reflTransGen] at hpq ⊢
  exact Relation.ReflTransGen.lift' f
    (fun a b hab ↦ (reachable_iff_reflTransGen _ _).1 (h hab)) _ _ hpq

lemma reachable_of_sym2_eq {K : SimpleGraph V} {p q u w : V} (h : s(p, q) = s(u, w))
    (huw : K.Reachable u w) : K.Reachable p q := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [huw, huw.symm]

end Reachable

section Sym2

variable {V : Type*}

lemma sym2_mk_ne_of_left {c d p q : V} (hp : c ≠ p) (hq : c ≠ q) : s(c, d) ≠ s(p, q) :=
  fun h ↦ (Sym2.mem_iff.1 (h ▸ Sym2.mem_mk_left c d)).elim hp hq

lemma sym2_mk_ne_of_right {c d p q : V} (hp : d ≠ p) (hq : d ≠ q) : s(c, d) ≠ s(p, q) :=
  fun h ↦ (Sym2.mem_iff.1 (h ▸ Sym2.mem_mk_right c d)).elim hp hq

end Sym2

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/Reduction.lean
section

/-!
# Graph reductions (Section 3.2, Lemma 3.4)

This module defines the two local graph reductions used in Section 3.2 (Lemma 3.4) and Section 3.4
of the paper—vertex suppression (`suppress`) and triangle replacement at a terminal
(`replaceTriangle`)—and proves that both preserve connectivity, bridgelessness, and the
`{2,3}`-graph property, together with the configuration analysis excluding degenerate common
neighbours (`eq_triangle_of_adj_terminals`, `ne_of_adj_terminals`, `ne_of_triangle`).

## Graphs on a vertex subtype
-/

namespace ThreeDecomposition

open SimpleGraph Finset

variable {V : Type*} [Fintype V] {p : V → Prop} [DecidablePred p]

/-- The degree of a vertex of a graph on `{v // p v}` whose adjacency is pulled back from `H`
is the number of `H`-neighbours satisfying `p`. -/
theorem degree_eq_card_filter_of_adj_iff (G' : SimpleGraph {v // p v}) [DecidableRel G'.Adj]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hadj : ∀ u v, G'.Adj u v ↔ H.Adj u v)
    (v : {v // p v}) :
    G'.degree v = #((H.neighborFinset v).filter p) := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_subtype]
  congr 1
  ext w
  simp [hadj]

section DegreeEq

variable {G : SimpleGraph V} [DecidableRel G.Adj] {G' : SimpleGraph {v // p v}}
  [DecidableRel G'.Adj]

lemma mem_terminals_iff_of_degree_eq (hdeg : ∀ v, G'.degree v = G.degree v)
    (v : {v // p v}) : v ∈ terminals G' ↔ (v : V) ∈ terminals G := by
  simp [hdeg]

lemma is23Graph_of_degree_eq (hdeg : ∀ v, G'.degree v = G.degree v) (hG : Is23Graph G) :
    Is23Graph G' :=
  fun v ↦ hdeg v ▸ hG v

lemma card_terminalFinset_of_degree_eq (hdeg : ∀ v, G'.degree v = G.degree v) :
    #(terminalFinset G') = #((terminalFinset G).filter p) := by
  rw [← Finset.card_subtype]
  congr 1
  ext v
  simp [terminalFinset, hdeg]

lemma two_mul_card_edgeFinset_of_degree_eq (hdeg : ∀ v, G'.degree v = G.degree v) :
    2 * #G'.edgeFinset = ∑ v ∈ univ.filter p, G.degree v := by
  classical
  rw [← sum_degrees_eq_twice_card_edges,
    Finset.sum_subtype (p := p) (univ.filter p) (by simp) fun v ↦ G.degree v]
  exact Finset.sum_congr rfl fun v _ ↦ hdeg v

end DegreeEq

lemma ncard_terminals (G : SimpleGraph V) [DecidableRel G.Adj] :
    (terminals G).ncard = #(terminalFinset G) := by
  classical
  rw [Set.ncard_eq_toFinset_card', terminals_eq_terminalFinset]

section Card

variable [DecidableEq V]

lemma card_subtype_ne_add_one (s : V) : Fintype.card {v // v ≠ s} + 1 = Fintype.card V := by
  rw [Fintype.card_subtype, filter_ne', card_erase_add_one (mem_univ s), card_univ]

lemma card_subtype_ne (s : V) : Fintype.card {v // v ≠ s} = Fintype.card V - 1 := by
  have := card_subtype_ne_add_one s
  omega

lemma filter_ne_and_ne_eq (a b : V) :
    univ.filter (fun v : V ↦ v ≠ a ∧ v ≠ b) = (univ.erase a).erase b := by
  ext v
  simp [and_comm]

lemma card_subtype_ne_and_ne_add_two {a b : V} (hab : a ≠ b) :
    Fintype.card {v // v ≠ a ∧ v ≠ b} + 2 = Fintype.card V := by
  rw [Fintype.card_subtype, filter_ne_and_ne_eq, ← card_univ,
    ← card_erase_add_one (mem_univ a), ← card_erase_add_one (mem_erase.2 ⟨hab.symm, mem_univ b⟩)]

omit [Fintype V] in
lemma card_insert_erase {N : Finset V} {c d : V} (hc : c ∉ N) (hd : d ∈ N) :
    #(insert c (N.erase d)) = #N := by
  rw [card_insert_of_notMem fun hc' ↦ hc (mem_of_mem_erase hc'), card_erase_add_one hd]

end Card

end ThreeDecomposition

/-!
## Transporting reachability along edge-collapsing maps

A map `f : V → W` is *edge-collapsing* from `G` to `G'` if it sends every edge of `G` either to
an edge of `G'` or to a single vertex (`IsCollapseMap`).  Such maps preserve reachability and
certify non-bridges (`IsCollapseMap.not_isBridge`).
-/

namespace ThreeDecomposition

open SimpleGraph

variable {V W : Type*}

/-- `f` sends every edge of `G` either to an edge of `G'` or to a single vertex. -/
def IsCollapseMap (G : SimpleGraph V) (G' : SimpleGraph W) (f : V → W) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → f u = f v ∨ G'.Adj (f u) (f v)

namespace IsCollapseMap

variable {G H : SimpleGraph V} {G' H' : SimpleGraph W} {f : V → W}

lemma of_hom (φ : G →g G') : IsCollapseMap G G' φ :=
  fun _ _ h ↦ Or.inr (φ.map_adj h)

lemma mono (hf : IsCollapseMap G G' f) (hH : H ≤ G) (hH' : G' ≤ H') : IsCollapseMap H H' f :=
  fun _ _ h ↦ (hf (hH h)).imp_right fun h' ↦ hH' h'

/-- Criterion for an edge-collapsing map between graphs with deleted edge sets. -/
lemma deleteEdges {D : Set (Sym2 V)} {D' : Set (Sym2 W)}
    (h : ∀ ⦃u v : V⦄, G.Adj u v → s(u, v) ∉ D →
      f u = f v ∨ (G'.Adj (f u) (f v) ∧ s(f u, f v) ∉ D')) :
    IsCollapseMap (G.deleteEdges D) (G'.deleteEdges D') f := by
  intro u v huv
  rw [deleteEdges_adj] at huv ⊢
  exact h huv.1 huv.2

/-- Edge-collapsing maps preserve reachability. -/
theorem reachable (hf : IsCollapseMap G G' f) {u v : V} (h : G.Reachable u v) :
    G'.Reachable (f u) (f v) :=
  reachable_map_of_adj f (fun _ _ hab ↦ (hf hab).elim (fun heq ↦ heq ▸ .refl _) Adj.reachable) h

/-- Surjective edge-collapsing maps preserve preconnectivity. -/
theorem preconnected (hf : IsCollapseMap G G' f) (hsurj : Function.Surjective f)
    (hG : G.Preconnected) : G'.Preconnected := by
  intro x y
  obtain ⟨u, rfl⟩ := hsurj x
  obtain ⟨v, rfl⟩ := hsurj y
  exact hf.reachable (hG u v)

/-- Surjective edge-collapsing maps preserve connectivity. -/
theorem connected (hf : IsCollapseMap G G' f) (hsurj : Function.Surjective f)
    (hG : G.Connected) : G'.Connected :=
  haveI := hG.nonempty.map f
  ⟨hf.preconnected hsurj hG.preconnected⟩

/-- Non-bridge criterion: if `u` and `v` are reachable in `G` after deleting `D`, and `f` is
edge-collapsing from `G.deleteEdges D` to `G'.deleteEdges {s(x, y)}` with `f u = x` and
`f v = y`, then `s(x, y)` is not a bridge of `G'`. -/
theorem not_isBridge {D : Set (Sym2 V)} {u v : V} {x y : W}
    (hf : IsCollapseMap (G.deleteEdges D) (G'.deleteEdges {s(x, y)}) f)
    (hu : f u = x) (hv : f v = y) (huv : (G.deleteEdges D).Reachable u v) :
    ¬G'.IsBridge s(x, y) := by
  subst hu hv
  rw [isBridge_iff, not_not]
  exact hf.reachable huv

end IsCollapseMap

/-- If `S` is closed under `G`-adjacency, then every vertex reachable from a vertex of `S` lies
in `S`. -/
theorem mem_of_reachable_of_closed {G : SimpleGraph V} {S : Set V}
    (hS : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S → v ∈ S) {u v : V} (hu : u ∈ S)
    (h : G.Reachable u v) : v ∈ S := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hu
  | tail _ hbc ih => exact hS hbc ih

/-- If `S` is closed under adjacency in `G` with the edge `s(u, v)` deleted, `u ∈ S` and
`v ∉ S`, then `s(u, v)` is a bridge of `G`. -/
theorem isBridge_of_closed {G : SimpleGraph V} {S : Set V} {u v : V}
    (hS : ∀ ⦃p q : V⦄, G.Adj p q → s(p, q) ≠ s(u, v) → p ∈ S → q ∈ S)
    (hu : u ∈ S) (hv : v ∉ S) : G.IsBridge s(u, v) := by
  rw [isBridge_iff]
  intro h
  refine hv (mem_of_reachable_of_closed (fun p q hpq hp ↦ ?_) hu h)
  rw [deleteEdges_adj, Set.mem_singleton_iff] at hpq
  exact hS hpq.1 hpq.2 hp

section Retract

variable {p : V → Prop} [DecidablePred p]

/-- The retraction of `V` onto `{v // p v}` that fixes the vertices satisfying `p` and sends
every other vertex to `t`. -/
def subtypeRetract (t : {v // p v}) (v : V) : {v // p v} :=
  if h : p v then ⟨v, h⟩ else t

lemma subtypeRetract_of_pos (t : {v // p v}) {v : V} (h : p v) :
    subtypeRetract t v = ⟨v, h⟩ := by
  simp [subtypeRetract, h]

lemma subtypeRetract_of_neg (t : {v // p v}) {v : V} (h : ¬p v) :
    subtypeRetract t v = t := by
  simp [subtypeRetract, h]

@[simp]
lemma subtypeRetract_coe (t : {v // p v}) (v : {v // p v}) :
    subtypeRetract t (v : V) = v :=
  subtypeRetract_of_pos t v.2

lemma subtypeRetract_surjective (t : {v // p v}) : Function.Surjective (subtypeRetract t) :=
  fun v ↦ ⟨v, subtypeRetract_coe t v⟩

end Retract

end ThreeDecomposition

/-!
## Suppressing a terminal

Let `s` be a vertex whose neighbours are two distinct non-adjacent vertices `a` and `b`.
Suppressing `s` deletes `s` and joins `a` and `b` by a new edge (`suppress`).  This operation
serves both Lemma 3.4(a) (contracting the edge between two adjacent terminals `u, v` is the
suppression of `v`) and the inductive step `k ≥ 3` in Section 3.4.
-/

namespace ThreeDecomposition

open SimpleGraph Finset

variable {V : Type*}

/-- Suppression of `s` with neighbours `a` and `b`: the graph on `{v // v ≠ s}` whose edges are
the edges of `G` among the remaining vertices together with the edge `ab`.  Since
`SimpleGraph.edge a a = ⊥`, this is a simple graph without any hypothesis on `a` and `b`. -/
def suppress (G : SimpleGraph V) (s a b : V) : SimpleGraph {v // v ≠ s} :=
  (G ⊔ edge a b).comap Subtype.val

/-- The hypotheses for suppressing `s`: its neighbours are exactly the two distinct non-adjacent
vertices `a` and `b`. -/
structure IsSuppressible (G : SimpleGraph V) (s a b : V) : Prop where
  adj_left : G.Adj s a
  adj_right : G.Adj s b
  ne : a ≠ b
  not_adj : ¬G.Adj a b
  eq_or_eq_of_adj : ∀ ⦃w : V⦄, G.Adj s w → w = a ∨ w = b

variable {G : SimpleGraph V} {s a b : V}

lemma suppress_adj {u v : {v // v ≠ s}} :
    (suppress G s a b).Adj u v ↔
      G.Adj u v ∨ ((u : V) = a ∧ (v : V) = b ∨ (u : V) = b ∧ (v : V) = a) ∧ (u : V) ≠ v := by
  simp only [suppress, comap_adj, sup_adj, edge_adj]

instance [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (suppress G s a b).Adj :=
  inferInstanceAs (DecidableRel ((G ⊔ edge a b).comap Subtype.val).Adj)

namespace IsSuppressible

variable (h : IsSuppressible G s a b)
include h

lemma left_ne : a ≠ s := h.adj_left.ne'

lemma right_ne : b ≠ s := h.adj_right.ne'

lemma adj_iff {w : V} : G.Adj s w ↔ w = a ∨ w = b :=
  ⟨fun hw ↦ h.eq_or_eq_of_adj hw, by rintro (rfl | rfl); exacts [h.adj_left, h.adj_right]⟩

lemma suppress_adj_iff {u v : {v // v ≠ s}} :
    (suppress G s a b).Adj u v ↔
      G.Adj u v ∨ ((u : V) = a ∧ (v : V) = b) ∨ ((u : V) = b ∧ (v : V) = a) := by
  rw [suppress_adj]
  have := h.ne
  constructor
  · rintro (huv | ⟨huv, -⟩)
    · exact Or.inl huv
    · exact Or.inr huv
  · rintro (huv | huv)
    · exact Or.inl huv
    · refine Or.inr ⟨huv, ?_⟩
      rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] <;> tauto

lemma symm : IsSuppressible G s b a :=
  ⟨h.adj_right, h.adj_left, h.ne.symm, fun hba ↦ h.not_adj hba.symm,
    fun _ hw ↦ (h.eq_or_eq_of_adj hw).symm⟩

section Finite

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

lemma neighborFinset_self : G.neighborFinset s = {a, b} := by
  ext w
  simp [h.adj_iff]

omit [DecidableEq V] in
lemma degree_self : G.degree s = 2 := by
  classical
  rw [← card_neighborFinset_eq_degree, h.neighborFinset_self, card_pair h.ne]

omit [DecidableEq V] in
lemma mem_terminals : s ∈ terminals G := h.degree_self

/-- Suppression does not change the degree of any remaining vertex. -/
theorem degree_suppress (v : {v // v ≠ s}) : (suppress G s a b).degree v = G.degree v := by
  rw [degree_eq_card_filter_of_adj_iff (suppress G s a b) (G ⊔ edge a b) fun _ _ ↦ Iff.rfl,
    ← card_neighborFinset_eq_degree]
  obtain ⟨v, hv⟩ := v
  have hne := h.ne
  have hab := h.not_adj
  have hsa := h.adj_left
  have hsb := h.adj_right
  have hrange := h.eq_or_eq_of_adj
  dsimp only
  by_cases hva : v = a
  · subst hva
    have : ((G ⊔ edge v b).neighborFinset v).filter (· ≠ s) =
        insert b ((G.neighborFinset v).erase s) := by
      ext w
      simp only [mem_filter, mem_neighborFinset, sup_adj, edge_adj, mem_insert, mem_erase]
      grind [G.adj_symm]
    rw [this, card_insert_erase (by simpa using hab) (by simpa using hsa.symm)]
  by_cases hvb : v = b
  · subst hvb
    have : ((G ⊔ edge a v).neighborFinset v).filter (· ≠ s) =
        insert a ((G.neighborFinset v).erase s) := by
      ext w
      simp only [mem_filter, mem_neighborFinset, sup_adj, edge_adj, mem_insert, mem_erase]
      grind [G.adj_symm]
    rw [this, card_insert_erase (by simpa using fun h' ↦ hab h'.symm)
      (by simpa using hsb.symm)]
  · congr 1
    ext w
    simp only [mem_filter, mem_neighborFinset, sup_adj, edge_adj]
    grind [G.adj_symm]

theorem is23Graph_suppress (hG : Is23Graph G) : Is23Graph (suppress G s a b) :=
  is23Graph_of_degree_eq h.degree_suppress hG

lemma mem_terminals_suppress_iff (v : {v // v ≠ s}) :
    v ∈ terminals (suppress G s a b) ↔ (v : V) ∈ terminals G :=
  mem_terminals_iff_of_degree_eq h.degree_suppress v

/-- Suppression removes exactly one terminal, namely `s`. -/
theorem card_terminalFinset_suppress :
    #(terminalFinset (suppress G s a b)) + 1 = #(terminalFinset G) := by
  rw [card_terminalFinset_of_degree_eq h.degree_suppress, filter_ne',
    card_erase_add_one (by simpa [terminalFinset] using h.degree_self)]

theorem ncard_terminals_suppress :
    (terminals (suppress G s a b)).ncard + 1 = (terminals G).ncard := by
  rw [ncard_terminals, ncard_terminals, h.card_terminalFinset_suppress]

/-- Suppression removes exactly one edge. -/
theorem card_edgeFinset_suppress :
    #(suppress G s a b).edgeFinset + 1 = #G.edgeFinset := by
  have h1 := two_mul_card_edgeFinset_of_degree_eq h.degree_suppress
  have h2 := sum_erase_add univ (fun v ↦ G.degree v) (mem_univ s)
  have h3 := G.sum_degrees_eq_twice_card_edges
  rw [filter_ne'] at h1
  rw [h.degree_self] at h2
  omega

/-- Suppression preserves the cyclomatic number, i.e. the target matching size. -/
theorem cyclomaticNumber_suppress :
    cyclomaticNumber (suppress G s a b) = cyclomaticNumber G := by
  have h1 := h.card_edgeFinset_suppress
  have h2 := card_subtype_ne_add_one (V := V) s
  unfold cyclomaticNumber
  omega

end Finite

/-- The retraction `V → {v // v ≠ s}` sending `s` to `t ∈ {a, b}` is edge-collapsing from `G`
to the suppressed graph, also after deleting edge sets `D` and `D'`, provided old edges outside
`D` stay outside `D'`, and the new edge `ab` is outside `D'` whenever some edge `sr` with
`r ≠ t` is outside `D`. -/
lemma isCollapseMap_deleteEdges [DecidableEq V] (t : {v // v ≠ s})
    (ht : (t : V) = a ∨ (t : V) = b)
    {D : Set (Sym2 V)} {D' : Set (Sym2 {v // v ≠ s})}
    (hold : ∀ u v : {v // v ≠ s}, G.Adj u v → s((u : V), v) ∉ D → s(u, v) ∉ D')
    (hnew : ∀ u v : {v // v ≠ s}, (u : V) = a → (v : V) = b →
      (∃ r, G.Adj s r ∧ r ≠ t ∧ s(s, r) ∉ D) → s(u, v) ∉ D') :
    IsCollapseMap (G.deleteEdges D) ((suppress G s a b).deleteEdges D') (subtypeRetract t) := by
  have key : ∀ q, G.Adj s q → s(s, q) ∉ D →
      subtypeRetract t s = subtypeRetract t q ∨
        ((suppress G s a b).Adj (subtypeRetract t s) (subtypeRetract t q) ∧
          s(subtypeRetract t s, subtypeRetract t q) ∉ D') := by
    intro q hq hD
    have hqs : q ≠ s := hq.ne'
    rw [subtypeRetract_of_neg t (not_not.2 rfl), subtypeRetract_of_pos t hqs]
    by_cases hqt : q = t
    · exact Or.inl (Subtype.ext hqt.symm)
    right
    have hex : ∃ r, G.Adj s r ∧ r ≠ t ∧ s(s, r) ∉ D := ⟨q, hq, hqt, hD⟩
    rcases h.eq_or_eq_of_adj hq with rfl | rfl <;> rcases ht with ht | ht
    · exact absurd ht.symm hqt
    · refine ⟨h.suppress_adj_iff.2 (Or.inr (Or.inr ⟨ht, rfl⟩)), ?_⟩
      rw [Sym2.eq_swap]
      exact hnew _ _ rfl ht hex
    · exact ⟨h.suppress_adj_iff.2 (Or.inr (Or.inl ⟨ht, rfl⟩)), hnew _ _ ht rfl hex⟩
    · exact absurd ht.symm hqt
  refine IsCollapseMap.deleteEdges fun p q hpq hD ↦ ?_
  by_cases hp : p = s
  · subst hp
    exact key q hpq hD
  by_cases hq : q = s
  · subst hq
    rw [Sym2.eq_swap] at hD
    rcases key p hpq.symm hD with heq | ⟨hadj, hD'⟩
    · exact Or.inl heq.symm
    · exact Or.inr ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩
  rw [subtypeRetract_of_pos t hp, subtypeRetract_of_pos t hq]
  exact Or.inr ⟨h.suppress_adj_iff.2 (Or.inl hpq), hold ⟨p, hp⟩ ⟨q, hq⟩ hpq hD⟩

/-- Suppression preserves connectivity. -/
theorem connected_suppress (hG : G.Connected) : (suppress G s a b).Connected := by
  classical
  have hf := h.isCollapseMap_deleteEdges (D := ∅) (D' := ∅) ⟨a, h.left_ne⟩ (Or.inl rfl)
    (fun _ _ _ _ ↦ Set.notMem_empty _) (fun _ _ _ _ _ ↦ Set.notMem_empty _)
  rw [deleteEdges_empty, deleteEdges_empty] at hf
  exact hf.connected (subtypeRetract_surjective _) hG

/-- The new edge `ab` of the suppressed graph is not a bridge, since `sa` is not a bridge
of `G`. -/
lemma not_isBridge_new (hsa : ¬G.IsBridge s(s, a)) {u v : {v // v ≠ s}} (hu : (u : V) = a)
    (hv : (v : V) = b) : ¬(suppress G s a b).IsBridge s(u, v) := by
  classical
  rw [isBridge_iff, not_not] at hsa
  rw [Sym2.eq_swap]
  refine IsCollapseMap.not_isBridge (h.isCollapseMap_deleteEdges v (Or.inr hv) ?_ ?_)
    (subtypeRetract_of_neg v (not_not.2 rfl)) (hu ▸ subtypeRetract_coe v u) hsa
  · intro p q hpq _ hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff,
      Subtype.ext_iff, hu, hv] at hmem
    rcases hmem with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact h.not_adj (hp ▸ hq ▸ hpq).symm
    · exact h.not_adj (hp ▸ hq ▸ hpq)
  · rintro _ _ _ _ ⟨r, hr, hrb, hD⟩
    rcases h.eq_or_eq_of_adj hr with rfl | rfl
    · exact absurd rfl hD
    · exact absurd hv.symm hrb

/-- An old edge of the suppressed graph is not a bridge, since it is not a bridge of `G`. -/
lemma not_isBridge_old {u v : {v // v ≠ s}} (huv : G.Adj u v)
    (hnb : ¬G.IsBridge s((u : V), v)) : ¬(suppress G s a b).IsBridge s(u, v) := by
  classical
  rw [isBridge_iff, not_not] at hnb
  refine IsCollapseMap.not_isBridge
    (h.isCollapseMap_deleteEdges ⟨a, h.left_ne⟩ (Or.inl rfl) ?_ ?_)
    (subtypeRetract_coe _ u) (subtypeRetract_coe _ v) hnb
  · intro p q _ hD hmem
    rw [Set.mem_singleton_iff] at hD hmem
    exact hD (by simpa using congrArg (Sym2.map Subtype.val) hmem)
  · intro p q hp hq _ hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff,
      Subtype.ext_iff, hp, hq] at hmem
    rcases hmem with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact h.not_adj (hu ▸ hv ▸ huv)
    · exact h.not_adj (hu ▸ hv ▸ huv).symm

/-- Suppression preserves bridgelessness. -/
theorem isBridgeless_suppress [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsBridgeless G) : IsBridgeless (suppress G s a b) := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, h.suppress_adj_iff] at he
    rcases he with huv | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact h.not_isBridge_old huv (hG huv)
    · exact h.not_isBridge_new (hG h.adj_left) hu hv
    · rw [Sym2.eq_swap]
      exact h.not_isBridge_new (hG h.adj_left) hv hu

/-- Suppression preserves the hypotheses of the terminal-selection theorem. -/
theorem isTerminalSelectionInstance_suppress [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsTerminalSelectionInstance G) : IsTerminalSelectionInstance (suppress G s a b) :=
  ⟨h.connected_suppress hG.1, h.isBridgeless_suppress hG.2.1, h.is23Graph_suppress hG.2.2⟩

end IsSuppressible

end ThreeDecomposition

/-!
## Replacing a triangle at a terminal (Lemma 3.4(b))

Let `s` be a terminal with neighbours `a` and `b` such that `ab` is an edge, the neighbours of
`a` are `s, b, x`, those of `b` are `s, a, y`, and `x ≠ y` lie outside `{s, a, b}`.  Lemma 3.4(b)
replaces the triangle `sab` by a single terminal joined to `x` and `y` (`replaceTriangle`).
-/

namespace ThreeDecomposition

open SimpleGraph Finset

variable {V : Type*}

/-- Triangle replacement: the graph on `{v // v ≠ a ∧ v ≠ b}` whose edges are the edges of `G`
among the remaining vertices together with `sx` and `sy`.  Since `SimpleGraph.edge v v = ⊥`,
this is a simple graph without any hypothesis on the vertices. -/
def replaceTriangle (G : SimpleGraph V) (s a b x y : V) : SimpleGraph {v // v ≠ a ∧ v ≠ b} :=
  (G ⊔ edge s x ⊔ edge s y).comap Subtype.val

/-- The hypotheses for replacing the triangle `sab`: `N(s) = {a, b}`, `N(a) = {s, b, x}`,
`N(b) = {s, a, y}`, and `x ≠ y` lie outside `{s, a, b}`. -/
structure IsReplaceableTriangle (G : SimpleGraph V) (s a b x y : V) : Prop where
  adj_sa : G.Adj s a
  adj_sb : G.Adj s b
  adj_ab : G.Adj a b
  adj_ax : G.Adj a x
  adj_by : G.Adj b y
  eq_of_adj_s : ∀ ⦃w : V⦄, G.Adj s w → w = a ∨ w = b
  eq_of_adj_a : ∀ ⦃w : V⦄, G.Adj a w → w = s ∨ w = b ∨ w = x
  eq_of_adj_b : ∀ ⦃w : V⦄, G.Adj b w → w = s ∨ w = a ∨ w = y
  x_ne_y : x ≠ y
  x_ne_s : x ≠ s
  x_ne_b : x ≠ b
  y_ne_s : y ≠ s
  y_ne_a : y ≠ a

variable {G : SimpleGraph V} {s a b x y : V}

lemma replaceTriangle_adj {u v : {v // v ≠ a ∧ v ≠ b}} :
    (replaceTriangle G s a b x y).Adj u v ↔
      (G.Adj u v ∨ ((u : V) = s ∧ (v : V) = x ∨ (u : V) = x ∧ (v : V) = s) ∧ (u : V) ≠ v) ∨
        ((u : V) = s ∧ (v : V) = y ∨ (u : V) = y ∧ (v : V) = s) ∧ (u : V) ≠ v := by
  simp only [replaceTriangle, comap_adj, sup_adj, edge_adj]

instance [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (replaceTriangle G s a b x y).Adj :=
  inferInstanceAs (DecidableRel ((G ⊔ edge s x ⊔ edge s y).comap Subtype.val).Adj)

namespace IsReplaceableTriangle

variable (h : IsReplaceableTriangle G s a b x y)
include h

lemma s_ne_a : s ≠ a := h.adj_sa.ne

lemma s_ne_b : s ≠ b := h.adj_sb.ne

lemma a_ne_b : a ≠ b := h.adj_ab.ne

lemma x_ne_a : x ≠ a := h.adj_ax.ne'

lemma y_ne_b : y ≠ b := h.adj_by.ne'

lemma s_mem : s ≠ a ∧ s ≠ b := ⟨h.s_ne_a, h.s_ne_b⟩

lemma x_mem : x ≠ a ∧ x ≠ b := ⟨h.x_ne_a, h.x_ne_b⟩

lemma y_mem : y ≠ a ∧ y ≠ b := ⟨h.y_ne_a, h.y_ne_b⟩

/-- The terminal `s` as a vertex of the reduced graph. -/
def sVert : {v // v ≠ a ∧ v ≠ b} := ⟨s, h.s_mem⟩

lemma symm : IsReplaceableTriangle G s b a y x :=
  ⟨h.adj_sb, h.adj_sa, h.adj_ab.symm, h.adj_by, h.adj_ax,
    fun _ hw ↦ (h.eq_of_adj_s hw).symm, h.eq_of_adj_b, h.eq_of_adj_a, h.x_ne_y.symm, h.y_ne_s,
    h.y_ne_a, h.x_ne_s, h.x_ne_b⟩

lemma replaceTriangle_adj_iff {u v : {v // v ≠ a ∧ v ≠ b}} :
    (replaceTriangle G s a b x y).Adj u v ↔
      G.Adj u v ∨ ((u : V) = s ∧ (v : V) = x) ∨ ((u : V) = x ∧ (v : V) = s) ∨
        ((u : V) = s ∧ (v : V) = y) ∨ ((u : V) = y ∧ (v : V) = s) := by
  rw [replaceTriangle_adj]
  have := h.x_ne_s
  have := h.y_ne_s
  constructor
  · rintro ((huv | ⟨huv | huv, -⟩) | ⟨huv | huv, -⟩) <;> tauto
  · rintro (huv | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact Or.inl (Or.inl huv)
    · exact Or.inl (Or.inr ⟨Or.inl ⟨hu, hv⟩, by rw [hu, hv]; tauto⟩)
    · exact Or.inl (Or.inr ⟨Or.inr ⟨hu, hv⟩, by rw [hu, hv]; tauto⟩)
    · exact Or.inr ⟨Or.inl ⟨hu, hv⟩, by rw [hu, hv]; tauto⟩
    · exact Or.inr ⟨Or.inr ⟨hu, hv⟩, by rw [hu, hv]; tauto⟩

section Finite

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

lemma neighborFinset_s : G.neighborFinset s = {a, b} := by
  ext w
  simp only [mem_neighborFinset, mem_insert, mem_singleton]
  exact ⟨fun hw ↦ h.eq_of_adj_s hw, by rintro (rfl | rfl); exacts [h.adj_sa, h.adj_sb]⟩

lemma neighborFinset_a : G.neighborFinset a = {s, b, x} := by
  ext w
  simp only [mem_neighborFinset, mem_insert, mem_singleton]
  exact ⟨fun hw ↦ h.eq_of_adj_a hw,
    by rintro (rfl | rfl | rfl); exacts [h.adj_sa.symm, h.adj_ab, h.adj_ax]⟩

lemma neighborFinset_b : G.neighborFinset b = {s, a, y} := by
  ext w
  simp only [mem_neighborFinset, mem_insert, mem_singleton]
  exact ⟨fun hw ↦ h.eq_of_adj_b hw,
    by rintro (rfl | rfl | rfl); exacts [h.adj_sb.symm, h.adj_ab.symm, h.adj_by]⟩

omit [DecidableEq V] in
lemma degree_s : G.degree s = 2 := by
  classical
  rw [← card_neighborFinset_eq_degree, h.neighborFinset_s, card_pair h.a_ne_b]

omit [DecidableEq V] in
lemma degree_a : G.degree a = 3 := by
  classical
  rw [← card_neighborFinset_eq_degree, h.neighborFinset_a, card_insert_of_notMem,
    card_pair h.x_ne_b.symm]
  simp [h.s_ne_b, h.x_ne_s.symm]

omit [DecidableEq V] in
lemma degree_b : G.degree b = 3 := by
  classical
  rw [← card_neighborFinset_eq_degree, h.neighborFinset_b, card_insert_of_notMem,
    card_pair h.y_ne_a.symm]
  simp [h.s_ne_a, h.y_ne_s.symm]

omit [DecidableRel G.Adj] in
lemma card_vertices : Fintype.card {v // v ≠ a ∧ v ≠ b} + 2 = Fintype.card V :=
  card_subtype_ne_and_ne_add_two h.a_ne_b

/-- Triangle replacement does not change the degree of any remaining vertex. -/
theorem degree_replaceTriangle (v : {v // v ≠ a ∧ v ≠ b}) :
    (replaceTriangle G s a b x y).degree v = G.degree v := by
  rw [degree_eq_card_filter_of_adj_iff (replaceTriangle G s a b x y)
      (G ⊔ edge s x ⊔ edge s y) fun _ _ ↦ Iff.rfl, ← card_neighborFinset_eq_degree]
  obtain ⟨v, hva, hvb⟩ := v
  have hsa := h.adj_sa
  have hsb := h.adj_sb
  have hab := h.adj_ab
  have hax := h.adj_ax
  have hby := h.adj_by
  have hs := h.eq_of_adj_s
  have ha := h.eq_of_adj_a
  have hb := h.eq_of_adj_b
  have hxy := h.x_ne_y
  have hxs := h.x_ne_s
  have hxb := h.x_ne_b
  have hys := h.y_ne_s
  have hya := h.y_ne_a
  dsimp only
  by_cases hvs : v = s
  · subst hvs
    have : ((G ⊔ edge v x ⊔ edge v y).neighborFinset v).filter (fun w ↦ w ≠ a ∧ w ≠ b) =
        {x, y} := by
      ext w
      simp only [mem_filter, mem_neighborFinset, sup_adj, edge_adj, mem_insert, mem_singleton]
      grind [G.adj_symm, SimpleGraph.irrefl]
    rw [this, h.neighborFinset_s, card_pair hxy, card_pair h.a_ne_b]
  by_cases hvx : v = x
  · subst hvx
    have : ((G ⊔ edge s v ⊔ edge s y).neighborFinset v).filter (fun w ↦ w ≠ a ∧ w ≠ b) =
        insert s ((G.neighborFinset v).erase a) := by
      ext w
      simp only [mem_filter, mem_neighborFinset, sup_adj, edge_adj, mem_insert, mem_erase]
      grind [G.adj_symm, SimpleGraph.irrefl]
    rw [this, card_insert_erase (by simpa using fun h' ↦ hxs (hs h'.symm |>.elim
      (fun h'' ↦ absurd h'' hva) fun h'' ↦ absurd h'' hvb)) (by simpa using hax.symm)]
  by_cases hvy : v = y
  · subst hvy
    have : ((G ⊔ edge s x ⊔ edge s v).neighborFinset v).filter (fun w ↦ w ≠ a ∧ w ≠ b) =
        insert s ((G.neighborFinset v).erase b) := by
      ext w
      simp only [mem_filter, mem_neighborFinset, sup_adj, edge_adj, mem_insert, mem_erase]
      grind [G.adj_symm, SimpleGraph.irrefl]
    rw [this, card_insert_erase (by simpa using fun h' ↦ hys (hs h'.symm |>.elim
      (fun h'' ↦ absurd h'' hva) fun h'' ↦ absurd h'' hvb)) (by simpa using hby.symm)]
  · congr 1
    ext w
    simp only [mem_filter, mem_neighborFinset, sup_adj, edge_adj]
    grind [G.adj_symm, SimpleGraph.irrefl]

theorem is23Graph_replaceTriangle (hG : Is23Graph G) : Is23Graph (replaceTriangle G s a b x y) :=
  is23Graph_of_degree_eq h.degree_replaceTriangle hG

lemma mem_terminals_replaceTriangle_iff (v : {v // v ≠ a ∧ v ≠ b}) :
    v ∈ terminals (replaceTriangle G s a b x y) ↔ (v : V) ∈ terminals G :=
  mem_terminals_iff_of_degree_eq h.degree_replaceTriangle v

/-- Triangle replacement keeps the number of terminals. -/
theorem card_terminalFinset_replaceTriangle :
    #(terminalFinset (replaceTriangle G s a b x y)) = #(terminalFinset G) := by
  rw [card_terminalFinset_of_degree_eq h.degree_replaceTriangle, filter_true_of_mem]
  intro v hv
  simp only [terminalFinset, mem_filter, mem_univ, true_and] at hv
  refine ⟨?_, ?_⟩ <;> rintro rfl
  · rw [h.degree_a] at hv
    exact absurd hv (by decide)
  · rw [h.degree_b] at hv
    exact absurd hv (by decide)

theorem ncard_terminals_replaceTriangle :
    (terminals (replaceTriangle G s a b x y)).ncard = (terminals G).ncard := by
  rw [ncard_terminals, ncard_terminals, h.card_terminalFinset_replaceTriangle]

/-- Triangle replacement removes exactly three edges. -/
theorem card_edgeFinset_replaceTriangle :
    #(replaceTriangle G s a b x y).edgeFinset + 3 = #G.edgeFinset := by
  have h1 := two_mul_card_edgeFinset_of_degree_eq h.degree_replaceTriangle
  rw [filter_ne_and_ne_eq] at h1
  have h2 := sum_erase_add (univ.erase a) (fun v ↦ G.degree v)
    (mem_erase.2 ⟨h.a_ne_b.symm, mem_univ b⟩)
  have h3 := sum_erase_add univ (fun v ↦ G.degree v) (mem_univ a)
  have h4 := G.sum_degrees_eq_twice_card_edges
  rw [h.degree_b] at h2
  rw [h.degree_a] at h3
  omega

/-- Triangle replacement lowers the cyclomatic number by one. -/
theorem cyclomaticNumber_replaceTriangle :
    cyclomaticNumber (replaceTriangle G s a b x y) + 1 = cyclomaticNumber G := by
  have h1 := h.card_edgeFinset_replaceTriangle
  have h2 := h.card_vertices
  unfold cyclomaticNumber
  omega

end Finite

/-- The retraction `V → {v // v ≠ a ∧ v ≠ b}` sending `a` and `b` to `s` is edge-collapsing
from `G` to the reduced graph, also after deleting edge sets `D` and `D'`, provided old edges
outside `D` stay outside `D'`, the new edge `sx` is outside `D'` when `ax ∉ D`, and the new
edge `sy` is outside `D'` when `by ∉ D`. -/
lemma isCollapseMap_deleteEdges [DecidableEq V]
    {D : Set (Sym2 V)} {D' : Set (Sym2 {v // v ≠ a ∧ v ≠ b})}
    (hold : ∀ u v : {v // v ≠ a ∧ v ≠ b}, G.Adj u v → s((u : V), v) ∉ D → s(u, v) ∉ D')
    (hx : ∀ u v : {v // v ≠ a ∧ v ≠ b}, (u : V) = s → (v : V) = x → s(a, x) ∉ D →
      s(u, v) ∉ D')
    (hy : ∀ u v : {v // v ≠ a ∧ v ≠ b}, (u : V) = s → (v : V) = y → s(b, y) ∉ D →
      s(u, v) ∉ D') :
    IsCollapseMap (G.deleteEdges D) ((replaceTriangle G s a b x y).deleteEdges D')
      (subtypeRetract h.sVert) := by
  set f := subtypeRetract h.sVert with hf
  have hfa : f a = h.sVert := subtypeRetract_of_neg h.sVert fun h' ↦ h'.1 rfl
  have hfb : f b = h.sVert := subtypeRetract_of_neg h.sVert fun h' ↦ h'.2 rfl
  have hfs : f s = h.sVert := subtypeRetract_of_pos h.sVert h.s_mem
  have hfx : f x = ⟨x, h.x_mem⟩ := subtypeRetract_of_pos h.sVert h.x_mem
  have hfy : f y = ⟨y, h.y_mem⟩ := subtypeRetract_of_pos h.sVert h.y_mem
  have key : ∀ p q, ¬(p ≠ a ∧ p ≠ b) → G.Adj p q → s(p, q) ∉ D →
      f p = f q ∨ ((replaceTriangle G s a b x y).Adj (f p) (f q) ∧ s(f p, f q) ∉ D') := by
    intro p q hp hpq hD
    have hp' : p = a ∨ p = b := by tauto
    rcases hp' with rfl | rfl
    · rcases h.eq_of_adj_a hpq with rfl | rfl | rfl
      · exact Or.inl (hfa.trans hfs.symm)
      · exact Or.inl (hfa.trans hfb.symm)
      · rw [hfa, hfx]
        exact Or.inr ⟨h.replaceTriangle_adj_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
          hx _ _ rfl rfl hD⟩
    · rcases h.eq_of_adj_b hpq with rfl | rfl | rfl
      · exact Or.inl (hfb.trans hfs.symm)
      · exact Or.inl (hfb.trans hfa.symm)
      · rw [hfb, hfy]
        exact Or.inr ⟨h.replaceTriangle_adj_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
          hy _ _ rfl rfl hD⟩
  refine IsCollapseMap.deleteEdges fun p q hpq hD ↦ ?_
  by_cases hp : p ≠ a ∧ p ≠ b
  · by_cases hq : q ≠ a ∧ q ≠ b
    · rw [hf, subtypeRetract_of_pos h.sVert hp, subtypeRetract_of_pos h.sVert hq]
      exact Or.inr ⟨h.replaceTriangle_adj_iff.2 (Or.inl hpq), hold ⟨p, hp⟩ ⟨q, hq⟩ hpq hD⟩
    · rw [Sym2.eq_swap] at hD
      rcases key q p hq hpq.symm hD with heq | ⟨hadj, hD'⟩
      · exact Or.inl heq.symm
      · exact Or.inr ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩
  · exact key p q hp hpq hD

/-- Triangle replacement preserves connectivity. -/
theorem connected_replaceTriangle (hG : G.Connected) :
    (replaceTriangle G s a b x y).Connected := by
  classical
  have hf := h.isCollapseMap_deleteEdges (D := ∅) (D' := ∅)
    (fun _ _ _ _ ↦ Set.notMem_empty _) (fun _ _ _ _ _ ↦ Set.notMem_empty _)
    (fun _ _ _ _ _ ↦ Set.notMem_empty _)
  rw [deleteEdges_empty, deleteEdges_empty] at hf
  exact hf.connected (subtypeRetract_surjective _) hG

/-- An old edge of the reduced graph is not a bridge, since it is not a bridge of `G`. -/
lemma not_isBridge_old {u v : {v // v ≠ a ∧ v ≠ b}} (huv : G.Adj u v)
    (hnb : ¬G.IsBridge s((u : V), v)) : ¬(replaceTriangle G s a b x y).IsBridge s(u, v) := by
  classical
  rw [isBridge_iff, not_not] at hnb
  have hsx : ∀ p q : {v // v ≠ a ∧ v ≠ b}, (p : V) = s → (q : V) = x → s(p, q) ≠ s(u, v) := by
    intro p q hp hq hmem
    rw [Sym2.eq_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff, hp,
      hq] at hmem
    rcases hmem with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rcases h.eq_of_adj_s (hu ▸ hv ▸ huv) with h' | h'
      exacts [h.x_ne_a h', h.x_ne_b h']
    · rcases h.eq_of_adj_s (hu ▸ hv ▸ huv).symm with h' | h'
      exacts [h.x_ne_a h', h.x_ne_b h']
  have hsy : ∀ p q : {v // v ≠ a ∧ v ≠ b}, (p : V) = s → (q : V) = y → s(p, q) ≠ s(u, v) := by
    intro p q hp hq hmem
    rw [Sym2.eq_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff, hp,
      hq] at hmem
    rcases hmem with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rcases h.eq_of_adj_s (hu ▸ hv ▸ huv) with h' | h'
      exacts [h.y_ne_a h', h.y_ne_b h']
    · rcases h.eq_of_adj_s (hu ▸ hv ▸ huv).symm with h' | h'
      exacts [h.y_ne_a h', h.y_ne_b h']
  refine IsCollapseMap.not_isBridge (h.isCollapseMap_deleteEdges ?_ ?_ ?_)
    (subtypeRetract_coe _ u) (subtypeRetract_coe _ v) hnb
  · intro p q _ hD hmem
    rw [Set.mem_singleton_iff] at hD hmem
    exact hD (by simpa using congrArg (Sym2.map Subtype.val) hmem)
  · intro p q hp hq _ hmem
    exact hsx p q hp hq (Set.mem_singleton_iff.1 hmem)
  · intro p q hp hq _ hmem
    exact hsy p q hp hq (Set.mem_singleton_iff.1 hmem)

/-- The new edge `sx` is not a bridge, since `ax` is not a bridge of `G`. -/
lemma not_isBridge_sx (hax : ¬G.IsBridge s(a, x)) {u v : {v // v ≠ a ∧ v ≠ b}}
    (hu : (u : V) = s) (hv : (v : V) = x) : ¬(replaceTriangle G s a b x y).IsBridge s(u, v) := by
  classical
  rw [isBridge_iff, not_not] at hax
  have hfu : subtypeRetract h.sVert a = u :=
    (subtypeRetract_of_neg h.sVert fun h' ↦ h'.1 rfl).trans (Subtype.ext hu.symm)
  have hfv : subtypeRetract h.sVert x = v :=
    (subtypeRetract_of_pos h.sVert h.x_mem).trans (Subtype.ext hv.symm)
  refine IsCollapseMap.not_isBridge (h.isCollapseMap_deleteEdges ?_ ?_ ?_) hfu hfv hax
  · intro p q hpq _ hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff,
      Subtype.ext_iff, hu, hv] at hmem
    rcases hmem with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rcases h.eq_of_adj_s (hp ▸ hq ▸ hpq) with h' | h'
      exacts [h.x_ne_a h', h.x_ne_b h']
    · rcases h.eq_of_adj_s (hp ▸ hq ▸ hpq).symm with h' | h'
      exacts [h.x_ne_a h', h.x_ne_b h']
  · intro _ _ _ _ hD
    exact absurd rfl hD
  · intro p q hp hq _ hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff,
      Subtype.ext_iff, hu, hv, hp, hq] at hmem
    rcases hmem with ⟨-, h'⟩ | ⟨h', -⟩
    exacts [h.x_ne_y h'.symm, h.x_ne_s h'.symm]

/-- The new edge `sy` is not a bridge, since `by` is not a bridge of `G`. -/
lemma not_isBridge_sy (hby : ¬G.IsBridge s(b, y)) {u v : {v // v ≠ a ∧ v ≠ b}}
    (hu : (u : V) = s) (hv : (v : V) = y) : ¬(replaceTriangle G s a b x y).IsBridge s(u, v) := by
  classical
  rw [isBridge_iff, not_not] at hby
  have hfu : subtypeRetract h.sVert b = u :=
    (subtypeRetract_of_neg h.sVert fun h' ↦ h'.2 rfl).trans (Subtype.ext hu.symm)
  have hfv : subtypeRetract h.sVert y = v :=
    (subtypeRetract_of_pos h.sVert h.y_mem).trans (Subtype.ext hv.symm)
  refine IsCollapseMap.not_isBridge (h.isCollapseMap_deleteEdges ?_ ?_ ?_) hfu hfv hby
  · intro p q hpq _ hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff,
      Subtype.ext_iff, hu, hv] at hmem
    rcases hmem with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rcases h.eq_of_adj_s (hp ▸ hq ▸ hpq) with h' | h'
      exacts [h.y_ne_a h', h.y_ne_b h']
    · rcases h.eq_of_adj_s (hp ▸ hq ▸ hpq).symm with h' | h'
      exacts [h.y_ne_a h', h.y_ne_b h']
  · intro p q hp hq _ hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff,
      Subtype.ext_iff, hu, hv, hp, hq] at hmem
    rcases hmem with ⟨-, h'⟩ | ⟨h', -⟩
    exacts [h.x_ne_y h', h.y_ne_s h'.symm]
  · intro _ _ _ _ hD
    exact absurd rfl hD

/-- Triangle replacement preserves bridgelessness. -/
theorem isBridgeless_replaceTriangle [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsBridgeless G) : IsBridgeless (replaceTriangle G s a b x y) := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, h.replaceTriangle_adj_iff] at he
    rcases he with huv | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact h.not_isBridge_old huv (hG huv)
    · exact h.not_isBridge_sx (hG h.adj_ax) hu hv
    · rw [Sym2.eq_swap]
      exact h.not_isBridge_sx (hG h.adj_ax) hv hu
    · exact h.not_isBridge_sy (hG h.adj_by) hu hv
    · rw [Sym2.eq_swap]
      exact h.not_isBridge_sy (hG h.adj_by) hv hu

/-- Triangle replacement preserves the hypotheses of the terminal-selection theorem. -/
theorem isTerminalSelectionInstance_replaceTriangle [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hG : IsTerminalSelectionInstance G) :
    IsTerminalSelectionInstance (replaceTriangle G s a b x y) :=
  ⟨h.connected_replaceTriangle hG.1, h.isBridgeless_replaceTriangle hG.2.1,
    h.is23Graph_replaceTriangle hG.2.2⟩

end IsReplaceableTriangle

end ThreeDecomposition

/-!
## Local configurations of Lemma 3.4(a) and (b)

Proves the `x ≠ y` arguments of Lemma 3.4(a) and (b) for a connected bridgeless `{2,3}`-graph,
and derives `isSuppressible_of_adj_terminals` and `isReplaceableTriangle_of`.
-/

namespace ThreeDecomposition

open SimpleGraph Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

section Neighbors

/-- A set of neighbours of `v` with at least `G.degree v` elements is the whole
neighbourhood. -/
lemma neighborFinset_eq_of_subset {v : V} {S : Finset V} (hS : S ⊆ G.neighborFinset v)
    (hcard : G.degree v ≤ #S) : G.neighborFinset v = S :=
  (eq_of_subset_of_card_le hS (by rwa [card_neighborFinset_eq_degree])).symm

/-- A vertex has a neighbour outside every set with fewer elements than its degree. -/
lemma exists_adj_notMem_of_card_lt {v : V} (S : Finset V) (h : #S < G.degree v) :
    ∃ w, G.Adj v w ∧ w ∉ S := by
  rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨w, hw, hwS⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨w, (mem_neighborFinset _ _ _).1 hw, hwS⟩

lemma eq_or_eq_of_degree_eq_two {v p q w : V} (hv : G.degree v = 2) (hp : G.Adj v p)
    (hq : G.Adj v q) (hpq : p ≠ q) (hw : G.Adj v w) : w = p ∨ w = q := by
  classical
  have hN : G.neighborFinset v = {p, q} := by
    refine neighborFinset_eq_of_subset (fun z hz ↦ ?_) (by rw [hv, card_pair hpq])
    rcases mem_insert.1 hz with rfl | hz
    · simpa using hp
    · rw [mem_singleton.1 hz]
      simpa using hq
  have hw' : w ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).2 hw
  simpa [hN] using hw'

/-- A vertex of degree two has exactly two neighbours. -/
lemma exists_neighbors_of_degree_eq_two {v : V} (hv : G.degree v = 2) :
    ∃ p q, p ≠ q ∧ G.Adj v p ∧ G.Adj v q ∧ ∀ ⦃w⦄, G.Adj v w → w = p ∨ w = q := by
  classical
  rw [← card_neighborFinset_eq_degree, card_eq_two] at hv
  obtain ⟨p, q, hpq, hN⟩ := hv
  have hmem : ∀ w, G.Adj v w ↔ w = p ∨ w = q := fun w ↦ by
    rw [← mem_neighborFinset, hN, mem_insert, mem_singleton]
  exact ⟨p, q, hpq, (hmem p).2 (Or.inl rfl), (hmem q).2 (Or.inr rfl), fun w hw ↦ (hmem w).1 hw⟩

lemma eq_or_eq_or_eq_of_degree_le_three {v p q r w : V} (hv : G.degree v ≤ 3)
    (hp : G.Adj v p) (hq : G.Adj v q) (hr : G.Adj v r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hw : G.Adj v w) : w = p ∨ w = q ∨ w = r := by
  classical
  have hN : G.neighborFinset v = {p, q, r} := by
    refine neighborFinset_eq_of_subset (fun z hz ↦ ?_) ?_
    · simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simpa
    · rw [card_insert_of_notMem (by simp [hpq, hpr]), card_pair hqr]
      exact hv
  have hw' : w ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).2 hw
  simpa [hN] using hw'

lemma degree_eq_three_of_adj (h23 : Is23Graph G) {v p q r : V} (hp : G.Adj v p)
    (hq : G.Adj v q) (hr : G.Adj v r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    G.degree v = 3 := by
  classical
  have hsub : ({p, q, r} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simpa
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hpq, hpr]), card_pair hqr,
    card_neighborFinset_eq_degree] at hcard
  rcases h23 v with h | h <;> omega

end Neighbors

section Configurations

/-- **Reduction 1, `x = y`.** In a connected bridgeless `{2,3}`-graph, if two adjacent
terminals `u, v` have a common neighbour `x`, then `G` is the triangle on `{u, v, x}`: `x` is a
terminal too and these are all the vertices. -/
theorem eq_triangle_of_adj_terminals [DecidableEq V] (hconn : G.Connected)
    (hbr : IsBridgeless G) (h23 : Is23Graph G) {u v x : V} (huv : G.Adj u v)
    (hux : G.Adj u x) (hvx : G.Adj v x) (hu : G.degree u = 2) (hv : G.degree v = 2) :
    G.degree x = 2 ∧ (univ : Finset V) = {u, v, x} := by
  have hNu : ∀ ⦃w⦄, G.Adj u w → w = v ∨ w = x :=
    fun _ ↦ eq_or_eq_of_degree_eq_two hu huv hux hvx.ne
  have hNv : ∀ ⦃w⦄, G.Adj v w → w = u ∨ w = x :=
    fun _ ↦ eq_or_eq_of_degree_eq_two hv huv.symm hvx hux.ne
  have hx2 : G.degree x = 2 := by
    rcases h23 x with h2 | h3
    · exact h2
    exfalso
    obtain ⟨z, hxz, hz⟩ := exists_adj_notMem_of_card_lt {u, v}
      (by rw [h3]; exact (card_le_two).trans_lt (by norm_num))
    simp only [mem_insert, mem_singleton, not_or] at hz
    have hNx : ∀ ⦃w⦄, G.Adj x w → w = u ∨ w = v ∨ w = z := fun _ ↦
      eq_or_eq_or_eq_of_degree_le_three h3.le hux.symm hvx.symm hxz huv.ne
        (Ne.symm hz.1) (Ne.symm hz.2)
    refine hbr hxz (isBridge_of_closed (S := {u, v, x}) (fun p q hpq hne hp ↦ ?_)
      (by simp) ?_)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl | rfl
      · rcases hNu hpq with rfl | rfl <;> simp
      · rcases hNv hpq with rfl | rfl <;> simp
      · rcases hNx hpq with rfl | rfl | rfl
        · simp
        · simp
        · exact absurd rfl hne
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hz.1, hz.2, hxz.ne'⟩
  have hNx : ∀ ⦃w⦄, G.Adj x w → w = u ∨ w = v :=
    fun _ ↦ eq_or_eq_of_degree_eq_two hx2 hux.symm hvx.symm huv.ne
  refine ⟨hx2, Eq.symm (eq_univ_of_forall fun w ↦ ?_)⟩
  have hw := mem_of_reachable_of_closed (S := {u, v, x}) (fun p q hpq hp ↦ ?_) (by simp)
    (hconn.preconnected u w)
  · simpa using hw
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | rfl | rfl
    · rcases hNu hpq with rfl | rfl <;> simp
    · rcases hNv hpq with rfl | rfl <;> simp
    · rcases hNx hpq with rfl | rfl <;> simp

theorem card_eq_three_of_adj_terminals (hconn : G.Connected) (hbr : IsBridgeless G)
    (h23 : Is23Graph G) {u v x : V} (huv : G.Adj u v) (hux : G.Adj u x) (hvx : G.Adj v x)
    (hu : G.degree u = 2) (hv : G.degree v = 2) : Fintype.card V = 3 := by
  classical
  rw [← card_univ, (eq_triangle_of_adj_terminals hconn hbr h23 huv hux hvx hu hv).2,
    card_insert_of_notMem (by simp [huv.ne, hux.ne]), card_pair hvx.ne]

/-- **Reduction 1, `x ≠ y`.** Unless `G` is the triangle, the other neighbours of two adjacent
terminals are distinct. -/
theorem ne_of_adj_terminals (hconn : G.Connected) (hbr : IsBridgeless G) (h23 : Is23Graph G)
    (hcard : Fintype.card V ≠ 3) {u v x y : V} (huv : G.Adj u v) (hu : G.degree u = 2)
    (hv : G.degree v = 2) (hux : G.Adj u x) (hvy : G.Adj v y) : x ≠ y := by
  rintro rfl
  exact hcard (card_eq_three_of_adj_terminals hconn hbr h23 huv hux hvy hu hv)

/-- A terminal whose two neighbours are distinct and non-adjacent can be suppressed. -/
theorem IsSuppressible.of_degree_eq_two {s a b : V} (hs : G.degree s = 2) (hsa : G.Adj s a)
    (hsb : G.Adj s b) (hab : a ≠ b) (hnadj : ¬G.Adj a b) : IsSuppressible G s a b :=
  ⟨hsa, hsb, hab, hnadj, fun _ hw ↦ eq_or_eq_of_degree_eq_two hs hsa hsb hab hw⟩

/-- Reduction 1 as a suppression: if `u, v` are adjacent terminals whose other neighbours `x`
(of `u`) and `y` (of `v`) are distinct, then `v` can be suppressed; the suppressed graph is the
contraction of `uv`. -/
theorem isSuppressible_of_adj_terminals {u v x y : V} (huv : G.Adj u v)
    (hu : G.degree u = 2) (hv : G.degree v = 2) (hux : G.Adj u x) (hxv : x ≠ v)
    (hvy : G.Adj v y) (hyu : y ≠ u) (hxy : x ≠ y) : IsSuppressible G v u y where
  adj_left := huv.symm
  adj_right := hvy
  ne := hyu.symm
  not_adj huy := by
    rcases eq_or_eq_of_degree_eq_two hu huv hux hxv.symm huy with h | h
    exacts [hvy.ne' h, hxy h.symm]
  eq_or_eq_of_adj _ hw := eq_or_eq_of_degree_eq_two hv huv.symm hvy hyu.symm hw

/-- **Reduction 2, `x = y`.** In a connected bridgeless `{2,3}`-graph, if a terminal `s` lies on
a triangle `sab` and `a` and `b` have a common neighbour `x ≠ s`, then `G` has exactly four
vertices and exactly two terminals. -/
theorem card_eq_four_of_triangle_common_neighbor (hconn : G.Connected) (hbr : IsBridgeless G)
    (h23 : Is23Graph G) {s a b x : V} (hs : G.degree s = 2) (hsa : G.Adj s a)
    (hsb : G.Adj s b) (hab : G.Adj a b) (hax : G.Adj a x) (hbx : G.Adj b x) (hxs : x ≠ s) :
    Fintype.card V = 4 ∧ #(terminalFinset G) = 2 := by
  classical
  have hxa : x ≠ a := hax.ne'
  have hxb : x ≠ b := hbx.ne'
  have hNs : ∀ ⦃w⦄, G.Adj s w → w = a ∨ w = b :=
    fun _ ↦ eq_or_eq_of_degree_eq_two hs hsa hsb hab.ne
  have hNa : ∀ ⦃w⦄, G.Adj a w → w = s ∨ w = b ∨ w = x := fun _ ↦
    eq_or_eq_or_eq_of_degree_le_three (by rcases h23 a with h | h <;> omega) hsa.symm hab hax
      hsb.ne hxs.symm hxb.symm
  have hNb : ∀ ⦃w⦄, G.Adj b w → w = s ∨ w = a ∨ w = x := fun _ ↦
    eq_or_eq_or_eq_of_degree_le_three (by rcases h23 b with h | h <;> omega) hsb.symm hab.symm
      hbx hsa.ne hxs.symm hxa.symm
  have ha3 : G.degree a = 3 :=
    degree_eq_three_of_adj h23 hsa.symm hab hax hsb.ne hxs.symm hxb.symm
  have hb3 : G.degree b = 3 :=
    degree_eq_three_of_adj h23 hsb.symm hab.symm hbx hsa.ne hxs.symm hxa.symm
  have hx2 : G.degree x = 2 := by
    rcases h23 x with h2 | h3
    · exact h2
    exfalso
    obtain ⟨z, hxz, hz⟩ := exists_adj_notMem_of_card_lt {a, b}
      (by rw [h3]; exact (card_le_two).trans_lt (by norm_num))
    simp only [mem_insert, mem_singleton, not_or] at hz
    have hzs : z ≠ s := by
      rintro rfl
      rcases hNs hxz.symm with h | h
      exacts [hxa h, hxb h]
    have hNx : ∀ ⦃w⦄, G.Adj x w → w = a ∨ w = b ∨ w = z := fun _ ↦
      eq_or_eq_or_eq_of_degree_le_three h3.le hax.symm hbx.symm hxz hab.ne
        (Ne.symm hz.1) (Ne.symm hz.2)
    refine hbr hxz (isBridge_of_closed (S := {s, a, b, x}) (fun p q hpq hne hp ↦ ?_)
      (by simp) ?_)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl
      · rcases hNs hpq with rfl | rfl <;> simp
      · rcases hNa hpq with rfl | rfl | rfl <;> simp
      · rcases hNb hpq with rfl | rfl | rfl <;> simp
      · rcases hNx hpq with rfl | rfl | rfl
        · simp
        · simp
        · exact absurd rfl hne
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hzs, hz.1, hz.2, hxz.ne'⟩
  have hNx : ∀ ⦃w⦄, G.Adj x w → w = a ∨ w = b :=
    fun _ ↦ eq_or_eq_of_degree_eq_two hx2 hax.symm hbx.symm hab.ne
  have huniv : (univ : Finset V) = {s, a, b, x} := by
    refine Eq.symm (eq_univ_of_forall fun w ↦ ?_)
    have hw := mem_of_reachable_of_closed (S := {s, a, b, x}) (fun p q hpq hp ↦ ?_) (by simp)
      (hconn.preconnected s w)
    · simpa using hw
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl
      · rcases hNs hpq with rfl | rfl <;> simp
      · rcases hNa hpq with rfl | rfl | rfl <;> simp
      · rcases hNb hpq with rfl | rfl | rfl <;> simp
      · rcases hNx hpq with rfl | rfl <;> simp
  refine ⟨?_, ?_⟩
  · rw [← card_univ, huniv, card_insert_of_notMem (by simp [hsa.ne, hsb.ne, hxs.symm]),
      card_insert_of_notMem (by simp [hab.ne, hxa.symm]), card_pair hxb.symm]
  · have hT : terminalFinset G = {s, x} := by
      ext w
      have hw : w ∈ (univ : Finset V) := mem_univ w
      rw [huniv] at hw
      simp only [mem_insert, mem_singleton] at hw
      simp only [terminalFinset, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rcases hw with rfl | rfl | rfl | rfl
      · simp [hs]
      · simp [ha3, hsa.ne', hxa.symm]
      · simp [hb3, hsb.ne', hxb.symm]
      · simp [hx2]
    rw [hT, card_pair hxs.symm]

/-- **Reduction 2, `x ≠ y`.** If `G` has at least three terminals, then the third neighbours
of the two other vertices of a triangle through a terminal are distinct. -/
theorem ne_of_triangle (hconn : G.Connected) (hbr : IsBridgeless G) (h23 : Is23Graph G)
    (hk : 3 ≤ #(terminalFinset G)) {s a b x y : V} (hs : G.degree s = 2) (hsa : G.Adj s a)
    (hsb : G.Adj s b) (hab : G.Adj a b) (hax : G.Adj a x) (hby : G.Adj b y) (hxs : x ≠ s) :
    x ≠ y := by
  rintro rfl
  have := (card_eq_four_of_triangle_common_neighbor hconn hbr h23 hs hsa hsb hab hax hby hxs).2
  omega

/-- The hypotheses of triangle replacement, from a terminal `s` on a triangle `sab` whose
third neighbours `x` of `a` and `y` of `b` are distinct. -/
theorem isReplaceableTriangle_of (h23 : Is23Graph G) {s a b x y : V} (hs : G.degree s = 2)
    (hsa : G.Adj s a) (hsb : G.Adj s b) (hab : G.Adj a b) (hax : G.Adj a x) (hxs : x ≠ s)
    (hxb : x ≠ b) (hby : G.Adj b y) (hys : y ≠ s) (hya : y ≠ a) (hxy : x ≠ y) :
    IsReplaceableTriangle G s a b x y where
  adj_sa := hsa
  adj_sb := hsb
  adj_ab := hab
  adj_ax := hax
  adj_by := hby
  eq_of_adj_s _ hw := eq_or_eq_of_degree_eq_two hs hsa hsb hab.ne hw
  eq_of_adj_a _ hw := eq_or_eq_or_eq_of_degree_le_three (by rcases h23 a with h | h <;> omega)
    hsa.symm hab hax hsb.ne hxs.symm hxb.symm hw
  eq_of_adj_b _ hw := eq_or_eq_or_eq_of_degree_le_three (by rcases h23 b with h | h <;> omega)
    hsb.symm hab.symm hby hsa.ne hys.symm hya.symm hw
  x_ne_y := hxy
  x_ne_s := hxs
  x_ne_b := hxb
  y_ne_s := hys
  y_ne_a := hya

end Configurations

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/Induction.lean
section

/-!
# Induction assembly for Theorem 1.3

This module states the three lifting interfaces (`AdjacentTerminalLift`, `TriangleLift`,
`RestorationLift`) and derives Theorem 1.3 (`terminalSelectionTheorem_of_lifts`) from them by
strong induction on the number `k` of terminals and, for fixed `k`, on the number of vertices.

## Lifting interfaces
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

/-- Reduction 1: `u` and `v` are adjacent terminals, and `v` (with neighbours `u` and `y`) is
suppressed, which is the paper's contraction of the edge `uv`. -/
def AdjacentTerminalLift : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v y : V),
    Is23Graph G → IsSuppressible G v u y → G.degree u = 2 →
    TerminalSelectionStatement (suppress G v u y) (terminals (suppress G v u y)) →
    TerminalSelectionStatement G (terminals G)

/-- Reduction 2: the triangle `s a b` at the terminal `s` is replaced by `s` joined to the
outer neighbours `x` of `a` and `y` of `b`. -/
def TriangleLift : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s a b x y : V),
    Is23Graph G → IsReplaceableTriangle G s a b x y →
    TerminalSelectionStatement (replaceTriangle G s a b x y)
      (terminals (replaceTriangle G s a b x y)) →
    TerminalSelectionStatement G (terminals G)

/-- The inductive step: the terminal `s` with cubic, non-adjacent neighbours `a`, `b` is
suppressed; `N` is a comparison matching exposing only terminals and covering `s`. -/
def RestorationLift : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s a b : V) (N : G.Subgraph),
    Is23Graph G → IsSuppressible G s a b → G.degree a = 3 → G.degree b = 3 →
    N.IsMatching → (∀ x, x ∉ N.verts → x ∈ terminals G) → s ∈ N.verts →
    TerminalSelectionStatement (suppress G s a b) (terminals (suppress G s a b)) →
    TerminalSelectionStatement G (terminals G)

end ThreeDecomposition

/-!
## Strong induction for Theorem 1.3

* `k = 2`: a perfect matching (the base case) solves the problem.
* `k ≥ 3` and two terminals `u, v` are adjacent: if their other neighbours coincide, `G` is a
  triangle, solved directly by one edge (`terminalSelectionStatement_of_triangle`); otherwise
  `v` is suppressed, which lowers `k` by one (`AdjacentTerminalLift`).
* `k ≥ 3`, the terminals are independent, and the neighbours of some terminal are adjacent:
  the triangle is replaced, which keeps `k` and removes two vertices (`TriangleLift`).
* Otherwise, the comparison matching covers some terminal `s`, whose neighbours have degree
  three and are non-adjacent; `s` is suppressed, which lowers `k` by one (`RestorationLift`).
-/

namespace ThreeDecomposition

open SimpleGraph Finset

universe u

section Triangle

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A `{2,3}`-graph that is the triangle `u v x` and has at least three terminals: the single
edge `uv` solves the terminal selection problem, leaving the path `u - x - v`. -/
theorem terminalSelectionStatement_of_triangle (h23 : Is23Graph G) {u v x : V}
    (huv : G.Adj u v) (hux : G.Adj u x) (hvx : G.Adj v x)
    (huniv : (univ : Finset V) = {u, v, x}) (hk : 3 ≤ (terminals G).ncard) :
    TerminalSelectionStatement G (terminals G) := by
  set M := G.subgraphOfAdj huv
  have hM : M.IsMatching := Subgraph.IsMatching.subgraphOfAdj huv
  have hcard : Fintype.card V = 3 := by
    rw [← card_univ, huniv, card_insert_of_notMem (by simp [huv.ne, hux.ne]), card_pair hvx.ne]
  have hsize : (M.edgeSet.ncard : ℤ) = cyclomaticNumber G := by
    have h := twice_targetMatchingSize G h23
    have hT : #(terminalFinset G) ≤ Fintype.card V := card_le_univ _
    rw [ncard_terminals] at hk
    rw [edgeSet_subgraphOfAdj, Set.ncard_singleton]
    unfold targetMatchingSize at h
    push_cast
    omega
  have hdel : ∀ p q, G.Adj p q → s(p, q) ≠ s(u, v) → (deletedMatching G M).Adj p q := by
    intro p q hpq hne
    rw [deletedMatching, deleteEdges_adj, edgeSet_subgraphOfAdj]
    exact ⟨hpq, hne⟩
  have hx : (deletedMatching G M).Reachable u x :=
    (hdel u x hux (by simp [hvx.ne', huv.ne])).reachable
  have hv : (deletedMatching G M).Reachable u v :=
    hx.trans (hdel x v hvx.symm (by simp [hux.ne', hvx.ne'])).reachable
  refine (terminal_criterion G h23 hM hsize ((deletedMatching G M).connectedComponentMk u)
    fun w _ ↦ ?_).1
  have hw : w ∈ ({u, v, x} : Finset V) := huniv ▸ mem_univ w
  simp only [mem_insert, mem_singleton] at hw
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  rcases hw with rfl | rfl | rfl
  · rfl
  · exact hv.symm
  · exact hx.symm

end Triangle

/-- **Theorem 1.3 from the lifting steps.**  Strong induction on the number of terminals and
then on the number of vertices: the case `k = 2` is the perfect matching of the base case; for
`k ≥ 3`, two adjacent terminals are contracted (or form the whole graph, a triangle), a triangle
at a terminal is replaced, and otherwise a terminal covered by the comparison matching is
suppressed. -/
theorem terminalSelectionTheorem_of_lifts (h1 : AdjacentTerminalLift.{u})
    (h2 : TriangleLift.{u}) (h3 : RestorationLift.{u}) : TerminalSelectionTheorem.{u} := by
  suffices H : ∀ k n : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (terminals G).ncard = k → Fintype.card V = n → G.Connected →
      IsBridgeless G → Is23Graph G → 2 ≤ k → TerminalSelectionStatement G (terminals G) from
    fun V _ _ G _ hconn hbr h23 hk ↦ H _ _ V G rfl rfl hconn hbr h23 hk
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro V _ _ G _ hk hn hconn hbr h23 hk2
  rcases hk2.eq_or_lt with rfl | hk3
  · obtain ⟨M, hM⟩ := exists_isPerfectMatching_of_ncard_terminals_eq_two hconn hbr h23 hk
    exact terminalSelectionStatement_of_isPerfectMatching G h23 hk hM
  by_cases hA : ∃ u v, G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2
  · obtain ⟨u, v, huv, hu, hv⟩ := hA
    obtain ⟨x, hux, hxv⟩ := exists_adj_notMem_of_card_lt (G := G) (v := u) {v}
      (by rw [hu, card_singleton]; norm_num)
    obtain ⟨y, hvy, hyu⟩ := exists_adj_notMem_of_card_lt (G := G) (v := v) {u}
      (by rw [hv, card_singleton]; norm_num)
    rw [mem_singleton] at hxv hyu
    by_cases hxy : x = y
    · subst hxy
      exact terminalSelectionStatement_of_triangle h23 huv hux hvy
        (eq_triangle_of_adj_terminals hconn hbr h23 huv hux hvy hu hv).2 (by omega)
    · have hs := isSuppressible_of_adj_terminals huv hu hv hux hxv hvy hyu hxy
      have hk' := hs.ncard_terminals_suppress
      exact h1 V G u v y h23 hs hu (ihk _ (by omega) _ _ (suppress G v u y) rfl rfl
        (hs.connected_suppress hconn) (hs.isBridgeless_suppress hbr) (hs.is23Graph_suppress h23)
        (by omega))
  push Not at hA
  have hcubic : ∀ s w, G.degree s = 2 → G.Adj s w → G.degree w = 3 := fun s w hs hsw ↦
    (h23 w).resolve_left (hA s w hsw hs)
  by_cases hB : ∃ s a b, G.degree s = 2 ∧ G.Adj s a ∧ G.Adj s b ∧ G.Adj a b
  · obtain ⟨s, a, b, hs, hsa, hsb, hab⟩ := hB
    obtain ⟨x, hax, hx⟩ := exists_adj_notMem_of_card_lt (G := G) (v := a) {s, b}
      (by rw [hcubic s a hs hsa]; exact card_le_two.trans_lt (by norm_num))
    obtain ⟨y, hby, hy⟩ := exists_adj_notMem_of_card_lt (G := G) (v := b) {s, a}
      (by rw [hcubic s b hs hsb]; exact card_le_two.trans_lt (by norm_num))
    simp only [mem_insert, mem_singleton, not_or] at hx hy
    have hxy := ne_of_triangle hconn hbr h23 (by rw [← ncard_terminals]; omega) hs hsa hsb hab
      hax hby hx.1
    have hr := isReplaceableTriangle_of h23 hs hsa hsb hab hax hx.1 hx.2 hby hy.1 hy.2 hxy
    have hcard := hr.card_vertices
    exact h2 V G s a b x y h23 hr (ihn _ (by omega) _ (replaceTriangle G s a b x y)
      (by rw [hr.ncard_terminals_replaceTriangle, hk]) rfl (hr.connected_replaceTriangle hconn)
      (hr.isBridgeless_replaceTriangle hbr) (hr.is23Graph_replaceTriangle h23) (by omega))
  push Not at hB
  obtain ⟨N, hN, hNexp, s, hs, hsN⟩ := exists_comparison_matching hconn hbr h23 (by omega)
  obtain ⟨a, b, hab, hsa, hsb, -⟩ := exists_neighbors_of_degree_eq_two hs
  have hsupp := IsSuppressible.of_degree_eq_two hs hsa hsb hab (hB s a b hs hsa hsb)
  have hk' := hsupp.ncard_terminals_suppress
  exact h3 V G s a b N h23 hsupp (hcubic s a hs hsa) (hcubic s b hs hsb) hN hNexp hsN
    (ihk _ (by omega) _ _ (suppress G s a b) rfl rfl (hsupp.connected_suppress hconn)
      (hsupp.isBridgeless_suppress hbr) (hsupp.is23Graph_suppress h23) (by omega))

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/Lift.lean
section

/-!
# Lifting solutions through the two reductions (Lemma 3.4)

This module proves `adjacentTerminalLift` (Lemma 3.4(a)) and `triangleLift` (Lemma 3.4(b)),
showing that a solution of the terminal selection problem for the reduced graph lifts to the
original graph `G`.

## Lifting Lemma 3.4(a): adjacent terminals

Contracting the edge between two adjacent terminals `u` and `v` is implemented as the
suppression of `v` (with neighbours `u` and `y`).  If `uy ∉ MJ`, `MJ` is kept and `uy` becomes
the residual path `u v y`; if `uy ∈ MJ`, `uy` is replaced by `vy` and `uv` is residual.
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

namespace IsSuppressible

variable {V : Type*} {G H : SimpleGraph V} {v u y : V}

/-- The local step of Reduction 1: a matching `N` of `H = G + uy` exposing `v` gives a matching
of `G` of the same size such that `uv` is a residual edge and the ends of every residual edge
of `H` avoiding `v` are joined in the residual graph of `G`. -/
theorem exists_lift [Finite V] [DecidableRel G.Adj] (hs : IsSuppressible G v u y)
    (hle : G ≤ H) (hH : ∀ ⦃p q : V⦄, H.Adj p q → G.Adj p q ∨ s(p, q) = s(u, y))
    {N : H.Subgraph} (hN : N.IsMatching) (hv : v ∉ N.verts) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = N.edgeSet.ncard ∧
      (deletedMatching G M).Adj u v ∧
      ∀ ⦃p q : V⦄, p ≠ v → q ≠ v → H.Adj p q → ¬N.Adj p q →
        (deletedMatching G M).Reachable p q := by
  have hvN : ∀ ⦃w : V⦄, ¬N.Adj v w := fun _ h ↦ hv h.fst_mem
  by_cases huy : N.Adj u y
  · have hvy : H.Adj v y := hle hs.adj_right
    have hsub : ∀ ⦃p q : V⦄, (replaceEdge N hvy u).Adj p q → G.Adj p q := by
      intro p q hpq
      rcases (replaceEdge_adj hvy).1 hpq with ⟨hpq, hpy, hpu, -, -⟩ | hpq
      · refine (hH (N.adj_sub hpq)).resolve_right fun h ↦ ?_
        rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [hpu rfl, hpy rfl]
      · exact (G.adj_congr_of_sym2 hpq.symm).2 hs.adj_right
    have hMadj : ∀ ⦃p q : V⦄, (transferSubgraph _ hsub).Adj p q → p ≠ v → q ≠ v →
        N.Adj p q := by
      intro p q hpq hp hq
      rcases (replaceEdge_adj hvy).1 hpq with ⟨hpq, -⟩ | hpq
      · exact hpq
      · rcases Sym2.eq_iff.1 hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [(hp rfl).elim, (hq rfl).elim]
    refine ⟨transferSubgraph _ hsub,
      isMatching_transferSubgraph hsub (isMatching_replaceEdge hvy hN huy.symm hv),
      ncard_edgeSet_replaceEdge hvy hN huy.symm hv,
      deletedMatching_adj.2 ⟨hs.adj_left.symm, fun h ↦ ?_⟩, ?_⟩
    · rcases (replaceEdge_adj hvy).1 h with ⟨h, -⟩ | h
      · exact hvN h.symm
      · rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
        exacts [hs.left_ne h.symm, hs.ne h.symm]
    intro p q hp hq hpq hN'
    rcases hH hpq with hpq | hpq
    · exact (deletedMatching_adj.2 ⟨hpq, fun h ↦ hN' (hMadj h hp hq)⟩).reachable
    · exact absurd ((Subgraph.adj_congr_of_sym2 hpq).2 huy) hN'
  · have hsub : ∀ ⦃p q : V⦄, N.Adj p q → G.Adj p q := fun p q hpq ↦
      (hH (N.adj_sub hpq)).resolve_right fun h ↦ huy ((Subgraph.adj_congr_of_sym2 h.symm).2 hpq)
    have huv : (deletedMatching G (transferSubgraph N hsub)).Adj u v :=
      deletedMatching_adj.2 ⟨hs.adj_left.symm, fun h ↦ hvN h.symm⟩
    have huy' : (deletedMatching G (transferSubgraph N hsub)).Reachable u y :=
      huv.reachable.trans (deletedMatching_adj.2 ⟨hs.adj_right, fun h ↦ hvN h⟩).reachable
    refine ⟨transferSubgraph N hsub, isMatching_transferSubgraph hsub hN, rfl, huv, ?_⟩
    intro p q _ _ hpq hN'
    rcases hH hpq with hpq | hpq
    · exact (deletedMatching_adj.2 ⟨hpq, hN'⟩).reachable
    · exact reachable_of_sym2_eq hpq huy'

end IsSuppressible

/-- Reduction 1 lifts: if `u` and `v` are adjacent terminals and the graph obtained by
suppressing `v` solves the terminal selection problem, then so does `G`. -/
theorem adjacentTerminalLift : AdjacentTerminalLift.{u} := by
  intro V _ _ G _ u v y h23 hs hu hJ
  have hu' : (⟨u, hs.left_ne⟩ : {w // w ≠ v}) ∈ terminals (suppress G v u y) :=
    (hs.mem_terminals_suppress_iff _).2 hu
  obtain ⟨MJ, hMJ, hsize, hreach⟩ := hJ.exists_reachable hu'
  have hH : ∀ ⦃p q : V⦄, (G ⊔ edge u y).Adj p q → G.Adj p q ∨ s(p, q) = s(u, y) := by
    intro p q h
    rw [sup_adj, edge_adj] at h
    rcases h with h | ⟨h, -⟩
    exacts [Or.inl h, Or.inr (Sym2.eq_iff.2 h)]
  have hJH : ∀ ⦃p q : {w // w ≠ v}⦄, (suppress G v u y).Adj p q → (G ⊔ edge u y).Adj p q :=
    fun _ _ h ↦ h
  obtain ⟨M, hM, hcard, huv, hlift⟩ := hs.exists_lift le_sup_left hH
    (isMatching_imageSubgraph Subtype.val_injective hMJ) (notMem_imageSubgraph_verts fun w ↦ w.2)
  refine terminalSelectionStatement_of_reachable h23 hM ?_ u fun t ht ↦ ?_
  · rw [hcard, ncard_edgeSet_imageSubgraph Subtype.val_injective fun _ _ h ↦ hJH h.adj_sub, hsize,
      hs.cyclomaticNumber_suppress]
  by_cases htv : t = v
  · subst htv
    exact huv.reachable
  refine reachable_map_of_adj Subtype.val (fun p q hpq ↦ ?_)
    (hreach ⟨t, htv⟩ ((hs.mem_terminals_suppress_iff _).2 ht))
  obtain ⟨hadj, hnot⟩ := deletedMatching_adj.1 hpq
  exact hlift p.2 q.2 (hJH hadj) fun h ↦ hnot (adj_of_imageSubgraph_adj Subtype.val_injective h)

end ThreeDecomposition

/-!
## Lifting Lemma 3.4(b): triangle at a terminal

Lemma 3.4(b) replaces the triangle `sab` at the terminal `s` by the edges `sx` and `sy`, where
`x` and `y` are the third neighbours of `a` and `b`.  A matching `MJ` of `J` of size `q - 1`
is lifted to a matching of `G` of size `q` by adding `ab` (if neither `sx` nor `sy` lies in `MJ`)
or replacing `sx` by `ax` and `sb` (and symmetrically for `sy`).
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

namespace IsReplaceableTriangle

variable {V : Type*} {G H : SimpleGraph V} {s a b x y : V} [Finite V] [DecidableRel G.Adj]

/-- Case (a) of the lift of Reduction 2: if neither `sx` nor `sy` is a matching edge, add the
edge `ab`. -/
lemma exists_lift_of_not_adj (hT : IsReplaceableTriangle G s a b x y)
    (hH : ∀ ⦃p q : V⦄, H.Adj p q → G.Adj p q ∨ s(p, q) = s(s, x) ∨ s(p, q) = s(s, y))
    {N : H.Subgraph} (hN : N.IsMatching) (ha : a ∉ N.verts) (hb : b ∉ N.verts)
    (hsx : ¬N.Adj s x) (hsy : ¬N.Adj s y) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = N.edgeSet.ncard + 1 ∧
      ∀ ⦃p q : V⦄, p ≠ a → p ≠ b → q ≠ a → q ≠ b → H.Adj p q → ¬N.Adj p q →
        (deletedMatching G M).Reachable p q := by
  have hsub : ∀ ⦃p q : V⦄, N.Adj p q → G.Adj p q := fun p q hpq ↦ by
    rcases hH (N.adj_sub hpq) with h | h | h
    · exact h
    · exact absurd ((Subgraph.adj_congr_of_sym2 h.symm).2 hpq) hsx
    · exact absurd ((Subgraph.adj_congr_of_sym2 h.symm).2 hpq) hsy
  have hN' := isMatching_transferSubgraph hsub hN
  have hna : ∀ {w : V}, ¬N.Adj a w := fun h ↦ ha h.fst_mem
  have hnb : ∀ {w : V}, ¬N.Adj b w := fun h ↦ hb h.fst_mem
  have hres : ∀ ⦃p q : V⦄, G.Adj p q → ¬N.Adj p q → s(a, b) ≠ s(p, q) →
      (deletedMatching G (transferSubgraph N hsub ⊔ G.subgraphOfAdj hT.adj_ab)).Reachable p q :=
    fun _ _ hpq hnpq hab ↦
      Adj.reachable (deletedMatching_adj.2 ⟨hpq, fun h ↦ h.elim hnpq hab⟩)
  refine ⟨transferSubgraph N hsub ⊔ G.subgraphOfAdj hT.adj_ab,
    hN'.sup (.subgraphOfAdj _) ?_, ?_, ?_⟩
  · rw [hN'.support_eq_verts, support_subgraphOfAdj, Set.disjoint_right]
    rintro w (rfl | rfl)
    exacts [ha, hb]
  · rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.union_singleton,
      Set.ncard_insert_of_notMem (show s(a, b) ∉ (transferSubgraph N hsub).edgeSet from hna),
      edgeSet_transferSubgraph]
  intro p q hpa _ hqa _ hpq hnpq
  rcases hH hpq with h | h | h
  · exact hres h hnpq (sym2_mk_ne_of_left hpa.symm hqa.symm)
  · exact reachable_of_sym2_eq h <|
      (hres hT.adj_sa (fun h ↦ hna h.symm)
        (sym2_mk_ne_of_right hT.s_ne_b.symm hT.a_ne_b.symm)).trans
        (hres hT.adj_ax hna (sym2_mk_ne_of_right hT.a_ne_b.symm hT.x_ne_b.symm))
  · exact reachable_of_sym2_eq h <|
      (hres hT.adj_sb (fun h ↦ hnb h.symm) (sym2_mk_ne_of_left hT.s_ne_a.symm hT.a_ne_b)).trans
        (hres hT.adj_by hnb (sym2_mk_ne_of_left hT.a_ne_b hT.y_ne_a.symm))

/-- Case (b) of the lift of Reduction 2: if `sx` is a matching edge, replace it by `ax` and add
the edge `sb`. -/
lemma exists_lift_of_adj (hT : IsReplaceableTriangle G s a b x y) (hle : G ≤ H)
    (hH : ∀ ⦃p q : V⦄, H.Adj p q → G.Adj p q ∨ s(p, q) = s(s, x) ∨ s(p, q) = s(s, y))
    {N : H.Subgraph} (hN : N.IsMatching) (ha : a ∉ N.verts) (hb : b ∉ N.verts)
    (hsx : N.Adj s x) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = N.edgeSet.ncard + 1 ∧
      ∀ ⦃p q : V⦄, p ≠ a → p ≠ b → q ≠ a → q ≠ b → H.Adj p q → ¬N.Adj p q →
        (deletedMatching G M).Reachable p q := by
  have hax : H.Adj a x := hle hT.adj_ax
  have hsub : ∀ ⦃p q : V⦄, (replaceEdge N hax s).Adj p q → G.Adj p q := by
    intro p q hpq
    rcases (replaceEdge_adj hax).1 hpq with ⟨hpq, -, hps, -, hqs⟩ | h
    · rcases hH (N.adj_sub hpq) with h | h | h
      · exact h
      · exact absurd h.symm (sym2_mk_ne_of_left hps.symm hqs.symm)
      · exact absurd h.symm (sym2_mk_ne_of_left hps.symm hqs.symm)
    · exact (G.adj_congr_of_sym2 h.symm).2 hT.adj_ax
  have hR := isMatching_transferSubgraph hsub (isMatching_replaceEdge hax hN hsx.symm ha)
  have hsR : s ∉ (replaceEdge N hax s).verts :=
    notMem_replaceEdge_verts hax hT.s_ne_a hT.x_ne_s.symm
  have hbR : b ∉ (replaceEdge N hax s).verts := by
    rw [replaceEdge_verts]
    rintro (⟨h, -⟩ | h | h)
    exacts [hb h, hT.a_ne_b h.symm, hT.x_ne_b h.symm]
  have hna : ∀ {w : V}, ¬N.Adj a w := fun h ↦ ha h.fst_mem
  have hnb : ∀ {w : V}, ¬N.Adj b w := fun h ↦ hb h.fst_mem
  have hres : ∀ ⦃p q : V⦄, G.Adj p q → ¬N.Adj p q → s(a, x) ≠ s(p, q) → s(s, b) ≠ s(p, q) →
      (deletedMatching G (transferSubgraph _ hsub ⊔ G.subgraphOfAdj hT.adj_sb)).Reachable p q :=
    fun p q hpq hnpq hax' hsb ↦ Adj.reachable (deletedMatching_adj.2 ⟨hpq, fun h ↦ h.elim
      (fun h ↦ ((replaceEdge_adj hax).1 h).elim (fun h ↦ hnpq h.1) hax') hsb⟩)
  refine ⟨transferSubgraph _ hsub ⊔ G.subgraphOfAdj hT.adj_sb,
    hR.sup (.subgraphOfAdj _) ?_, ?_, ?_⟩
  · rw [hR.support_eq_verts, support_subgraphOfAdj, Set.disjoint_right]
    rintro w (rfl | rfl)
    exacts [hsR, hbR]
  · rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.union_singleton,
      Set.ncard_insert_of_notMem (show s(s, b) ∉ (transferSubgraph _ hsub).edgeSet from
        fun h ↦ hbR (Subgraph.mem_edgeSet.1 h).snd_mem),
      edgeSet_transferSubgraph, ncard_edgeSet_replaceEdge hax hN hsx.symm ha]
  intro p q hpa hpb hqa hqb hpq hnpq
  rcases hH hpq with h | h | h
  · exact hres h hnpq (sym2_mk_ne_of_left hpa.symm hqa.symm)
      (sym2_mk_ne_of_right hpb.symm hqb.symm)
  · exact absurd ((Subgraph.adj_congr_of_sym2 h).2 hsx) hnpq
  · refine reachable_of_sym2_eq h <|
      ((hres hT.adj_sa (fun h ↦ hna h.symm) ?_ ?_).trans (hres hT.adj_ab hna ?_ ?_)).trans
        (hres hT.adj_by hnb ?_ ?_)
    · exact sym2_mk_ne_of_right hT.x_ne_s hT.x_ne_a
    · exact sym2_mk_ne_of_right hT.s_ne_b.symm hT.a_ne_b.symm
    · exact sym2_mk_ne_of_right hT.x_ne_a hT.x_ne_b
    · exact sym2_mk_ne_of_left hT.s_ne_a hT.s_ne_b
    · exact sym2_mk_ne_of_left hT.a_ne_b hT.y_ne_a.symm
    · exact sym2_mk_ne_of_left hT.s_ne_b hT.y_ne_s.symm

/-- The local step of Reduction 2: a matching `N` of `H = G + sx + sy` exposing `a` and `b`
gives a matching of `G` with one more edge such that the ends of every residual edge of `H`
avoiding `a` and `b` are joined in the residual graph of `G`. -/
theorem exists_lift (hT : IsReplaceableTriangle G s a b x y) (hle : G ≤ H)
    (hH : ∀ ⦃p q : V⦄, H.Adj p q → G.Adj p q ∨ s(p, q) = s(s, x) ∨ s(p, q) = s(s, y))
    {N : H.Subgraph} (hN : N.IsMatching) (ha : a ∉ N.verts) (hb : b ∉ N.verts) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = N.edgeSet.ncard + 1 ∧
      ∀ ⦃p q : V⦄, p ≠ a → p ≠ b → q ≠ a → q ≠ b → H.Adj p q → ¬N.Adj p q →
        (deletedMatching G M).Reachable p q := by
  by_cases hsx : N.Adj s x
  · exact hT.exists_lift_of_adj hle hH hN ha hb hsx
  by_cases hsy : N.Adj s y
  · obtain ⟨M, hM, hcard, hreach⟩ := hT.symm.exists_lift_of_adj hle
      (fun _ _ hpq ↦ (hH hpq).imp_right Or.symm) hN hb ha hsy
    exact ⟨M, hM, hcard, fun _ _ hpa hpb hqa hqb ↦ hreach hpb hpa hqb hqa⟩
  · exact hT.exists_lift_of_not_adj hH hN ha hb hsx hsy

end IsReplaceableTriangle

/-- Reduction 2 lifts: if replacing the triangle `sab` at the terminal `s` by the edges `sx` and
`sy` gives a graph solving the terminal selection problem, then `G` solves it. -/
theorem triangleLift : TriangleLift.{u} := by
  intro V _ _ G _ s a b x y h23 hT hJ
  obtain ⟨MJ, hMJ, hsize, hreach⟩ :=
    hJ.exists_reachable ((hT.mem_terminals_replaceTriangle_iff hT.sVert).2 hT.degree_s)
  have hH : ∀ ⦃p q : V⦄, (G ⊔ edge s x ⊔ edge s y).Adj p q →
      G.Adj p q ∨ s(p, q) = s(s, x) ∨ s(p, q) = s(s, y) := by
    intro p q h
    rw [sup_adj, sup_adj, edge_adj, edge_adj] at h
    rcases h with (h | ⟨h, -⟩) | ⟨h, -⟩
    exacts [Or.inl h, Or.inr (Or.inl (Sym2.eq_iff.2 h)), Or.inr (Or.inr (Sym2.eq_iff.2 h))]
  have hJH : ∀ ⦃p q : {w // w ≠ a ∧ w ≠ b}⦄, (replaceTriangle G s a b x y).Adj p q →
      (G ⊔ edge s x ⊔ edge s y).Adj p q := fun _ _ h ↦ h
  obtain ⟨M, hM, hcard, hlift⟩ := hT.exists_lift (le_sup_left.trans le_sup_left) hH
    (isMatching_imageSubgraph Subtype.val_injective hMJ)
    (notMem_imageSubgraph_verts fun w ↦ w.2.1) (notMem_imageSubgraph_verts fun w ↦ w.2.2)
  refine terminalSelectionStatement_of_reachable h23 hM ?_ s fun t ht ↦ ?_
  · rw [hcard, ncard_edgeSet_imageSubgraph Subtype.val_injective fun _ _ h ↦ hJH h.adj_sub,
      ← hT.cyclomaticNumber_replaceTriangle, ← hsize]
    push_cast
    rfl
  have h2 : G.degree t = 2 := ht
  have hta : t ≠ a := fun h ↦ by have := hT.degree_a; rw [← h] at this; omega
  have htb : t ≠ b := fun h ↦ by have := hT.degree_b; rw [← h] at this; omega
  refine reachable_map_of_adj Subtype.val (fun p q hpq ↦ ?_)
    (hreach ⟨t, hta, htb⟩ ((hT.mem_terminals_replaceTriangle_iff _).2 ht))
  obtain ⟨hadj, hnot⟩ := deletedMatching_adj.1 hpq
  exact hlift p.2.1 p.2.2 q.2.1 q.2.2 (hJH hadj) fun h ↦
    hnot (adj_of_imageSubgraph_adj Subtype.val_injective h)

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/Restore.lean
section

/-!
# Restoring a suppressed terminal (Section 3.4)

This module proves `restorationLift`, the inductive step `k ≥ 3` of Theorem 1.3: given a
terminal `s` with non-adjacent degree-three neighbours `a, b` covered by a comparison matching
`N`, a solution matching of `J = suppress G s a b` is restored to `G` via Cases 1–4 of
Section 3.4, using Lemma 3.3 (`first_entry_reachable`) and the parity argument in Cases 2 and 4.

## Restoring a matching of the suppressed graph

Let `J = suppress G s a b` and let `M` be a matching of `J`.  It is turned into a matching of `G`
with the same number of edges:
* if the new edge `ab` is not in `M`, `imageSubgraph G M Subtype.val` keeps `M` and exposes `s`;
* if `ab ∈ M`, with `{p, t} = {a, b}`, `imageSubgraph G M (redirect s p)` replaces `ab` by `st`,
  covering `s` and exposing `p`.
-/

namespace ThreeDecomposition

open SimpleGraph

variable {V : Type*}

section Redirect

variable [DecidableEq V] {s p : V}

/-- The vertex map `{v // v ≠ s} → V` that sends `p` to `s` and fixes every other vertex. -/
def redirect (s p : V) (x : {v // v ≠ s}) : V :=
  if (x : V) = p then s else x

lemma redirect_of_eq {x : {v // v ≠ s}} (hx : (x : V) = p) : redirect s p x = s := by
  simp [redirect, hx]

lemma redirect_of_ne {x : {v // v ≠ s}} (hx : (x : V) ≠ p) : redirect s p x = x := by
  simp [redirect, hx]

lemma redirect_injective (s p : V) : Function.Injective (redirect s p) := by
  intro x y hxy
  by_cases hx : (x : V) = p <;> by_cases hy : (y : V) = p
  · exact Subtype.ext (hx.trans hy.symm)
  · rw [redirect_of_eq hx, redirect_of_ne hy] at hxy
    exact absurd hxy.symm y.2
  · rw [redirect_of_ne hx, redirect_of_eq hy] at hxy
    exact absurd hxy x.2
  · rw [redirect_of_ne hx, redirect_of_ne hy] at hxy
    exact Subtype.ext hxy

lemma eq_of_redirect_eq {x y : {v // v ≠ s}} (h : redirect s p x = y) : x = y := by
  by_cases hx : (x : V) = p
  · rw [redirect_of_eq hx] at h
    exact absurd h.symm y.2
  · rw [redirect_of_ne hx] at h
    exact Subtype.ext h

lemma redirect_ne_self (hp : p ≠ s) (x : {v // v ≠ s}) : redirect s p x ≠ p := by
  by_cases hx : (x : V) = p
  · rw [redirect_of_eq hx]
    exact hp.symm
  · rwa [redirect_of_ne hx]

variable {G : SimpleGraph V} {H : SimpleGraph {v // v ≠ s}} {M : H.Subgraph}

lemma adj_of_imageSubgraph_redirect_adj {u v : {v // v ≠ s}}
    (huv : (imageSubgraph G M (redirect s p)).Adj u v) : M.Adj u v := by
  obtain ⟨-, u', v', huv', hu, hv⟩ := huv
  rwa [← eq_of_redirect_eq hu, ← eq_of_redirect_eq hv]

end Redirect

namespace IsSuppressible

variable {G : SimpleGraph V} {s a b : V} (h : IsSuppressible G s a b)
  {M : (suppress G s a b).Subgraph}
include h

/-! ### The new edge is not in the matching -/

section Keep

variable (hab : ¬M.Adj ⟨a, h.left_ne⟩ ⟨b, h.right_ne⟩)
include hab

lemma keep_adj {u v : {v // v ≠ s}} (huv : M.Adj u v) : G.Adj u v := by
  rcases h.suppress_adj_iff.1 huv.adj_sub with huv' | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact huv'
  · obtain rfl : u = ⟨a, h.left_ne⟩ := Subtype.ext hu
    obtain rfl : v = ⟨b, h.right_ne⟩ := Subtype.ext hv
    exact absurd huv hab
  · obtain rfl : u = ⟨b, h.right_ne⟩ := Subtype.ext hu
    obtain rfl : v = ⟨a, h.left_ne⟩ := Subtype.ext hv
    exact absurd huv.symm hab

lemma ncard_edgeSet_keep :
    (imageSubgraph G M Subtype.val).edgeSet.ncard = M.edgeSet.ncard :=
  ncard_edgeSet_imageSubgraph Subtype.val_injective fun _ _ ↦ h.keep_adj hab

lemma notMem_verts_of_notMem_keep_verts (hM : M.IsMatching) {u : {v // v ≠ s}}
    (hu : (u : V) ∉ (imageSubgraph G M Subtype.val).verts) : u ∉ M.verts := by
  intro huM
  obtain ⟨w, huw, -⟩ := hM huM
  exact hu (map_mem_imageSubgraph_verts huw (h.keep_adj hab huw))

end Keep

/-! ### The new edge is in the matching -/

section Redirect

variable {p t : V} (hpt : IsSuppressible G s p t)
  (hMpt : M.Adj ⟨p, hpt.left_ne⟩ ⟨t, hpt.right_ne⟩)
include hpt hMpt

lemma adj_of_redirect : M.Adj ⟨a, h.left_ne⟩ ⟨b, h.right_ne⟩ := by
  rcases h.eq_or_eq_of_adj hpt.adj_left with rfl | rfl <;>
    rcases h.eq_or_eq_of_adj hpt.adj_right with rfl | rfl
  · exact absurd rfl hpt.ne
  · exact hMpt
  · exact hMpt.symm
  · exact absurd rfl hpt.ne

variable [DecidableEq V]

omit h in
lemma redirect_adj_self : (imageSubgraph G M (redirect s p)).Adj s t :=
  ⟨hpt.adj_right, _, _, hMpt, redirect_of_eq rfl,
    redirect_of_ne (x := ⟨t, hpt.right_ne⟩) hpt.ne.symm⟩

omit h in
lemma mem_redirect_verts_self : s ∈ (imageSubgraph G M (redirect s p)).verts :=
  (hpt.redirect_adj_self hMpt).fst_mem

variable (hM : M.IsMatching)
include hM

omit h in
/-- An edge of `M` that is an old edge of `G` is not affected by the redirection. -/
lemma redirect_eq_of_adj {u v : {v // v ≠ s}} (hG : G.Adj u v) (huv : M.Adj u v) :
    redirect s p u = u := by
  refine redirect_of_ne fun hu ↦ hpt.not_adj ?_
  obtain rfl : u = ⟨p, hpt.left_ne⟩ := Subtype.ext hu
  obtain rfl := hM.eq_of_adj_left huv hMpt
  exact hG

omit h in
lemma redirect_adj_of_adj {u v : {v // v ≠ s}} (hG : G.Adj u v) (huv : M.Adj u v) :
    (imageSubgraph G M (redirect s p)).Adj u v := by
  have := imageSubgraph_adj_of_adj (G := G) (φ := redirect s p) huv
  rw [hpt.redirect_eq_of_adj hMpt hM hG huv, hpt.redirect_eq_of_adj hMpt hM hG.symm huv.symm]
    at this
  exact this hG

lemma redirect_adj {u v : {v // v ≠ s}} (huv : M.Adj u v) :
    G.Adj (redirect s p u) (redirect s p v) := by
  by_cases hu : (u : V) = p
  · obtain rfl : u = ⟨p, hpt.left_ne⟩ := Subtype.ext hu
    obtain rfl := hM.eq_of_adj_left huv hMpt
    rw [redirect_of_eq hu, redirect_of_ne (x := ⟨t, hpt.right_ne⟩) hpt.ne.symm]
    exact hpt.adj_right
  by_cases hv : (v : V) = p
  · obtain rfl : v = ⟨p, hpt.left_ne⟩ := Subtype.ext hv
    obtain rfl := hM.eq_of_adj_right huv hMpt.symm
    rw [redirect_of_eq hv, redirect_of_ne (x := ⟨t, hpt.right_ne⟩) hpt.ne.symm]
    exact hpt.adj_right.symm
  rw [redirect_of_ne hu, redirect_of_ne hv]
  rcases h.suppress_adj_iff.1 huv.adj_sub with huv' | ⟨hua, hvb⟩ | ⟨hub, hva⟩
  · exact huv'
  · rcases h.eq_or_eq_of_adj hpt.adj_left with rfl | rfl
    · exact absurd hua hu
    · exact absurd hvb hv
  · rcases h.eq_or_eq_of_adj hpt.adj_left with rfl | rfl
    · exact absurd hva hv
    · exact absurd hub hu

lemma ncard_edgeSet_redirect :
    (imageSubgraph G M (redirect s p)).edgeSet.ncard = M.edgeSet.ncard :=
  ncard_edgeSet_imageSubgraph (redirect_injective s p) fun _ _ ↦ h.redirect_adj hpt hMpt hM

lemma notMem_verts_of_notMem_redirect_verts {u : {v // v ≠ s}}
    (hu : (u : V) ∉ (imageSubgraph G M (redirect s p)).verts) (hup : (u : V) ≠ p) :
    u ∉ M.verts := by
  intro huM
  obtain ⟨w, huw, -⟩ := hM huM
  have := map_mem_imageSubgraph_verts huw (h.redirect_adj hpt hMpt hM huw)
  rw [redirect_of_ne hup] at this
  exact hu this

end Redirect

/-! ### Transport of reachability -/

variable [DecidableEq V] [DecidableRel G.Adj] {M' : G.Subgraph}

/-- Residual reachability in the suppressed graph gives residual reachability in `G`, when the
matching `M'` of `G` contains no old edge outside `M` and, if `ab ∉ M`, neither `sa` nor `sb`. -/
theorem reachable_deletedMatching_of_suppress
    (hold : ∀ u v : {v // v ≠ s}, M'.Adj u v → M.Adj u v)
    (hnew : ¬M.Adj ⟨a, h.left_ne⟩ ⟨b, h.right_ne⟩ → ¬M'.Adj s a ∧ ¬M'.Adj s b)
    {u v : {v // v ≠ s}} (huv : (deletedMatching (suppress G s a b) M).Reachable u v) :
    (deletedMatching G M').Reachable u v := by
  refine reachable_map_of_adj Subtype.val (fun x y hxy ↦ ?_) huv
  obtain ⟨hJ, hM⟩ := deletedMatching_adj.1 hxy
  rcases h.suppress_adj_iff.1 hJ with hG | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact (deletedMatching_adj.2 ⟨hG, fun h' ↦ hM (hold x y h')⟩).reachable
  · obtain rfl : x = ⟨a, h.left_ne⟩ := Subtype.ext hx
    obtain rfl : y = ⟨b, h.right_ne⟩ := Subtype.ext hy
    obtain ⟨hsa, hsb⟩ := hnew hM
    exact (deletedMatching_adj.2 ⟨h.adj_left.symm, fun h' ↦ hsa h'.symm⟩).reachable.trans
      (deletedMatching_adj.2 ⟨h.adj_right, hsb⟩).reachable
  · obtain rfl : x = ⟨b, h.right_ne⟩ := Subtype.ext hx
    obtain rfl : y = ⟨a, h.left_ne⟩ := Subtype.ext hy
    obtain ⟨hsa, hsb⟩ := hnew fun h' ↦ hM h'.symm
    exact (deletedMatching_adj.2 ⟨h.adj_right.symm, fun h' ↦ hsb h'.symm⟩).reachable.trans
      (deletedMatching_adj.2 ⟨h.adj_left, hsa⟩).reachable

/-- Residual reachability in `G` gives residual reachability in the suppressed graph after
collapsing `s` onto `t ∈ {a, b}`, when every old edge of `M` stays in `M'` and, if `ab ∈ M`,
the edge from `s` to the endpoint other than `t` lies in `M'`. -/
theorem reachable_retract_of_deletedMatching (t : {v // v ≠ s}) (ht : (t : V) = a ∨ (t : V) = b)
    (hold : ∀ u v : {v // v ≠ s}, G.Adj u v → M.Adj u v → M'.Adj u v)
    (hnew : ∀ r, G.Adj s r → r ≠ t → ¬M'.Adj s r → ¬M.Adj ⟨a, h.left_ne⟩ ⟨b, h.right_ne⟩)
    {x y : V} (hxy : (deletedMatching G M').Reachable x y) :
    (deletedMatching (suppress G s a b) M).Reachable (subtypeRetract t x)
      (subtypeRetract t y) := by
  refine (h.isCollapseMap_deleteEdges t ht (D := M'.edgeSet) (D' := M.edgeSet) ?_ ?_).reachable
    hxy
  · intro u v huv hM' hM
    exact hM' (Subgraph.mem_edgeSet.2 (hold u v huv (Subgraph.mem_edgeSet.1 hM)))
  · rintro u v hu hv ⟨r, hr, hrt, hrM⟩ hM
    obtain rfl : u = ⟨a, h.left_ne⟩ := Subtype.ext hu
    obtain rfl : v = ⟨b, h.right_ne⟩ := Subtype.ext hv
    exact hnew r hr hrt (fun h' ↦ hrM (Subgraph.mem_edgeSet.2 h')) (Subgraph.mem_edgeSet.1 hM)

end IsSuppressible

end ThreeDecomposition

/-!
## Completing the four restoration cases (`restorationLift`)

The four cases for the new edge `e = ab` are:
1. `e ∉ M` and `a ∈ c₀`: `M` is kept; the residual edge `ab` becomes the residual path
   `a - s - b`, so every terminal is reachable from `q`.
2. `e ∉ M` and `a ∉ c₀`: `M` is kept; `s` is exposed and not reachable from `q`.
3. `e ∈ M` and `p ∈ c₀` for an endpoint `p` of `e`: `e` is replaced by `st`, where `t` is the
   other endpoint; the residual edge `ps` attaches `s` to the component of `q`.
4. `e ∈ M` and `a, b ∉ c₀`: `e` is replaced by `sa`; the degree-three vertex `b` is exposed and
   not reachable from `q`.

Cases 1 and 3 conclude by Lemma 3.2 (`terminalSelectionStatement_of_reachable`); cases 2 and 4
by Lemma 3.3 (`terminalSelectionStatement_of_first_entry`) followed by the parity argument.
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

section Finish

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The resolution of the unsuccessful restoration cases.  Let `M` be a matching of target
size whose exposed vertices other than `x`, and whose terminals other than `s`, are residually
reachable from `q`, while `x` is not.  If `x` is covered by a matching `N` exposing only
terminals and covering `s`, then Lemma 3.3 and the parity argument solve the terminal selection
problem. -/
theorem terminalSelectionStatement_of_first_entry (h23 : Is23Graph G) {M N : G.Subgraph}
    (hM : M.IsMatching) (hN : N.IsMatching) (hsize : (M.edgeSet.ncard : ℤ) = cyclomaticNumber G)
    {q x s : V} (hxq : ¬(deletedMatching G M).Reachable q x) (hxM : x ∉ M.verts)
    (hxN : x ∈ N.verts) (hMexp : ∀ v, v ∉ M.verts → v ≠ x → (deletedMatching G M).Reachable q v)
    (hNexp : ∀ v, v ∉ N.verts → v ∈ terminals G) (hsN : s ∈ N.verts)
    (hterm : ∀ v ∈ terminals G, v ≠ s → (deletedMatching G M).Reachable q v) :
    TerminalSelectionStatement G (terminals G) := by
  obtain ⟨M', hM', hcard, hreach, hexp⟩ := first_entry_reachable G M N hM hN q x hxq hxM hxN
    hMexp fun v hv ↦ hterm v (hNexp v hv) fun hvs ↦ hv (hvs ▸ hsN)
  exact terminalSelectionStatement_of_all_but_one_terminal G h23 hM' (by rw [hcard]; exact hsize)
    ((deletedMatching G M').connectedComponentMk q) s
    (fun v hv ↦ mem_supp_mk_iff_reachable.2 (hexp v hv))
    fun v hv hvs ↦ mem_supp_mk_iff_reachable.2 (hreach v (hterm v hv hvs))

end Finish

namespace IsSuppressible

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {s a b : V} (h : IsSuppressible G s a b) (h23 : Is23Graph G)
  {M : (suppress G s a b).Subgraph} (hM : M.IsMatching)
  (hsize : (M.edgeSet.ncard : ℤ) = cyclomaticNumber G) {q : {v // v ≠ s}}
  (hT : ∀ v : {v // v ≠ s}, (v : V) ∈ terminals G →
    (deletedMatching (suppress G s a b) M).Reachable q v)
include h h23 hM hsize hT

section Keep

variable (hab : ¬M.Adj ⟨a, h.left_ne⟩ ⟨b, h.right_ne⟩)
include hab

/-- State 1: `ab ∉ M` and `a` lies in the residual component of `q`. -/
theorem restore_keep_of_reachable
    (haq : (deletedMatching (suppress G s a b) M).Reachable q ⟨a, h.left_ne⟩) :
    TerminalSelectionStatement G (terminals G) := by
  have hs : s ∉ (imageSubgraph G M Subtype.val).verts := notMem_imageSubgraph_verts fun w ↦ w.2
  have fwd {u v} (huv : (deletedMatching (suppress G s a b) M).Reachable u v) :
      (deletedMatching G (imageSubgraph G M Subtype.val)).Reachable u v :=
    h.reachable_deletedMatching_of_suppress
      (fun _ _ huv ↦ adj_of_imageSubgraph_adj Subtype.val_injective huv)
      (fun _ ↦ ⟨fun h' ↦ hs h'.fst_mem, fun h' ↦ hs h'.fst_mem⟩) huv
  refine terminalSelectionStatement_of_reachable h23
    (isMatching_imageSubgraph Subtype.val_injective hM)
    (by rw [h.ncard_edgeSet_keep hab]; exact hsize) q fun v hv ↦ ?_
  by_cases hvs : v = s
  · rw [hvs]
    exact (fwd haq).trans
      (deletedMatching_adj.2 ⟨h.adj_left.symm, fun h' ↦ hs h'.snd_mem⟩).reachable
  · exact fwd (hT ⟨v, hvs⟩ hv)

/-- State 2: `ab ∉ M` and `a` does not lie in the residual component of `q`; then `s` is the
only exposed vertex outside it. -/
theorem restore_keep_of_not_reachable
    (hE : ∀ v, v ∉ M.verts → (deletedMatching (suppress G s a b) M).Reachable q v)
    {N : G.Subgraph} (hN : N.IsMatching) (hNexp : ∀ x, x ∉ N.verts → x ∈ terminals G)
    (hsN : s ∈ N.verts)
    (haq : ¬(deletedMatching (suppress G s a b) M).Reachable q ⟨a, h.left_ne⟩) :
    TerminalSelectionStatement G (terminals G) := by
  have hs : s ∉ (imageSubgraph G M Subtype.val).verts := notMem_imageSubgraph_verts fun w ↦ w.2
  have fwd {u v} (huv : (deletedMatching (suppress G s a b) M).Reachable u v) :
      (deletedMatching G (imageSubgraph G M Subtype.val)).Reachable u v :=
    h.reachable_deletedMatching_of_suppress
      (fun _ _ huv ↦ adj_of_imageSubgraph_adj Subtype.val_injective huv)
      (fun _ ↦ ⟨fun h' ↦ hs h'.fst_mem, fun h' ↦ hs h'.fst_mem⟩) huv
  refine terminalSelectionStatement_of_first_entry G h23
    (isMatching_imageSubgraph Subtype.val_injective hM) hN
    (by rw [h.ncard_edgeSet_keep hab]; exact hsize) (q := q) (x := s) (fun hqs ↦ haq ?_) hs hsN
    (fun v hv hvs ↦ fwd (hE ⟨v, hvs⟩ (h.notMem_verts_of_notMem_keep_verts hab hM hv))) hNexp
    hsN fun v hv hvs ↦ fwd (hT ⟨v, hvs⟩ hv)
  have := h.reachable_retract_of_deletedMatching ⟨a, h.left_ne⟩ (Or.inl rfl)
    (fun _ _ hG huv ↦ imageSubgraph_adj_of_adj huv hG) (fun _ _ _ _ ↦ hab) hqs
  rwa [subtypeRetract_coe,
    subtypeRetract_of_neg (⟨a, h.left_ne⟩ : {v // v ≠ s}) (not_not.2 rfl)] at this

end Keep

section Redirect

variable {p t : V} (hpt : IsSuppressible G s p t) (hMpt : M.Adj ⟨p, hpt.left_ne⟩ ⟨t, hpt.right_ne⟩)
include hpt hMpt

/-- State 3: `ab ∈ M` and its endpoint `p` lies in the residual component of `q`; `ab` is
replaced by `st`. -/
theorem restore_redirect_of_reachable
    (hpq : (deletedMatching (suppress G s a b) M).Reachable q ⟨p, hpt.left_ne⟩) :
    TerminalSelectionStatement G (terminals G) := by
  have hp : p ∉ (imageSubgraph G M (redirect s p)).verts :=
    notMem_imageSubgraph_verts (redirect_ne_self hpt.left_ne)
  have fwd {u v} (huv : (deletedMatching (suppress G s a b) M).Reachable u v) :
      (deletedMatching G (imageSubgraph G M (redirect s p))).Reachable u v :=
    h.reachable_deletedMatching_of_suppress (fun _ _ huv ↦ adj_of_imageSubgraph_redirect_adj huv)
      (fun hab ↦ absurd (h.adj_of_redirect hpt hMpt) hab) huv
  refine terminalSelectionStatement_of_reachable h23
    (isMatching_imageSubgraph (redirect_injective s p) hM)
    (by rw [h.ncard_edgeSet_redirect hpt hMpt hM]; exact hsize) q fun v hv ↦ ?_
  by_cases hvs : v = s
  · rw [hvs]
    exact (fwd hpq).trans
      (deletedMatching_adj.2 ⟨hpt.adj_left.symm, fun h' ↦ hp h'.fst_mem⟩).reachable
  · exact fwd (hT ⟨v, hvs⟩ hv)

/-- State 4: `ab ∈ M` and its endpoint `p` does not lie in the residual component of `q`;
`ab` is replaced by `st`, and the cubic vertex `p` is the only exposed vertex outside the
component. -/
theorem restore_redirect_of_not_reachable
    (hE : ∀ v, v ∉ M.verts → (deletedMatching (suppress G s a b) M).Reachable q v)
    {N : G.Subgraph} (hN : N.IsMatching) (hNexp : ∀ x, x ∉ N.verts → x ∈ terminals G)
    (hsN : s ∈ N.verts) (hdeg : G.degree p = 3)
    (hpq : ¬(deletedMatching (suppress G s a b) M).Reachable q ⟨p, hpt.left_ne⟩) :
    TerminalSelectionStatement G (terminals G) := by
  have hp : p ∉ (imageSubgraph G M (redirect s p)).verts :=
    notMem_imageSubgraph_verts (redirect_ne_self hpt.left_ne)
  have hs := hpt.mem_redirect_verts_self (G := G) hMpt
  have fwd {u v} (huv : (deletedMatching (suppress G s a b) M).Reachable u v) :
      (deletedMatching G (imageSubgraph G M (redirect s p))).Reachable u v :=
    h.reachable_deletedMatching_of_suppress (fun _ _ huv ↦ adj_of_imageSubgraph_redirect_adj huv)
      (fun hab ↦ absurd (h.adj_of_redirect hpt hMpt) hab) huv
  have hpN : p ∈ N.verts := by
    by_contra hpN
    have h2 : G.degree p = 2 := hNexp p hpN
    omega
  refine terminalSelectionStatement_of_first_entry G h23
    (isMatching_imageSubgraph (redirect_injective s p) hM) hN
    (by rw [h.ncard_edgeSet_redirect hpt hMpt hM]; exact hsize) (q := q) (x := p)
    (fun hqp ↦ hpq ?_) hp hpN (fun v hv hvp ↦ ?_) hNexp hsN fun v hv hvs ↦ fwd (hT ⟨v, hvs⟩ hv)
  · have := h.reachable_retract_of_deletedMatching ⟨p, hpt.left_ne⟩
      (h.eq_or_eq_of_adj hpt.adj_left) (fun _ _ hG huv ↦ hpt.redirect_adj_of_adj hMpt hM hG huv)
      (fun r hr hrp hrM ↦ by
        rcases hpt.eq_or_eq_of_adj hr with rfl | rfl
        · exact absurd rfl hrp
        · exact absurd (hpt.redirect_adj_self hMpt) hrM) hqp
    rwa [subtypeRetract_coe,
      subtypeRetract_of_pos (⟨p, hpt.left_ne⟩ : {v // v ≠ s}) hpt.left_ne] at this
  · have hvs : v ≠ s := fun hvs ↦ hv (hvs ▸ hs)
    exact fwd (hE ⟨v, hvs⟩ (h.notMem_verts_of_notMem_redirect_verts hpt hMpt hM hv hvp))

end Redirect

end IsSuppressible

/-- **The inductive step of Theorem 1.3.**  Suppressing a terminal `s` with cubic, non-adjacent
neighbours `a` and `b`, covered by a comparison matching `N` that exposes only terminals, a
solution for the suppressed graph lifts to a solution for `G`. -/
theorem restorationLift : RestorationLift.{u} := by
  intro V _ _ G _ s a b N h23 h ha hb hN hNexp hsN hJ
  obtain ⟨M, hM, hsize, c₀, hS, hexp, -⟩ := hJ.exists_residual_tree_component
  rw [h.cyclomaticNumber_suppress] at hsize
  induction c₀ using ConnectedComponent.ind with
  | h q =>
  have hT : ∀ v : {v // v ≠ s}, (v : V) ∈ terminals G →
      (deletedMatching (suppress G s a b) M).Reachable q v := fun v hv ↦
    mem_supp_mk_iff_reachable.1 (hS ((h.mem_terminals_suppress_iff v).2 hv))
  have hE : ∀ v, v ∉ M.verts → (deletedMatching (suppress G s a b) M).Reachable q v :=
    fun v hv ↦ mem_supp_mk_iff_reachable.1 (hexp v hv)
  by_cases hab : M.Adj ⟨a, h.left_ne⟩ ⟨b, h.right_ne⟩
  · by_cases haq : (deletedMatching (suppress G s a b) M).Reachable q ⟨a, h.left_ne⟩
    · exact h.restore_redirect_of_reachable h23 hM hsize hT h hab haq
    by_cases hbq : (deletedMatching (suppress G s a b) M).Reachable q ⟨b, h.right_ne⟩
    · exact h.restore_redirect_of_reachable h23 hM hsize hT h.symm hab.symm hbq
    · exact h.restore_redirect_of_not_reachable h23 hM hsize hT h hab hE hN hNexp hsN ha haq
  · by_cases haq : (deletedMatching (suppress G s a b) M).Reachable q ⟨a, h.left_ne⟩
    · exact h.restore_keep_of_reachable h23 hM hsize hT hab haq
    · exact h.restore_keep_of_not_reachable h23 hM hsize hT hab hE hN hNexp hsN haq

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/MatchingComplement/Main.lean
section

/-!
# Theorem 1.3: terminal selection

The induction of `Induction.lean` combined with the two reduction lifts (`Lift.lean`) and
the restoration step (`Restore.lean`).
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

theorem terminalSelectionTheorem : TerminalSelectionTheorem.{u} :=
  terminalSelectionTheorem_of_lifts adjacentTerminalLift triangleLift restorationLift

variable {V : Type u} [Fintype V]

/-- **Theorem 1.3.**  A finite connected bridgeless simple `{2,3}`-graph with at least two
terminals has a matching of size `cyclomaticNumber G` whose complement is a tree containing
all terminals together with terminal-free cycles. -/
theorem terminal_selection
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hbridge : IsBridgeless G)
    (h23 : Is23Graph G)
    (hterm : 2 ≤ (terminals G).ncard) :
    TerminalSelectionStatement G (terminals G) := by
  classical
  exact terminalSelectionTheorem V G hconn hbridge h23 hterm

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/Fragile.lean
section

/-!
# Fragile subcubic simple graphs (Theorem 1.4)

This module proves Theorem 1.4 of the paper (`fragileDecompositionTheorem_of_protectedCycle`):
every finite connected simple fragile subcubic graph admits an edge partition into a spanning
tree and a matching.

* **Splitting along a bridge**: a bridge splits `G` into two smaller connected simple fragile
  subcubic graphs whose tree–matching decompositions combine
  (`BridgeSplit.hasTreeMatchingDecomposition`).
* **Bridgeless `{2,3}`-graphs**: Theorem 2.2 rules out `k ≤ 1` (`two_le_ncard_terminals`) and
  eliminates residual cycles in the matching complement provided by Theorem 1.3
  (`hasTreeMatchingDecomposition_of_terminalSelection`).
* **Strong induction on `|V(G)|`**: combines the tree case, the bridge split, and the bridgeless
  case (`hasTreeMatchingDecomposition_of_card`).

## Splitting a graph along a bridge
-/

namespace ThreeDecomposition

open SimpleGraph

variable {V : Type*}

/-- A graph `D` is connected if it contains connected graphs on two shores covering `V`
together with an edge between the shores. -/
theorem connected_of_shores {D : SimpleGraph V} {X Y : Set V} {x y : V}
    (hcover : ∀ v, v ∈ X ∨ v ∈ Y) (hx : x ∈ X) (hy : y ∈ Y)
    {KX : SimpleGraph X} {KY : SimpleGraph Y} (hKX : KX.Connected) (hKY : KY.Connected)
    (hXD : ∀ a b, KX.Adj a b → D.Adj a b) (hYD : ∀ a b, KY.Adj a b → D.Adj a b)
    (hxy : D.Adj x y) : D.Connected := by
  let fX : KX →g D := ⟨Subtype.val, fun h => hXD _ _ h⟩
  let fY : KY →g D := ⟨Subtype.val, fun h => hYD _ _ h⟩
  refine (connected_iff_exists_forall_reachable D).mpr ⟨x, fun v => ?_⟩
  rcases hcover v with hv | hv
  · exact (hKX.preconnected ⟨x, hx⟩ ⟨v, hv⟩).map fX
  · exact hxy.reachable.trans ((hKY.preconnected ⟨y, hy⟩ ⟨v, hv⟩).map fY)

/-- Both endpoints of an edge lifted from the subtype `↥s` lie in `s`. -/
theorem mem_of_mem_image_sym2Map_val {s : Set V} {S : Set (Sym2 s)} {e : Sym2 V}
    (he : e ∈ Sym2.map Subtype.val '' S) {w : V} (hw : w ∈ e) : w ∈ s := by
  obtain ⟨e, -, rfl⟩ := he
  obtain ⟨a, -, rfl⟩ := Sym2.mem_map.mp hw
  exact a.2

/-- Edges lifted from disjoint vertex sets are distinct. -/
theorem disjoint_image_sym2Map_val {s t : Set V} (hst : Disjoint s t) (S : Set (Sym2 s))
    (S' : Set (Sym2 t)) : Disjoint (Sym2.map Subtype.val '' S) (Sym2.map Subtype.val '' S') := by
  refine Set.disjoint_left.mpr fun e he he' => ?_
  induction e using Sym2.ind with
  | h a b =>
    exact Set.disjoint_left.mp hst (mem_of_mem_image_sym2Map_val he (Sym2.mem_mk_left a b))
      (mem_of_mem_image_sym2Map_val he' (Sym2.mem_mk_left a b))

/-- Degrees do not increase in an induced subgraph. -/
theorem degree_induce_le (G : SimpleGraph V) (s : Set V) (v : s) [Fintype (G.neighborSet v)]
    [Fintype ((G.induce s).neighborSet v)] : (G.induce s).degree v ≤ G.degree v := by
  rw [← ncard_neighborSet, ← ncard_neighborSet,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨w, hw, rfl⟩
  exact hw

/-- An induced subgraph of a subcubic graph is subcubic. -/
theorem IsSubcubic.induce [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSubcubic G) (s : Set V) [Fintype s] [DecidableRel (G.induce s).Adj] :
    IsSubcubic (G.induce s) :=
  fun v => (degree_induce_le G s v).trans (hG v)

/-- After deleting an edge `s(x, y)` of a connected graph, every vertex is reachable from `x`
or from `y`. -/
theorem reachable_deleteEdges_or {G : SimpleGraph V} (hconn : G.Connected) (x y v : V) :
    (G.deleteEdges {s(x, y)}).Reachable x v ∨ (G.deleteEdges {s(x, y)}).Reachable y v := by
  have hr := hconn.preconnected x v
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact Or.inl Reachable.rfl
  | @tail b c _ hbc ih =>
    by_cases he : s(b, c) = s(x, y)
    · rcases Sym2.eq_iff.mp he with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inr Reachable.rfl
      · exact Or.inl Reachable.rfl
    · have hadj : (G.deleteEdges {s(x, y)}).Adj b c := by
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨hbc, he⟩
      exact ih.imp (fun h => h.trans hadj.reachable) (fun h => h.trans hadj.reachable)

/-- `X` and `Y` partition the vertices of `G`, and `s(x, y)` is the only edge between them. -/
structure BridgeSplit (G : SimpleGraph V) (X Y : Set V) (x y : V) : Prop where
  /-- `Y` is the complement of `X`. -/
  mem_right_iff : ∀ v, v ∈ Y ↔ v ∉ X
  left_mem : x ∈ X
  right_mem : y ∈ Y
  adj : G.Adj x y
  /-- The bridge is the only edge from `X` to `Y`. -/
  eq_of_adj : ∀ ⦃u v⦄, G.Adj u v → u ∈ X → v ∈ Y → u = x ∧ v = y

/-- A bridge `s(x, y)` of a connected graph splits it into the components of `x` and `y` in
`G - s(x, y)`; both shores induce connected graphs. -/
theorem exists_bridgeSplit {G : SimpleGraph V} (hconn : G.Connected) {x y : V} (hadj : G.Adj x y)
    (hbr : G.IsBridge s(x, y)) :
    ∃ X Y : Set V, BridgeSplit G X Y x y ∧ (G.induce X).Connected ∧ (G.induce Y).Connected := by
  set G' := G.deleteEdges {s(x, y)} with hG'
  have hxy : ¬G'.Reachable x y := isBridge_iff.mp hbr
  have hmem : ∀ v w, v ∈ (G'.connectedComponentMk w).supp ↔ G'.Reachable v w := fun v w => by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  have hconnC : ∀ c : G'.ConnectedComponent, (G.induce c.supp).Connected := by
    intro c
    have hc : (G'.induce c.supp).Connected := c.connected_toSimpleGraph
    exact hc.mono fun a b hab => (deleteEdges_le {s(x, y)} : G' ≤ G) hab
  refine ⟨(G'.connectedComponentMk x).supp, (G'.connectedComponentMk y).supp,
    ⟨fun v => ?_, ConnectedComponent.connectedComponentMk_mem,
      ConnectedComponent.connectedComponentMk_mem, hadj, fun u v huv hu hv => ?_⟩,
    hconnC _, hconnC _⟩
  · rw [hmem, hmem]
    refine ⟨fun hvy hvx => hxy (hvx.symm.trans hvy), fun hvx => ?_⟩
    rcases reachable_deleteEdges_or hconn x y v with h | h
    · exact absurd h.symm hvx
    · exact h.symm
  · rw [hmem] at hu hv
    by_cases he : s(u, v) = s(x, y)
    · rcases Sym2.eq_iff.mp he with h | ⟨rfl, rfl⟩
      · exact h
      · exact absurd hu.symm hxy
    · have hadj' : G'.Adj u v := by
        rw [hG', deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨huv, he⟩
      exact absurd (hu.symm.trans (hadj'.reachable.trans hv)) hxy

namespace BridgeSplit

variable {G : SimpleGraph V} {X Y : Set V} {x y : V}

/-- The roles of the two shores can be exchanged. -/
theorem symm (h : BridgeSplit G X Y x y) : BridgeSplit G Y X y x where
  mem_right_iff v := by rw [h.mem_right_iff, not_not]
  left_mem := h.right_mem
  right_mem := h.left_mem
  adj := h.adj.symm
  eq_of_adj _ _ huv hu hv := (h.eq_of_adj huv.symm hv hu).symm

theorem cover (h : BridgeSplit G X Y x y) (v : V) : v ∈ X ∨ v ∈ Y := by
  rw [h.mem_right_iff]
  exact em _

theorem notMem_left (h : BridgeSplit G X Y x y) {v : V} (hv : v ∈ Y) : v ∉ X :=
  (h.mem_right_iff v).mp hv

theorem disjoint (h : BridgeSplit G X Y x y) : Disjoint X Y :=
  Set.disjoint_left.mpr fun _ hvX hvY => h.notMem_left hvY hvX

/-- A shore of a fragile graph is fragile: if deleting the edges of a cycle of the shore `X`
left it connected, then together with the connected shore `Y` and the untouched bridge, `G`
would stay connected. -/
theorem isFragile_induce_left (h : BridgeSplit G X Y x y) (hfrag : IsFragile G)
    (hY : (G.induce Y).Connected) : IsFragile (G.induce X) := by
  intro u p hp hconn
  let f := Embedding.induce (G := G) X
  have hedge : ∀ a b : V, s(a, b) ∈ (p.map f.toHom).edges → a ∈ X := by
    intro a b he
    have hw := Walk.fst_mem_support_of_mem_edges _ he
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨c, -, rfl⟩ := hw
    exact c.2
  refine hfrag _ (hp.map (f := f.toHom) f.injective)
    (connected_of_shores h.cover h.left_mem h.right_mem hconn hY ?_ ?_ ?_)
  · intro a b hab
    rw [deleteEdges_adj] at hab ⊢
    refine ⟨hab.1, fun hmem => hab.2 ?_⟩
    rw [Set.mem_ofPred_eq, Walk.edges_map] at hmem
    exact (List.mem_map_of_injective (Sym2.map.injective f.injective)).mp hmem
  · intro a b hab
    rw [deleteEdges_adj]
    exact ⟨hab, fun hmem => h.notMem_left a.2 (hedge a b hmem)⟩
  · rw [deleteEdges_adj]
    refine ⟨h.adj, fun hmem => h.notMem_left h.right_mem (hedge y x ?_)⟩
    rwa [Sym2.eq_swap]

/-- Tree–matching decompositions of the two shores combine, through the bridge, into a
tree–matching decomposition of `G`. -/
theorem hasTreeMatchingDecomposition [Finite V] (h : BridgeSplit G X Y x y)
    (hX : HasTreeMatchingDecomposition (G.induce X))
    (hY : HasTreeMatchingDecomposition (G.induce Y)) : HasTreeMatchingDecomposition G := by
  obtain ⟨TX, MX, hTXG, hTX, hMX, hdX, huX⟩ := hX
  obtain ⟨TY, MY, hTYG, hTY, hMY, hdY, huY⟩ := hY
  have hxy : x ≠ y := h.adj.ne
  set A := Sym2.map ((↑) : X → V) '' TX.edgeSet
  set B := Sym2.map ((↑) : Y → V) '' TY.edgeSet
  set C := Sym2.map ((↑) : X → V) '' MX.edgeSet
  set D := Sym2.map ((↑) : Y → V) '' MY.edgeSet
  let T : SimpleGraph V := TX.map (Function.Embedding.subtype (· ∈ X)) ⊔
    TY.map (Function.Embedding.subtype (· ∈ Y)) ⊔ edge x y
  let M : G.Subgraph := MX.map (Embedding.induce X).toHom ⊔ MY.map (Embedding.induce Y).toHom
  have hT : T.edgeSet = A ∪ B ∪ {s(x, y)} := by
    simp only [T, edgeSet_sup, edgeSet_map, edgeSet_edge_of_ne hxy]
    rfl
  have hM : M.edgeSet = C ∪ D := by
    simp only [M, Subgraph.edgeSet_sup, Subgraph.edgeSet_map]
    rfl
  have hTG : T ≤ G := by
    refine sup_le (sup_le ?_ ?_) ((edge_le_iff (G := G)).mpr (Or.inr h.adj))
    · intro u v huv
      obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp huv
      exact hTXG hab
    · intro u v huv
      obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp huv
      exact hTYG hab
  have hAB : Disjoint A B := disjoint_image_sym2Map_val h.disjoint _ _
  have hbX : ∀ {S : Set (Sym2 X)}, s(x, y) ∉ Sym2.map Subtype.val '' S := fun hb =>
    h.notMem_left h.right_mem (mem_of_mem_image_sym2Map_val hb (Sym2.mem_mk_right x y))
  have hbY : ∀ {S : Set (Sym2 Y)}, s(x, y) ∉ Sym2.map Subtype.val '' S := fun hb =>
    h.notMem_left (mem_of_mem_image_sym2Map_val hb (Sym2.mem_mk_left x y)) h.left_mem
  refine ⟨T, M, hTG, ?_, ?_, ?_, ?_⟩
  · rw [isTree_iff_connected_and_card]
    refine ⟨connected_of_shores h.cover h.left_mem h.right_mem hTX.connected hTY.connected
      (fun a b hab => Or.inl (Or.inl (map_adj_apply.mpr hab)))
      (fun a b hab => Or.inl (Or.inr (map_adj_apply.mpr hab)))
      (Or.inr ((edge_adj x y x y).mpr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩)), ?_⟩
    have hcardX := (isTree_iff_connected_and_card.mp hTX).2
    have hcardY := (isTree_iff_connected_and_card.mp hTY).2
    have hABb : Disjoint (A ∪ B) {s(x, y)} := by
      rw [Set.disjoint_singleton_right]
      rintro (hb | hb)
      · exact hbX hb
      · exact hbY hb
    have hAcard : A.ncard = TX.edgeSet.ncard :=
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
    have hBcard : B.ncard = TY.edgeSet.ncard :=
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
    have hV : Nat.card X + Nat.card Y = Nat.card V := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, show Y = Xᶜ from Set.ext h.mem_right_iff,
        Set.ncard_add_ncard_compl]
    rw [Nat.card_coe_set_eq] at hcardX hcardY ⊢
    rw [hT, Set.ncard_union_eq hABb (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hAB (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton, hAcard,
      hBcard]
    omega
  · refine (hMX.map _ (Embedding.induce (G := G) X).injective).sup
      (hMY.map _ (Embedding.induce (G := G) Y).injective)
      (Set.disjoint_left.mpr fun v hv hv' => ?_)
    obtain ⟨a, -, rfl⟩ := Subgraph.support_subset_verts _ hv
    obtain ⟨b, -, hb⟩ := Subgraph.support_subset_verts _ hv'
    have hab : (b : V) = a := hb
    exact h.notMem_left (hab ▸ b.2) a.2
  · rw [hT, hM]
    refine Set.disjoint_left.mpr fun e heT heM => ?_
    rcases heT with (heA | heB) | rfl
    · rcases heM with heC | heD
      · obtain ⟨e₁, he₁, rfl⟩ := heA
        obtain ⟨e₂, he₂, heq⟩ := heC
        cases Sym2.map.injective Subtype.val_injective heq
        exact Set.disjoint_left.mp hdX he₁ he₂
      · exact Set.disjoint_left.mp (disjoint_image_sym2Map_val h.disjoint _ _) heA heD
    · rcases heM with heC | heD
      · exact Set.disjoint_left.mp (disjoint_image_sym2Map_val h.disjoint _ _) heC heB
      · obtain ⟨e₁, he₁, rfl⟩ := heB
        obtain ⟨e₂, he₂, heq⟩ := heD
        cases Sym2.map.injective Subtype.val_injective heq
        exact Set.disjoint_left.mp hdY he₁ he₂
    · rcases heM with heC | heD
      · exact hbX heC
      · exact hbY heD
  · refine Set.Subset.antisymm (Set.union_subset (edgeSet_mono hTG) M.edgeSet_subset) ?_
    rw [hT, hM]
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      rw [mem_edgeSet] at he
      rcases h.cover u with hu | hu <;> rcases h.cover v with hv | hv
      · have hmem : s((⟨u, hu⟩ : X), ⟨v, hv⟩) ∈ TX.edgeSet ∪ MX.edgeSet := by
          rw [huX]
          exact he
        rcases hmem with hmem | hmem
        · exact Or.inl (Or.inl (Or.inl ⟨_, hmem, rfl⟩))
        · exact Or.inr (Or.inl ⟨_, hmem, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := h.eq_of_adj he hu hv
        exact Or.inl (Or.inr rfl)
      · obtain ⟨rfl, rfl⟩ := h.eq_of_adj he.symm hv hu
        exact Or.inl (Or.inr Sym2.eq_swap)
      · have hmem : s((⟨u, hu⟩ : Y), ⟨v, hv⟩) ∈ TY.edgeSet ∪ MY.edgeSet := by
          rw [huY]
          exact he
        rcases hmem with hmem | hmem
        · exact Or.inl (Or.inl (Or.inr ⟨_, hmem, rfl⟩))
        · exact Or.inr (Or.inr ⟨_, hmem, rfl⟩)

end BridgeSplit

end ThreeDecomposition

/-!
## Bridgeless fragile `{2,3}`-graphs
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

variable {V : Type u} [Fintype V]

/-- Theorem 2.2 rules out fragility: if `G` has a cycle edge-disjoint from a connected subgraph
`Q` and every vertex outside `Q` has degree at least three, then `G` is not fragile. -/
theorem not_isFragile_of_protectedCycle (hP : ProtectedCycleTheorem.{u}) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (Q : G.Subgraph) (hQ : Q.Connected)
    (hcyc : ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ ∀ e ∈ p.edges, e ∉ Q.edgeSet)
    (hdeg : ∀ x, x ∉ Q.verts → 3 ≤ G.degree x) : ¬IsFragile G := by
  classical
  intro hfrag
  obtain ⟨x, p, hp, -, hc⟩ := hP V G Q hconn hQ hcyc hdeg
  exact hfrag p hp hc

/-- A connected bridgeless fragile `{2,3}`-graph has at least two terminals. -/
theorem two_le_ncard_terminals (hP : ProtectedCycleTheorem.{u}) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hbridge : IsBridgeless G) (h23 : Is23Graph G)
    (hfrag : IsFragile G) : 2 ≤ (terminals G).ncard := by
  classical
  by_contra hk
  push Not at hk
  obtain ⟨v, hv⟩ : ∃ v : V, ∀ w ∈ terminals G, w = v := by
    rcases (terminals G).eq_empty_or_nonempty with h | ⟨s, hs⟩
    · obtain ⟨v⟩ := hconn.nonempty
      exact ⟨v, fun w hw => by simp [h] at hw⟩
    · exact ⟨s, fun w hw => (Set.ncard_le_one (Set.toFinite _)).mp (by omega) w hw s hs⟩
  obtain ⟨w, hvw⟩ : ∃ w, G.Adj v w := by
    rw [← degree_pos_iff_exists_adj]
    rcases h23 v with h | h <;> omega
  obtain ⟨x, p, hp, -⟩ := hbridge.exists_cycle_mem (e := s(v, w)) hvw
  refine not_isFragile_of_protectedCycle hP hconn (G.singletonSubgraph v)
    Subgraph.singletonSubgraph_connected ⟨x, p, hp, fun e _ he => ?_⟩ (fun z hz => ?_) hfrag
  · induction e using Sym2.ind with
    | h a b => simp at he
  · rw [singletonSubgraph_verts, Set.mem_singleton_iff] at hz
    rcases h23 z with h | h
    · exact absurd (hv z h) hz
    · omega

/-- Theorem 1.4 for a connected bridgeless fragile `{2,3}`-graph, given the conclusion of
Theorem 1.3 for it: the residual graph of the terminal-selection matching is a spanning tree. -/
theorem hasTreeMatchingDecomposition_of_terminalSelection (hP : ProtectedCycleTheorem.{u})
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hbridge : IsBridgeless G)
    (h23 : Is23Graph G) (hfrag : IsFragile G)
    (hTS : 2 ≤ (terminals G).ncard → TerminalSelectionStatement G (terminals G)) :
    HasTreeMatchingDecomposition G := by
  classical
  obtain ⟨M, hM, -, c₀, hS, -, htree, hcyc⟩ :=
    (hTS (two_le_ncard_terminals hP hconn hbridge h23 hfrag)).exists_residual_tree_component
  have hHG : deletedMatching G M ≤ G := deleteEdges_le _
  have hall : ∀ c : (deletedMatching G M).ConnectedComponent, c = c₀ := by
    intro c
    by_contra hc
    obtain ⟨hcycles, hne⟩ := hcyc c hc
    let v₀ : c := ⟨c.out, c.out_eq⟩
    obtain ⟨q, hq, -⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := (componentGraph (deletedMatching G M) c).connectedComponentMk v₀)
      ConnectedComponent.connectedComponentMk_mem (hne v₀)
    let f : componentGraph (deletedMatching G M) c →g G :=
      (Hom.ofLE hHG).comp c.toSimpleGraph_hom
    have hf : Function.Injective f := Subtype.val_injective
    have hsupp : ∀ w ∈ (q.map f).support, w ∈ c.supp := by
      intro w hw
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨a, -, rfl⟩ := hw
      exact a.2
    have hQ : ((⊤ : G.Subgraph).induce c₀.supp).Connected := by
      rw [← connected_induce_iff]
      have h₀ : ((deletedMatching G M).induce c₀.supp).Connected := c₀.connected_toSimpleGraph
      exact h₀.mono fun a b hab => hHG hab
    refine not_isFragile_of_protectedCycle hP hconn _ hQ
      ⟨_, q.map f, hq.map hf, fun e he heQ => ?_⟩ (fun z hz => ?_) hfrag
    · induction e using Sym2.ind with
      | h a b =>
        have ha : a ∈ c₀.supp := ((⊤ : G.Subgraph).induce c₀.supp).edge_vert heQ
        exact hc (ConnectedComponent.eq_of_common_vertex
          (hsupp a (Walk.fst_mem_support_of_mem_edges _ he)) ha)
    · rcases h23 z with h | h
      · exact absurd (hS h) hz
      · omega
  have hmem : ∀ v, v ∈ c₀.supp := fun v =>
    (ConnectedComponent.mem_supp_iff _ _).mpr (hall _)
  have hHconn : (deletedMatching G M).Connected := by
    obtain ⟨v⟩ := hconn.nonempty
    exact (connected_iff_exists_forall_reachable _).mpr
      ⟨v, fun w => ConnectedComponent.exact ((hall _).trans (hall _).symm)⟩
  let e : deletedMatching G M ↪g componentGraph (deletedMatching G M) c₀ :=
    { toFun := fun v => ⟨v, hmem v⟩
      inj' := fun a b hab => congrArg Subtype.val hab
      map_rel_iff' := Iff.rfl }
  have hHedge : (deletedMatching G M).edgeSet = G.edgeSet \ M.edgeSet := edgeSet_deleteEdges _
  refine ⟨deletedMatching G M, M, hHG, ⟨hHconn, htree.isAcyclic.embedding e⟩, hM, ?_, ?_⟩
  · rw [hHedge]
    exact Set.disjoint_sdiff_left
  · rw [hHedge]
    exact Set.sdiff_union_of_subset M.edgeSet_subset

end ThreeDecomposition

/-!
## Assembly of Theorem 1.4 (`fragileDecompositionTheorem_of_protectedCycle`)
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

/-- A tree is its own decomposition, with the empty matching. -/
theorem hasTreeMatchingDecomposition_of_isTree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) :
    HasTreeMatchingDecomposition G :=
  ⟨G, ⊥, le_rfl, hG, fun _ hv => absurd hv (by simp), by simp, by simp⟩

section

variable {V : Type u} [Fintype V]

/-- Theorem 1.4, core case: a connected bridgeless fragile `{2,3}`-graph has a tree–matching
decomposition. -/
theorem hasTreeMatchingDecomposition_of_isBridgeless (hP : ProtectedCycleTheorem.{u})
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hbridge : IsBridgeless G)
    (h23 : Is23Graph G) (hfrag : IsFragile G) : HasTreeMatchingDecomposition G := by
  classical
  exact hasTreeMatchingDecomposition_of_terminalSelection hP hconn hbridge h23 hfrag
    (terminal_selection G hconn hbridge h23)

/-- A connected bridgeless subcubic graph with a cycle has all degrees two or three. -/
theorem is23Graph_of_isBridgeless {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hbridge : IsBridgeless G) (hcyc : ¬G.IsAcyclic) (hsub : IsSubcubic G) : Is23Graph G := by
  have : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hcyc IsAcyclic.of_subsingleton
  intro v
  have hpos := hconn.preconnected.degree_pos_of_nontrivial v
  have hne : G.degree v ≠ 1 := by
    intro h1
    obtain ⟨w, hvw, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp h1
    have hr := hbridge (e := s(v, w)) hvw
    rw [isBridge_iff, not_not] at hr
    obtain ⟨p⟩ := hr
    cases p with
    | nil => exact hvw.ne rfl
    | cons h _ =>
      rw [deleteEdges_adj, Set.mem_singleton_iff] at h
      exact h.2 (by rw [huniq _ h.1])
  have := hsub v
  omega

end

/-- Theorem 1.4 for graphs on `n` vertices, by strong induction on `n`. -/
theorem hasTreeMatchingDecomposition_of_card (hP : ProtectedCycleTheorem.{u}) (n : ℕ) :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.Connected → IsFragile G → IsSubcubic G →
        HasTreeMatchingDecomposition G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ G _ hn hconn hfrag hsub
  classical
  by_cases hacyc : G.IsAcyclic
  · exact hasTreeMatchingDecomposition_of_isTree ⟨hconn, hacyc⟩
  by_cases hbridge : IsBridgeless G
  · exact hasTreeMatchingDecomposition_of_isBridgeless hP hconn hbridge
      (is23Graph_of_isBridgeless hconn hbridge hacyc hsub) hfrag
  obtain ⟨⟨x, y⟩, hxy, hbr⟩ : ∃ e, e ∈ G.edgeSet ∧ G.IsBridge e := by
    simpa [IsBridgeless] using hbridge
  obtain ⟨X, Y, h, hX, hY⟩ := exists_bridgeSplit hconn hxy hbr
  refine h.hasTreeMatchingDecomposition ?_ ?_
  · exact ih _ (hn ▸ Fintype.card_subtype_lt (h.notMem_left h.right_mem)) X (G.induce X) rfl
      hX (h.isFragile_induce_left hfrag hY) (hsub.induce X)
  · exact ih _ (hn ▸ Fintype.card_subtype_lt (h.symm.notMem_left h.left_mem)) Y (G.induce Y) rfl
      hY (h.symm.isFragile_induce_left hfrag hX) (hsub.induce Y)

/-- Theorem 1.4 from Theorem 2.2: every finite connected simple fragile subcubic graph has an
edge partition into a spanning tree and a matching. -/
theorem fragileDecompositionTheorem_of_protectedCycle (hP : ProtectedCycleTheorem.{u}) :
    FragileDecompositionTheorem.{u} :=
  fun V _ _ G _ hconn hfrag hsub =>
    hasTreeMatchingDecomposition_of_card hP _ V G rfl hconn hfrag hsub

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/ProtectedCycle.lean
section

/-!
# Removable cycles avoiding a connected subgraph (Theorem 2.2)

This module proves Theorem 2.2 of the paper (`protectedCycleTheorem`, due to Borse and Waphare):
if `G` is a finite connected simple graph, `Q` is a connected subgraph, `G` contains a cycle
edge-disjoint from `Q`, and every vertex outside `Q` has degree at least three, then `G` contains
a cycle `C` edge-disjoint from `Q` such that `G - E(C)` is connected.

## Walk, cycle and forest helpers
-/

namespace ThreeDecomposition

open SimpleGraph

variable {V : Type*}

/-- A longest path of a finite acyclic graph with at least one edge is nontrivial, and each of
its endpoints is adjacent only to its neighbour on the path. -/
theorem exists_isPath_forall_adj_eq_of_isAcyclic [Finite V] {K : SimpleGraph V}
    (hK : K.IsAcyclic) {a b : V} (hab : K.Adj a b) :
    ∃ (u v : V) (p : K.Walk u v), p.IsPath ∧ ¬p.Nil ∧
      (∀ w, K.Adj u w → w = p.snd) ∧ (∀ w, K.Adj v w → w = p.penultimate) := by
  have : Nonempty V := ⟨a⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length K
  have hnil : ¬p.Nil := by
    intro h
    have := hmax a b (Walk.cons hab Walk.nil) (Walk.IsPath.nil.cons (by simp [hab.ne]))
    rw [← Walk.length_eq_zero_iff] at h
    simp [h] at this
  refine ⟨u, v, p, hp, hnil, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · refine hK.eq_snd_of_adj_start hp hw ?_
    by_contra hws
    have := hmax _ _ (p.cons hw.symm) (hp.cons hws)
    simp at this
  · refine hK.eq_penultimate_of_adj_end hp hw ?_
    by_contra hws
    have := hmax _ _ (p.concat hw) (hp.concat hws hw)
    simp at this

variable {G : SimpleGraph V}

/-- Two vertices of a cycle `C` are joined by a walk all of whose edges are edges of `C`
different from a prescribed edge `e` of `C`. -/
theorem exists_walk_forall_mem_edges_of_isCycle {x u v : V} {C : G.Walk x x} (hC : C.IsCycle)
    {e : Sym2 V} (he : e ∈ C.edges) (hu : u ∈ C.support) (hv : v ∈ C.support) :
    ∃ q : G.Walk u v, ∀ f ∈ q.edges, f ∈ C.edges ∧ f ≠ e := by
  classical
  set R := G.deleteEdges {f | f ∉ C.edges} with hR
  have hCR : ∀ f ∈ C.edges, f ∈ R.edgeSet := fun f hf ↦ by
    rw [hR, edgeSet_deleteEdges]
    exact ⟨C.edges_subset_edgeSet hf, by simpa using hf⟩
  set C₀ := C.transfer R hCR with hC₀
  have hnb : ¬R.IsBridge e := fun hb ↦
    hb.notMem_edges_of_isCycle (hC.transfer hCR) (by rwa [Walk.edges_transfer])
  have hsupp : ∀ y ∈ C.support, R.Reachable y x := fun y hy ↦
    ⟨C₀.dropUntil y (by rw [hC₀, Walk.support_transfer]; exact hy)⟩
  obtain ⟨q⟩ := reachable_deleteEdges_of_not_isBridge' ((hsupp u hu).trans (hsupp v hv).symm) hnb
  refine ⟨q.mapLe ((deleteEdges_le _).trans (deleteEdges_le _)), fun f hf ↦ ?_⟩
  rw [Walk.edges_mapLe_eq_edges] at hf
  have hfR := q.edges_subset_edgeSet hf
  rw [edgeSet_deleteEdges, hR, edgeSet_deleteEdges] at hfR
  exact ⟨by simpa using hfR.1.2, by simpa using hfR.2⟩

/-- A vertex all of whose edges are edges of a cycle has degree at most two. -/
theorem degree_le_two_of_forall_adj_mem_edges {x w : V} [Fintype (G.neighborSet w)]
    {C : G.Walk x x} (hC : C.IsCycle) (h : ∀ b, G.Adj w b → s(w, b) ∈ C.edges) :
    G.degree w ≤ 2 := by
  by_cases hwC : w ∈ C.support
  · have hle : G.neighborSet w ⊆ C.toSubgraph.neighborSet w := fun b hb ↦
      Walk.adj_toSubgraph_iff_mem_edges.mpr (h b hb)
    have h2 := hC.ncard_neighborSet_toSubgraph_eq_two hwC
    have := Set.ncard_le_ncard hle (Set.finite_of_ncard_ne_zero (by omega))
    rwa [h2, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at this
  · by_contra! hw
    obtain ⟨b, hb⟩ := G.degree_pos_iff_exists_adj w |>.mp (by omega)
    exact hwC (C.fst_mem_support_of_mem_edges (h b hb))

end ThreeDecomposition

/-!
## Connectivity of `G - E(C)`

Let `H` be a connected subgraph of `G` such that every vertex outside `H` has degree at least
three, let `C` be a cycle edge-disjoint from `H`, and let `e` be an edge of `C` such that
`F - e` is a forest, where `F = G - E(H)`.  Then `G - E(C)` is connected
(`connected_deleteEdges_of_isAcyclic`).
-/

namespace ThreeDecomposition

open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `C` is a cycle edge-disjoint from a connected subgraph `H`, every vertex outside `H` has
degree at least three, and deleting an edge `e` of `C` from the spanning graph of the edges
outside `H` leaves a forest, then deleting the edges of `C` from `G` leaves a connected graph. -/
theorem connected_deleteEdges_of_isAcyclic {H : G.Subgraph} (hH : H.Connected)
    (hdeg : ∀ x, x ∉ H.verts → 3 ≤ G.degree x)
    {x : V} {C : G.Walk x x} (hC : C.IsCycle) (hCH : ∀ f ∈ C.edges, f ∉ H.edgeSet)
    {e : Sym2 V} (he : e ∈ C.edges)
    (hacyc : (G.deleteEdges (H.edgeSet ∪ {e})).IsAcyclic) :
    (G.deleteEdges {f | f ∈ C.edges}).Connected := by
  classical
  set G' := G.deleteEdges {f | f ∈ C.edges} with hG'
  set Fe := G.deleteEdges (H.edgeSet ∪ {e}) with hFe
  obtain ⟨q₀, hq₀⟩ := hH.nonempty
  have hHG' : ∀ ⦃a b : V⦄, H.Adj a b → G'.Adj a b := fun a b h ↦
    deleteEdges_adj.mpr ⟨H.adj_sub h, fun hm ↦ hCH _ hm (H.mem_edgeSet.mpr h)⟩
  have hHreach : ∀ q ∈ H.verts, G'.Reachable q q₀ := fun q hq ↦
    (hH ⟨q, hq⟩ ⟨q₀, hq₀⟩).map ⟨Subtype.val, fun h ↦ hHG' h⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨q₀, fun w ↦ ?_⟩
  by_contra hw
  replace hw : ¬G'.Reachable w q₀ := fun h ↦ hw h.symm
  let K : SimpleGraph V :=
    { Adj := fun a b ↦ G'.Adj a b ∧ ¬G'.Reachable a q₀
      symm := ⟨fun a b h ↦ ⟨h.1.symm, fun hb ↦ h.2 (h.1.reachable.trans hb)⟩⟩
      loopless := ⟨fun a h ↦ G'.loopless.irrefl a h.1⟩ }
  have hKG' : K ≤ G' := fun a b h ↦ h.1
  have hKFe : K ≤ Fe := by
    intro a b ⟨hab, ha⟩
    rw [hG', deleteEdges_adj] at hab
    refine deleteEdges_adj.mpr ⟨hab.1, ?_⟩
    rintro (h | h)
    · exact ha (hHreach a (H.mem_edgeSet.mp h).fst_mem)
    · exact hab.2 ((Set.mem_singleton_iff.mp h) ▸ he)
  obtain ⟨b, hwb⟩ : ∃ b, K.Adj w b := by
    by_contra! hno
    have h2 := degree_le_two_of_forall_adj_mem_edges hC fun b hb ↦ by
      by_contra hm
      exact hno b ⟨deleteEdges_adj.mpr ⟨hb, hm⟩, hw⟩
    have h3 := hdeg w fun h ↦ hw (hHreach w h)
    omega
  obtain ⟨u, v, p, hp, hnil, hu, hv⟩ :=
    exists_isPath_forall_adj_eq_of_isAcyclic (hacyc.anti hKFe) hwb
  have hend : ∀ y z, K.Adj y z → (∀ t, K.Adj y t → t = z) → y ∈ C.support := by
    intro y z hyz huniq
    by_contra hy
    have hy3 : 3 ≤ G.degree y := hdeg y fun h ↦ hyz.2 (hHreach y h)
    have hsub : G.neighborFinset y ⊆ {z} := by
      intro t ht
      rw [mem_neighborFinset] at ht
      rw [Finset.mem_singleton]
      exact huniq t
        ⟨deleteEdges_adj.mpr ⟨ht, fun hm ↦ hy (C.fst_mem_support_of_mem_edges hm)⟩, hyz.2⟩
    have := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, Finset.card_singleton] at this
    omega
  obtain ⟨q, hq⟩ := exists_walk_forall_mem_edges_of_isCycle hC he
    (hend u p.snd (p.adj_snd hnil) hu) (hend v p.penultimate (p.adj_penultimate hnil).symm hv)
  have hqFe : ∀ f ∈ q.edges, f ∈ Fe.edgeSet := fun f hf ↦ by
    rw [hFe, edgeSet_deleteEdges]
    refine ⟨q.edges_subset_edgeSet hf, ?_⟩
    rintro (h | h)
    · exact hCH f (hq f hf).1 h
    · exact (hq f hf).2 h
  have hpq : (⟨p.mapLe hKFe, hp.mapLe hKFe⟩ : Fe.Path u v) = (q.transfer Fe hqFe).toPath :=
    (hacyc.subsingleton_path u v).elim _ _
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil p.edges (by rwa [Ne, Walk.edges_eq_nil])
  have hfC : f ∉ C.edges := by
    have := edgeSet_mono hKG' (p.edges_subset_edgeSet hf)
    rw [hG', edgeSet_deleteEdges] at this
    exact this.2
  have hfq : f ∈ (q.transfer Fe hqFe).toPath.1.edges := by
    rw [← hpq, Walk.edges_mapLe_eq_edges]
    exact hf
  have := Walk.edges_toPath_subset_edges _ hfq
  rw [Walk.edges_transfer] at this
  exact hfC (hq f this).1

end ThreeDecomposition

/-!
## Proof of Theorem 2.2 (`protectedCycleTheorem`)

Among the connected subgraphs `H ⊇ Q` whose edge-complement contains a cycle, choose a maximal
one.  A cycle `C` in the edge-complement passes through an edge `e` leaving `H`, and maximality
makes `F - e` a forest; `connected_deleteEdges_of_isAcyclic` then shows that `G - E(C)` is
connected.
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

variable {V : Type*} {G : SimpleGraph V}

/-- If `G` is connected and has a cycle edge-disjoint from a connected subgraph `H`, then some
edge of `G` outside `H` has an endpoint in `H`. -/
theorem exists_adj_mem_verts_notMem_edgeSet {H : G.Subgraph} (hG : G.Connected)
    (hH : H.Connected) {y : V} {c : G.Walk y y} (hc : c.IsCycle)
    (hcH : ∀ f ∈ c.edges, f ∉ H.edgeSet) :
    ∃ a b, G.Adj a b ∧ a ∈ H.verts ∧ s(a, b) ∉ H.edgeSet := by
  by_cases hy : y ∈ H.verts
  · exact ⟨y, c.snd, c.adj_snd hc.not_nil, hy, hcH _ (Walk.mk_start_snd_mem_edges hc.not_nil)⟩
  · obtain ⟨q₀, hq₀⟩ := hH.nonempty
    obtain ⟨d, -, hd₁, hd₂⟩ := (hG.preconnected q₀ y).some.exists_boundary_dart H.verts hq₀ hy
    exact ⟨d.fst, d.snd, d.adj, hd₁, fun h ↦ hd₂ (H.mem_edgeSet.mp h).snd_mem⟩

/-- **Theorem 2.2** (Borse–Waphare).  Let `G` be a connected finite simple graph and `Q` a
connected subgraph.  If `G` has a cycle edge-disjoint from `Q` and every vertex outside `Q` has
degree at least three, then `G` has a cycle `C` edge-disjoint from `Q` such that `G - E(C)` is
connected. -/
theorem protectedCycleTheorem : ProtectedCycleTheorem.{u} := by
  intro V _ _ G _ Q hG hQ ⟨x, C, hC, hCQ⟩ hdeg
  obtain ⟨H, hQH, hHmax⟩ := Finite.exists_le_maximal
    (p := fun H : G.Subgraph ↦ Q ≤ H ∧ H.Connected ∧
      ∃ (y : V) (c : G.Walk y y), c.IsCycle ∧ ∀ f ∈ c.edges, f ∉ H.edgeSet)
    ⟨le_rfl, hQ, x, C, hC, hCQ⟩
  obtain ⟨-, hHconn, y, c, hc, hcH⟩ := hHmax.prop
  have hM : ∀ a b (hab : G.Adj a b), a ∈ H.verts → s(a, b) ∉ H.edgeSet →
      ∀ (z : V) (c' : G.Walk z z), c'.IsCycle → (∀ f ∈ c'.edges, f ∉ H.edgeSet) →
        s(a, b) ∈ c'.edges := by
    intro a b hab ha hnot z c' hc' hc'H
    by_contra hmem
    have hle := hHmax.le_of_ge (y := H ⊔ G.subgraphOfAdj hab)
      ⟨hQH.trans le_sup_left,
        Subgraph.connected_sup hHconn.preconnected
          (Subgraph.subgraphOfAdj_connected hab).preconnected ⟨a, ha, by simp⟩,
        z, c', hc', fun f hf hfH ↦ by
          rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj] at hfH
          rcases hfH with hfH | hfH
          · exact hc'H f hf hfH
          · exact hmem (Set.mem_singleton_iff.mp hfH ▸ hf)⟩
      le_sup_left
    exact hnot (Subgraph.edgeSet_mono hle (by simp))
  obtain ⟨a, b, hab, ha, hnot⟩ := exists_adj_mem_verts_notMem_edgeSet hG hHconn hc hcH
  refine ⟨y, c, hc, fun f hf hfQ ↦ hcH f hf (Subgraph.edgeSet_mono hQH hfQ), ?_⟩
  refine connected_deleteEdges_of_isAcyclic hHconn (fun z hz ↦ hdeg z fun h ↦ hz (hQH.1 h))
    hc hcH (hM a b hab ha hnot y c hc hcH) fun z c' hc' ↦ ?_
  have hc'G : ∀ f ∈ c'.edges, f ∈ G.edgeSet ∧ f ∉ H.edgeSet ∪ {s(a, b)} := fun f hf ↦ by
    have h := c'.edges_subset_edgeSet hf
    rw [edgeSet_deleteEdges] at h
    exact h
  have := hM a b hab ha hnot z (c'.mapLe (deleteEdges_le _)) (hc'.mapLe _)
    fun f hf hfH ↦ (hc'G f (by rwa [Walk.edges_mapLe_eq_edges] at hf)).2 (Or.inl hfH)
  rw [Walk.edges_mapLe_eq_edges] at this
  exact (hc'G _ this).2 (Or.inr rfl)

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/Multigraph/Theory.lean
section

/-!
# Loopless multigraphs: Corollary 1.5, 2DC and 3DC

This module develops the theory of `LooplessMultigraph` (Section 4 of the paper):
* **Basic API**: degrees, handshake identity, spanning trees, and cycles of length two.
* **Parallel-edge reduction**: deleting one edge `f` of a parallel pair `{e, f}` in a connected
  fragile subcubic multigraph preserves connectivity and fragility, and makes all remaining edges
  incident with the ends of `e` bridges (`parallel_diff_hypotheses`, `parallel_extend`).
* **Corollary 1.5** (`LooplessMultigraph.exists_isSpanningTree_isMatching`): extends Theorem 1.4
  to loopless multigraphs by strong induction on the number of edges.
* **Corollary 4.1 (2DC) and Theorem 1.2 (3DC)**:
  `twoDecompositionConjecture_of_fragileDecomposition` and
  `threeDecompositionConjecture_of_fragileDecomposition`.

## Basic API for loopless multigraphs
-/

namespace ThreeDecomposition

open SimpleGraph

namespace LooplessMultigraph

variable {V E : Type*}

section Reachability

variable {H K : SimpleGraph V}

theorem reachable_of_forall_adj {a b : V} (h : H.Reachable a b)
    (hHK : ∀ x y, H.Adj x y → K.Reachable x y) : K.Reachable a b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hHK _ _ hadj).trans ih

theorem connected_of_forall_adj (h : H.Connected)
    (hHK : ∀ x y, H.Adj x y → K.Reachable x y) : K.Connected :=
  (connected_iff K).2
    ⟨fun _ _ => reachable_of_forall_adj (h.preconnected _ _) hHK, h.nonempty⟩

theorem mem_of_reachable_of_closed {P : Set V} (hP : ∀ x y, K.Adj x y → x ∈ P → y ∈ P)
    {a b : V} (h : K.Reachable a b) (ha : a ∈ P) : b ∈ P := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hP _ _ hadj ha)

theorem reachable_of_mem_support {x z y : V} (p : H.Walk x z)
    (hK : ∀ d ∈ p.edges, d ∈ K.edgeSet) (hy : y ∈ p.support) : K.Reachable x y := by
  induction p with
  | nil =>
    rw [Walk.mem_support_nil_iff] at hy
    rw [hy]
  | cons h q ih =>
    rw [Walk.support_cons, List.mem_cons] at hy
    simp only [Walk.edges_cons, List.mem_cons, forall_eq_or_imp] at hK
    rcases hy with rfl | hy
    · rfl
    · exact (Adj.reachable hK.1).trans (ih hK.2 hy)

end Reachability

variable (G : LooplessMultigraph V E)

theorem exists_ends_eq (e : E) : ∃ a b, a ≠ b ∧ G.ends e = s(a, b) := by
  have h := G.loopless e
  generalize G.ends e = z at h ⊢
  induction z using Sym2.ind with
  | _ a b => exact ⟨a, b, fun hab => h (Sym2.mk_isDiag_iff.2 hab), rfl⟩

theorem ne_of_ends_eq {e : E} {a b : V} (h : G.ends e = s(a, b)) : a ≠ b := fun hab =>
  G.loopless e (h ▸ Sym2.mk_isDiag_iff.2 hab)

theorem adjGraph_adj {F : Set E} {u v : V} :
    (G.adjGraph F).Adj u v ↔ ∃ e ∈ F, G.ends e = s(u, v) :=
  Iff.rfl

theorem adjGraph_mono {F F' : Set E} (h : F ⊆ F') : G.adjGraph F ≤ G.adjGraph F' :=
  fun _ _ ⟨e, he, hee⟩ => ⟨e, h he, hee⟩

theorem edgeSet_adjGraph (F : Set E) : (G.adjGraph F).edgeSet = G.ends '' F := by
  ext d
  induction d using Sym2.ind with
  | _ a b => exact Iff.rfl

theorem ends_mem_edgeSet {F : Set E} {e : E} (he : e ∈ F) :
    G.ends e ∈ (G.adjGraph F).edgeSet := by
  rw [edgeSet_adjGraph]
  exact Set.mem_image_of_mem _ he

theorem reachable_of_mem_ends {F : Set E} {e : E} (he : e ∈ F) {u v : V}
    (hu : u ∈ G.ends e) (hv : v ∈ G.ends e) : (G.adjGraph F).Reachable u v := by
  by_cases huv : u = v
  · rw [huv]
  · exact Adj.reachable ⟨e, he, (Sym2.mem_and_mem_iff huv).1 ⟨hu, hv⟩⟩

theorem incidentIn_mono {F F' : Set E} (h : F ⊆ F') (v : V) :
    G.incidentIn F v ⊆ G.incidentIn F' v :=
  fun _ he => ⟨h he.1, he.2⟩

theorem incidentIn_union (F F' : Set E) (v : V) :
    G.incidentIn (F ∪ F') v = G.incidentIn F v ∪ G.incidentIn F' v := by
  ext e
  simp only [incidentIn, Set.mem_union, Set.mem_ofPred_eq]
  tauto

theorem incidentIn_univ (v : V) : G.incidentIn Set.univ v = {e | v ∈ G.ends e} := by
  ext e
  simp [incidentIn]

theorem degree_eq (v : V) : G.degree v = (G.incidentIn Set.univ v).ncard :=
  rfl

/-- The end of `e` other than `v` (an arbitrary value if `v` is not an end of `e`). -/
noncomputable def otherEnd (e : E) (v : V) : V :=
  haveI := Classical.dec (v ∈ G.ends e)
  if h : v ∈ G.ends e then Sym2.Mem.other h else v

theorem ends_eq_otherEnd {e : E} {v : V} (h : v ∈ G.ends e) :
    G.ends e = s(v, G.otherEnd e v) := by
  simp only [otherEnd, h, ↓reduceDIte, Sym2.other_spec]

theorem image_otherEnd_incidentIn (F : Set E) (v : V) :
    (G.otherEnd · v) '' G.incidentIn F v = (G.adjGraph F).neighborSet v := by
  ext w
  constructor
  · rintro ⟨e, ⟨he, hve⟩, rfl⟩
    exact ⟨e, he, G.ends_eq_otherEnd hve⟩
  · rintro ⟨e, he, hew⟩
    have hve : v ∈ G.ends e := hew ▸ Sym2.mem_mk_left v w
    refine ⟨e, ⟨he, hve⟩, ?_⟩
    rw [← Sym2.congr_right, ← G.ends_eq_otherEnd hve, hew]

theorem ncard_neighborSet_le [Finite E] (F : Set E) (v : V) :
    ((G.adjGraph F).neighborSet v).ncard ≤ (G.incidentIn F v).ncard := by
  rw [← G.image_otherEnd_incidentIn]
  exact Set.ncard_image_le

theorem ncard_incidentIn_eq {F : Set E} (hF : Set.InjOn G.ends F) (v : V) :
    (G.incidentIn F v).ncard = ((G.adjGraph F).neighborSet v).ncard := by
  rw [← G.image_otherEnd_incidentIn, Set.InjOn.ncard_image]
  rintro e ⟨he, hve⟩ f ⟨hf, hvf⟩ hef
  refine hF he hf ?_
  rw [G.ends_eq_otherEnd hve, G.ends_eq_otherEnd hvf]
  exact congrArg _ hef

theorem degree_adjGraph_le [Fintype V] [Finite E] (F : Set E)
    [DecidableRel (G.adjGraph F).Adj] (v : V) :
    (G.adjGraph F).degree v ≤ (G.incidentIn F v).ncard := by
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact G.ncard_neighborSet_le F v

/-- The handshake identity: every edge has exactly two ends. -/
theorem sum_degree [Fintype V] [Fintype E] : ∑ v, G.degree v = 2 * Fintype.card E := by
  classical
  have h1 : ∀ v, G.degree v = (Finset.univ.bipartiteAbove (fun v e => v ∈ G.ends e) v).card := by
    intro v
    rw [degree_eq, incidentIn_univ, Set.ncard_eq_toFinset_card']
    congr 1
    ext e
    simp [Finset.bipartiteAbove]
  have h2 : ∀ e, (Finset.univ.bipartiteBelow (fun v e => v ∈ G.ends e) e).card = 2 := by
    intro e
    obtain ⟨a, b, hab, he⟩ := G.exists_ends_eq e
    have : Finset.univ.bipartiteBelow (fun v e => v ∈ G.ends e) e = {a, b} := by
      ext x
      simp [Finset.bipartiteBelow, he]
    rw [this, Finset.card_pair hab]
  simp_rw [h1]
  rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  simp [h2, mul_comm]

/-- A spanning tree has one edge fewer than there are vertices. -/
theorem IsSpanningTree.ncard_add_one [Finite V] {G : LooplessMultigraph V E} {T : Set E}
    (hT : G.IsSpanningTree T) : T.ncard + 1 = Nat.card V := by
  have h := ((isTree_iff_connected_and_card).1 hT.2).2
  rwa [Nat.card_coe_set_eq, edgeSet_adjGraph, hT.1.ncard_image] at h

theorem IsSpanningTree.connected {G : LooplessMultigraph V E} {T : Set E}
    (hT : G.IsSpanningTree T) : (G.adjGraph T).Connected :=
  hT.2.connected

theorem isTwoRegular_empty : G.IsTwoRegular ∅ := fun v => Or.inl (by simp [incidentIn])

/-- Two distinct parallel edges form a cycle. -/
theorem isCycle_pair {e f : E} (hef : e ≠ f) (h : G.ends e = G.ends f) :
    G.IsCycle {e, f} := by
  refine ⟨⟨e, Set.mem_insert _ _⟩, fun v => ?_, fun u v ⟨g, hg, hug⟩ ⟨g', hg', hvg'⟩ => ?_⟩
  · by_cases hv : v ∈ G.ends e
    · right
      have : G.incidentIn {e, f} v = {e, f} := by
        ext g
        simp only [incidentIn, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hv⟩
          · exact ⟨Or.inr rfl, h ▸ hv⟩
      rw [this, Set.ncard_pair hef]
    · left
      have : G.incidentIn {e, f} v = ∅ := by
        ext g
        simp only [incidentIn, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro (rfl | rfl)
        · exact hv
        · exact h ▸ hv
      rw [this, Set.ncard_empty]
  · have hends : ∀ g ∈ ({e, f} : Set E), G.ends g = G.ends e := by
      rintro g (rfl | rfl)
      · rfl
      · exact h.symm
    exact G.reachable_of_mem_ends (Set.mem_insert e {f}) (hends g hg ▸ hug)
      (hends g' hg' ▸ hvg')

/-- The spanning subgraph with edge set `S` is fragile: deleting the edges of any cycle
contained in `S` disconnects it. -/
def IsFragileOn (S : Set E) : Prop :=
  ∀ D ⊆ S, G.IsCycle D → ¬(G.adjGraph (S \ D)).Connected

theorem isFragileOn_univ_iff : G.IsFragileOn Set.univ ↔ G.IsFragile := by
  simp only [IsFragileOn, IsFragile, Set.subset_univ, true_imp_iff, Set.compl_eq_univ_sdiff]

theorem IsFragileOn.mono {G : LooplessMultigraph V E} {S S' : Set E} (h : G.IsFragileOn S)
    (hS : S' ⊆ S) :
    G.IsFragileOn S' := fun D hD hcyc hconn =>
  h D (hD.trans hS) hcyc (hconn.mono (G.adjGraph_mono (Set.sdiff_subset_sdiff_left hS)))

end LooplessMultigraph

end ThreeDecomposition

/-!
## Removing one edge of a parallel pair
-/

namespace ThreeDecomposition

open SimpleGraph

namespace LooplessMultigraph

variable {V E : Type*} (G : LooplessMultigraph V E)

theorem adjGraph_diff_singleton_of_ends_eq {S : Set E} {e f : E} (he : e ∈ S) (hef : e ≠ f)
    (hends : G.ends e = G.ends f) : G.adjGraph (S \ {f}) = G.adjGraph S := by
  refine le_antisymm (G.adjGraph_mono Set.sdiff_subset) fun x y ⟨g, hg, hgxy⟩ => ?_
  by_cases hgf : g = f
  · subst hgf
    exact ⟨e, ⟨he, hef⟩, hends.trans hgxy⟩
  · exact ⟨g, ⟨hg, hgf⟩, hgxy⟩

variable {G} {S : Set E} {e f : E}

/-- The ends of a parallel pair are separated by deleting the pair. -/
theorem not_reachable_diff_pair (hconn : (G.adjGraph S).Connected) (hfrag : G.IsFragileOn S)
    (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f) (hends : G.ends e = G.ends f) {u v : V}
    (huv : G.ends e = s(u, v)) : ¬(G.adjGraph (S \ {e, f})).Reachable u v := by
  intro hr
  refine hfrag {e, f} (Set.insert_subset he (Set.singleton_subset_iff.2 hf))
    (G.isCycle_pair hef hends) (connected_of_forall_adj hconn fun x y ⟨g, hg, hgxy⟩ => ?_)
  by_cases hgef : g ∈ ({e, f} : Set E)
  · have hg' : G.ends g = s(u, v) := by
      rcases hgef with rfl | rfl
      · exact huv
      · exact hends ▸ huv
    rw [hg', Sym2.eq_iff] at hgxy
    rcases hgxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hr
    · exact hr.symm
  · exact Adj.reachable ⟨g, ⟨hg, hgef⟩, hgxy⟩

theorem false_of_four_mem_of_ncard_le_three {s : Set E} [Finite E] (h : s.ncard ≤ 3) {a b c d : E}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  have hsub : ({a, b, c, d} : Set E) ⊆ s := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ha, hb, hc, hd⟩
  have h4 : ({a, b, c, d} : Set E).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair hcd] <;>
      simp [*]
  have := Set.ncard_le_ncard hsub
  omega

/-- In `S \ {f}`, every edge at an end `u` of `e` is a bridge. -/
theorem not_connected_diff_of_mem_ends [Finite E] (hconn : (G.adjGraph S).Connected)
    (hdeg : ∀ v, (G.incidentIn S v).ncard ≤ 3) (hfrag : G.IsFragileOn S)
    (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f) (hends : G.ends e = G.ends f) {u v : V}
    (huv : G.ends e = s(u, v)) {g : E} (hg : g ∈ S \ {f}) (hug : u ∈ G.ends g) :
    ¬(G.adjGraph ((S \ {f}) \ {g})).Connected := by
  have hsep := not_reachable_diff_pair hconn hfrag he hf hef hends huv
  by_cases hge : g = e
  · subst hge
    intro hc
    refine hsep ?_
    have : (S \ {f}) \ {g} = S \ {g, f} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
      tauto
    rw [this] at hc
    exact hc.preconnected u v
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hug
  have hgf : g ≠ f := hg.2
  set K := G.adjGraph (S \ {e, f})
  have hclosed : ∀ x y, (G.adjGraph ((S \ {f}) \ {g})).Adj x y →
      x ∈ insert u {z | K.Reachable v z} → y ∈ insert u {z | K.Reachable v z} := by
    rintro x y ⟨h, ⟨⟨hhS, hhf⟩, hhg⟩, hxy⟩ hx
    by_cases hhe : h = e
    · subst hhe
      rw [huv, Sym2.eq_iff] at hxy
      rcases hxy with ⟨-, hy⟩ | ⟨hy, -⟩
      · exact Or.inr (hy ▸ Reachable.refl _)
      · exact Or.inl hy.symm
    have hK : K.Adj x y := ⟨h, ⟨hhS, by rintro (h' | h') <;> contradiction⟩, hxy⟩
    rcases hx with rfl | hx
    · exfalso
      have hxh : x ∈ G.ends h := hxy ▸ Sym2.mem_mk_left x y
      have hxe : x ∈ G.ends e := huv ▸ Sym2.mem_mk_left x v
      have hxf : x ∈ G.ends f := hends ▸ hxe
      exact false_of_four_mem_of_ncard_le_three (hdeg x) ⟨hhS, hxh⟩ ⟨he, hxe⟩ ⟨hf, hxf⟩
        ⟨hg.1, hug⟩ hhe hhf hhg hef (Ne.symm hge) (Ne.symm hgf)
    · exact Or.inr (Reachable.trans hx hK.reachable)
  intro hc
  have hwmem := mem_of_reachable_of_closed hclosed (hc.preconnected u w) (Set.mem_insert u _)
  rcases hwmem with rfl | hvw
  · exact G.ne_of_ends_eq hw rfl
  · have hKgw : K.Adj w u :=
      ⟨g, ⟨hg.1, by rintro (h' | h') <;> contradiction⟩, hw.trans Sym2.eq_swap⟩
    exact hsep (hvw.trans hKgw.reachable).symm

/-- `S \ {f}` keeps connectivity, the degree bound and fragility. -/
theorem parallel_diff_hypotheses [Finite E] (hconn : (G.adjGraph S).Connected)
    (hdeg : ∀ v, (G.incidentIn S v).ncard ≤ 3) (hfrag : G.IsFragileOn S)
    (he : e ∈ S) (hef : e ≠ f) (hends : G.ends e = G.ends f) :
    (G.adjGraph (S \ {f})).Connected ∧ (∀ v, (G.incidentIn (S \ {f}) v).ncard ≤ 3) ∧
      G.IsFragileOn (S \ {f}) := by
  refine ⟨?_, fun v => (Set.ncard_le_ncard (G.incidentIn_mono Set.sdiff_subset v)).trans (hdeg v),
    hfrag.mono Set.sdiff_subset⟩
  rw [G.adjGraph_diff_singleton_of_ends_eq he hef hends]
  exact hconn

/-- A tree–matching decomposition of `S \ {f}` extends to one of `S` by adding `f` to the
matching. -/
theorem parallel_extend [Finite E] (hconn : (G.adjGraph S).Connected)
    (hdeg : ∀ v, (G.incidentIn S v).ncard ≤ 3) (hfrag : G.IsFragileOn S)
    (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f) (hends : G.ends e = G.ends f) {T M : Set E}
    (hT : G.IsSpanningTree T) (hM : G.IsMatching M) (hTM : Disjoint T M)
    (hunion : T ∪ M = S \ {f}) :
    G.IsSpanningTree T ∧ G.IsMatching (insert f M) ∧ Disjoint T (insert f M) ∧
      T ∪ insert f M = S := by
  obtain ⟨a, b, -, hab⟩ := G.exists_ends_eq e
  have hcover : ∀ x ∈ G.ends e, ∀ g ∈ M, x ∉ G.ends g := by
    intro x hx g hgM hxg
    have hgS : g ∈ S \ {f} := hunion.subset (Or.inr hgM)
    have hgT : g ∉ T := fun hgT => Set.disjoint_left.1 hTM hgT hgM
    have hTsub : T ⊆ (S \ {f}) \ {g} := fun t ht =>
      ⟨hunion.subset (Or.inl ht), fun htg => hgT (htg ▸ ht)⟩
    have hc := hT.connected.mono (G.adjGraph_mono hTsub)
    rw [hab, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact not_connected_diff_of_mem_ends hconn hdeg hfrag he hf hef hends hab hgS hxg hc
    · exact not_connected_diff_of_mem_ends hconn hdeg hfrag he hf hef hends
        (hab.trans Sym2.eq_swap) hgS hxg hc
  refine ⟨hT, fun x => ?_, ?_, ?_⟩
  · by_cases hx : x ∈ G.ends f
    · refine (Set.subsingleton_singleton (a := f)).anti fun g ⟨hg, hxg⟩ => ?_
      rcases hg with rfl | hg
      · rfl
      · exact absurd hxg (hcover x (hends ▸ hx) g hg)
    · refine (hM x).anti fun g ⟨hg, hxg⟩ => ⟨?_, hxg⟩
      rcases hg with rfl | hg
      · exact absurd hxg hx
      · exact hg
  · refine Set.disjoint_left.2 fun g hgT hg => ?_
    rcases hg with hgf | hg
    · exact (hunion.subset (Or.inl hgT) : g ∈ S \ {f}).2 hgf
    · exact Set.disjoint_left.1 hTM hgT hg
  · rw [Set.union_insert, hunion, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hf]

end LooplessMultigraph

end ThreeDecomposition

/-!
## Small multigraph examples (theta graph and digon)
-/

namespace ThreeDecomposition

open SimpleGraph

namespace LooplessMultigraph

theorem mem_ends_zero_one (x : Fin 2) : x ∈ s((0 : Fin 2), 1) := by
  fin_cases x <;> simp

/-- Two vertices joined by three parallel edges. -/
def theta : LooplessMultigraph (Fin 2) (Fin 3) where
  ends _ := s(0, 1)
  loopless _ := by simp

/-- Two vertices joined by two parallel edges. -/
def digon : LooplessMultigraph (Fin 2) (Fin 2) where
  ends _ := s(0, 1)
  loopless _ := by simp

theorem theta_connected : theta.Connected :=
  (connected_iff _).2 ⟨fun x y => theta.reachable_of_mem_ends (Set.mem_univ 0)
    (mem_ends_zero_one x) (mem_ends_zero_one y), inferInstance⟩

theorem theta_degree (x : Fin 2) : theta.degree x = 3 := by
  have : theta.incidentIn Set.univ x = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨Set.mem_univ _, mem_ends_zero_one x⟩
  rw [degree_eq, this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem theta_isCycle_pair : theta.IsCycle {0, 1} :=
  theta.isCycle_pair (by decide) rfl

theorem theta_isSpanningTree : theta.IsSpanningTree {0} := by
  refine ⟨Set.injOn_singleton _ _, isTree_iff_connected_and_card.2 ⟨?_, ?_⟩⟩
  · exact (connected_iff _).2 ⟨fun x y => theta.reachable_of_mem_ends (Set.mem_singleton 0)
      (mem_ends_zero_one x) (mem_ends_zero_one y), inferInstance⟩
  · rw [Nat.card_coe_set_eq, edgeSet_adjGraph, Set.image_singleton, Set.ncard_singleton]
    simp

theorem theta_not_isSpanningTree_pair : ¬theta.IsSpanningTree {0, 1} := fun h =>
  absurd (h.1 (x₁ := 0) (x₂ := 1) (by simp) (by simp) rfl) (by decide)

theorem theta_not_isFragile : ¬theta.IsFragile := fun h =>
  h {0, 1} theta_isCycle_pair <| (connected_iff _).2
    ⟨fun x y => theta.reachable_of_mem_ends (e := 2) (by simp)
      (mem_ends_zero_one x) (mem_ends_zero_one y), inferInstance⟩

theorem isMatching_empty {V E : Type*} (G : LooplessMultigraph V E) : G.IsMatching ∅ :=
  fun _ => Set.subsingleton_empty.anti fun _ he => he.1

theorem theta_not_isMatching_pair : ¬theta.IsMatching {0, 1} := fun h =>
  absurd (h 0 (x := 0) (y := 1) ⟨by simp, mem_ends_zero_one 0⟩ ⟨by simp, mem_ends_zero_one 0⟩)
    (by decide)

example : ∃ T C M : Set (Fin 3), theta.IsSpanningTree T ∧ theta.IsTwoRegular C ∧
    theta.IsMatching M ∧ Disjoint T C ∧ Disjoint T M ∧ Disjoint C M ∧
    T ∪ C ∪ M = Set.univ := by
  refine ⟨{0}, {1, 2}, ∅, theta_isSpanningTree,
    (theta.isCycle_pair (e := 1) (f := 2) (by decide) rfl).2.1,
    isMatching_empty _, by simp, by simp, by simp, ?_⟩
  ext e
  fin_cases e <;> simp

theorem digon_connected : digon.Connected :=
  (connected_iff _).2 ⟨fun x y => digon.reachable_of_mem_ends (Set.mem_univ 0)
    (mem_ends_zero_one x) (mem_ends_zero_one y), inferInstance⟩

theorem digon_degree (x : Fin 2) : digon.degree x = 2 := by
  have : digon.incidentIn Set.univ x = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨Set.mem_univ _, mem_ends_zero_one x⟩
  rw [degree_eq, this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem digon_isFragile : digon.IsFragile := by
  intro F hF hconn
  have hF0 : digon.incidentIn F 0 = F := by
    ext e
    exact ⟨fun he => he.1, fun he => ⟨he, mem_ends_zero_one 0⟩⟩
  have hFuniv : F = Set.univ := by
    have h2 := hF.2.1 0
    rw [hF0] at h2
    rcases h2 with h2 | h2
    · exact absurd ((Set.ncard_pos).2 hF.1) (by omega)
    · exact Set.eq_of_subset_of_ncard_le (Set.subset_univ F)
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, h2])
  subst hFuniv
  have hclosed : ∀ x y, (digon.adjGraph Set.univᶜ).Adj x y →
      x ∈ ({0} : Set (Fin 2)) → y ∈ ({0} : Set (Fin 2)) :=
    fun _ _ ⟨e, he, _⟩ => absurd (Set.mem_univ e) he
  have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) :=
    mem_of_reachable_of_closed hclosed (hconn.preconnected 0 1) rfl
  exact absurd this (by decide)

example : ∃ T M : Set (Fin 2), digon.IsSpanningTree T ∧ digon.IsMatching M ∧ M.Nonempty ∧
    Disjoint T M ∧ T ∪ M = Set.univ := by
  refine ⟨{0}, {1}, ⟨Set.injOn_singleton _ _, isTree_iff_connected_and_card.2 ⟨?_, ?_⟩⟩,
    fun v => Set.subsingleton_singleton.anti fun _ he => he.1, Set.singleton_nonempty 1,
    by simp, ?_⟩
  · exact (connected_iff _).2 ⟨fun x y => digon.reachable_of_mem_ends (Set.mem_singleton 0)
      (mem_ends_zero_one x) (mem_ends_zero_one y), inferInstance⟩
  · rw [Nat.card_coe_set_eq, edgeSet_adjGraph, Set.image_singleton, Set.ncard_singleton]
    simp
  · ext e
    fin_cases e <;> simp

end LooplessMultigraph

end ThreeDecomposition

/-!
## Edge sets without parallel edges
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

namespace LooplessMultigraph

section

variable {V E : Type*} {G : LooplessMultigraph V E} {S : Set E}

/-- The edges of `S` lying on a cycle of `G.adjGraph S` form a cycle of `G`. -/
theorem isCycle_of_walk (hinj : Set.InjOn G.ends S) {x : V} {p : (G.adjGraph S).Walk x x}
    (hp : p.IsCycle) : G.IsCycle {e | e ∈ S ∧ G.ends e ∈ p.edges} := by
  set D := {e | e ∈ S ∧ G.ends e ∈ p.edges}
  have hadj : ∀ a b, (G.adjGraph D).Adj a b ↔ s(a, b) ∈ p.edges := by
    intro a b
    constructor
    · rintro ⟨e, ⟨-, he⟩, hab⟩
      exact hab ▸ he
    · intro h
      obtain ⟨e, he, hab⟩ := p.edges_subset_edgeSet h
      exact ⟨e, ⟨he, hab ▸ h⟩, hab⟩
  have hnbr : ∀ v, (G.adjGraph D).neighborSet v = p.toSubgraph.neighborSet v := by
    intro v
    ext w
    exact (hadj v w).trans Walk.adj_toSubgraph_iff_mem_edges.symm
  refine ⟨?_, fun v => ?_, fun a b ⟨e, he, hae⟩ ⟨f, hf, hbf⟩ => ?_⟩
  · obtain ⟨e, he⟩ := (hadj x p.snd).2
      (Walk.adj_toSubgraph_iff_mem_edges.1 (p.toSubgraph_adj_snd hp.not_nil))
    exact ⟨e, he.1⟩
  · rw [ncard_incidentIn_eq G (hinj.mono fun e he => he.1), hnbr]
    by_cases hv : v ∈ p.support
    · exact Or.inr (hp.ncard_neighborSet_toSubgraph_eq_two hv)
    · left
      rw [Set.eq_empty_of_forall_notMem (s := p.toSubgraph.neighborSet v)
        fun w hw => hv (Walk.mem_support_of_adj_toSubgraph hw), Set.ncard_empty]
  · have hsupp : ∀ y, ∀ g ∈ D, y ∈ G.ends g → y ∈ p.support := by
      intro y g hg hyg
      obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 hyg
      exact p.fst_mem_support_of_mem_edges (hz ▸ hg.2)
    have hreach : ∀ y ∈ p.support, (G.adjGraph D).Reachable x y := fun y hy =>
      reachable_of_mem_support p (fun d hd => by
        induction d using Sym2.ind with
        | _ c c' => exact (hadj c c').2 hd) hy
    exact (hreach a (hsupp a e he hae)).symm.trans (hreach b (hsupp b f hf hbf))

/-- Without parallel edges, the spanning subgraph with edge set `S` is fragile as a simple
graph. -/
theorem isFragile_adjGraph (hinj : Set.InjOn G.ends S) (hfrag : G.IsFragileOn S) :
    ThreeDecomposition.IsFragile (G.adjGraph S) := by
  intro x p hp hconn
  refine hfrag _ (fun e he => he.1) (isCycle_of_walk hinj hp) ?_
  convert hconn using 1
  ext a b
  simp only [adjGraph, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, deleteEdges_adj]
  constructor
  · rintro ⟨e, ⟨he, hep⟩, hab⟩
    exact ⟨⟨e, he, hab⟩, hab ▸ hep he⟩
  · rintro ⟨⟨e, he, hab⟩, hp⟩
    exact ⟨e, ⟨he, fun _ => hab ▸ hp⟩, hab⟩

end

/-- Without parallel edges, Theorem 1.4 decomposes `S` into a spanning tree and a matching. -/
theorem exists_isSpanningTree_isMatching_of_injOn (h : FragileDecompositionTheorem.{u})
    {V : Type u} {E : Type*} [Finite V] [Finite E] {G : LooplessMultigraph V E} {S : Set E}
    (hinj : Set.InjOn G.ends S) (hconn : (G.adjGraph S).Connected)
    (hdeg : ∀ v, (G.incidentIn S v).ncard ≤ 3) (hfrag : G.IsFragileOn S) :
    ∃ T M : Set E, G.IsSpanningTree T ∧ G.IsMatching M ∧ Disjoint T M ∧ T ∪ M = S := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨T, M, hTH, hT, hM, hTM, hunion⟩ := h V (G.adjGraph S) hconn
    (isFragile_adjGraph hinj hfrag) fun v => (G.degree_adjGraph_le S v).trans (hdeg v)
  refine ⟨{e | e ∈ S ∧ G.ends e ∈ T.edgeSet}, {e | e ∈ S ∧ G.ends e ∈ M.edgeSet},
    ⟨hinj.mono fun e he => he.1, ?_⟩, ?_, ?_, ?_⟩
  · convert hT using 1
    ext a b
    constructor
    · rintro ⟨e, ⟨-, he⟩, hab⟩
      rwa [hab] at he
    · intro hab
      obtain ⟨e, he, heab⟩ := hTH hab
      exact ⟨e, ⟨he, heab ▸ hab⟩, heab⟩
  · intro v e ⟨⟨he, heM⟩, hve⟩ f ⟨⟨hf, hfM⟩, hvf⟩
    rw [G.ends_eq_otherEnd hve] at heM
    rw [G.ends_eq_otherEnd hvf] at hfM
    have hvM : v ∈ M.verts := M.edge_vert heM
    have hw : G.otherEnd e v = G.otherEnd f v :=
      (hM hvM).unique (Subgraph.mem_edgeSet.1 heM) (Subgraph.mem_edgeSet.1 hfM)
    refine hinj he hf ?_
    rw [G.ends_eq_otherEnd hve, G.ends_eq_otherEnd hvf, hw]
  · exact Set.disjoint_left.2 fun e ⟨_, heT⟩ ⟨_, heM⟩ => Set.disjoint_left.1 hTM heT heM
  · ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨he, -⟩ | ⟨he, -⟩) <;> exact he
    · intro he
      have := hunion.symm.subset (G.ends_mem_edgeSet he)
      rcases this with h' | h'
      · exact Or.inl ⟨he, h'⟩
      · exact Or.inr ⟨he, h'⟩

end LooplessMultigraph

end ThreeDecomposition

/-!
## Corollary 1.5: fragile subcubic loopless multigraphs
-/

namespace ThreeDecomposition

open SimpleGraph

universe u

namespace LooplessMultigraph

/-- Theorem 1.4 for loopless multigraphs, stated for the spanning subgraph with edge set `S`:
if it is connected and fragile and every vertex meets at most three edges of `S`, then `S` is
the disjoint union of a spanning tree and a matching. -/
theorem exists_isSpanningTree_isMatching (h : FragileDecompositionTheorem.{u})
    {V : Type u} {E : Type*} [Finite V] [Finite E] (G : LooplessMultigraph V E) (S : Set E)
    (hconn : (G.adjGraph S).Connected) (hdeg : ∀ v, (G.incidentIn S v).ncard ≤ 3)
    (hfrag : G.IsFragileOn S) :
    ∃ T M : Set E, G.IsSpanningTree T ∧ G.IsMatching M ∧ Disjoint T M ∧ T ∪ M = S := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  by_cases hinj : Set.InjOn G.ends S
  · exact exists_isSpanningTree_isMatching_of_injOn h hinj hconn hdeg hfrag
  obtain ⟨e, he, f, hf, hends, hef⟩ : ∃ e ∈ S, ∃ f ∈ S, G.ends e = G.ends f ∧ e ≠ f := by
    simpa [Set.InjOn] using hinj
  obtain ⟨hconn', hdeg', hfrag'⟩ := parallel_diff_hypotheses hconn hdeg hfrag he hef hends
  obtain ⟨T, M, hT, hM, hTM, hunion⟩ :=
    ih _ (hn ▸ Set.ncard_sdiff_singleton_lt_of_mem hf) (S \ {f}) hconn' hdeg' hfrag' rfl
  obtain ⟨-, hM', hTM', hunion'⟩ :=
    parallel_extend hconn hdeg hfrag he hf hef hends hT hM hTM hunion
  exact ⟨T, insert f M, hT, hM', hTM', hunion'⟩

end LooplessMultigraph

end ThreeDecomposition

/-!
## Corollary 4.1 (2DC) and Theorem 1.2 (3DC)
-/

namespace ThreeDecomposition

open SimpleGraph

universe u v

namespace LooplessMultigraph

variable {V E : Type*} (G : LooplessMultigraph V E)

theorem isTwoRegular_union [Finite E] (hdeg : ∀ x, G.degree x ≤ 3) {C D : Set E}
    (hC : G.IsTwoRegular C) (hD : G.IsTwoRegular D) (hCD : Disjoint C D) :
    G.IsTwoRegular (C ∪ D) := by
  intro x
  have hdisj : Disjoint (G.incidentIn C x) (G.incidentIn D x) :=
    Set.disjoint_left.2 fun e he he' => Set.disjoint_left.1 hCD he.1 he'.1
  have hle : (G.incidentIn C x ∪ G.incidentIn D x).ncard ≤ 3 :=
    (Set.ncard_le_ncard (Set.union_subset (G.incidentIn_mono (Set.subset_univ C) x)
      (G.incidentIn_mono (Set.subset_univ D) x))).trans (hdeg x)
  rw [Set.ncard_union_eq hdisj] at hle
  rw [G.incidentIn_union, Set.ncard_union_eq hdisj]
  rcases hC x with h1 | h1 <;> rcases hD x with h2 | h2 <;> omega

end LooplessMultigraph

open LooplessMultigraph

/-- Theorem 1.4 implies the 2-Decomposition Conjecture. -/
theorem twoDecompositionConjecture_of_fragileDecomposition
    (h : FragileDecompositionTheorem.{u}) : TwoDecompositionConjecture.{u, v} := by
  intro V E _ _ G hconn hdeg hfrag
  obtain ⟨T, M, hT, hM, hTM, hunion⟩ := exists_isSpanningTree_isMatching h G Set.univ hconn
    (fun x => by rcases hdeg x with h | h <;> rw [← degree_eq] <;> omega)
    ((isFragileOn_univ_iff G).2 hfrag)
  refine ⟨T, M, hT, hM, Set.nonempty_iff_ne_empty.2 ?_, hTM, hunion⟩
  rintro rfl
  rw [Set.union_empty] at hunion
  subst hunion
  have htree := hT.ncard_add_one
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at htree
  have hsum : ∑ _x : V, 2 ≤ ∑ x, G.degree x :=
    Finset.sum_le_sum fun x _ => by rcases hdeg x with h | h <;> omega
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, G.sum_degree] at hsum
  omega

/-- Theorem 1.4 implies the 3-Decomposition Conjecture. -/
theorem threeDecompositionConjecture_of_fragileDecomposition
    (h : FragileDecompositionTheorem.{u}) : ThreeDecompositionConjecture.{u, v} := by
  intro V E _ _ G hconn hdeg
  obtain ⟨C, ⟨hC, hCconn⟩, hCmax⟩ :=
    Set.exists_max_image {C : Set E | G.IsTwoRegular C ∧ (G.adjGraph Cᶜ).Connected} Set.ncard
      (Set.toFinite _) ⟨∅, G.isTwoRegular_empty, by rwa [Set.compl_empty]⟩
  have hdegC : ∀ x, (G.incidentIn Cᶜ x).ncard ≤ 3 := fun x =>
    (Set.ncard_le_ncard (G.incidentIn_mono (Set.subset_univ _) x)).trans (hdeg x).le
  have hfragC : G.IsFragileOn Cᶜ := by
    intro D hDC hD hDconn
    have hCD : Disjoint C D := Set.subset_compl_iff_disjoint_left.1 hDC
    have hmax := hCmax (C ∪ D)
      ⟨G.isTwoRegular_union (fun x => (hdeg x).le) hC hD.2.1 hCD,
        by rwa [Set.compl_union, ← Set.sdiff_eq]⟩
    rw [Set.ncard_union_eq hCD] at hmax
    have := (Set.ncard_pos (Set.toFinite D)).2 hD.1
    omega
  obtain ⟨T, M, hT, hM, hTM, hunion⟩ :=
    exists_isSpanningTree_isMatching h G Cᶜ hCconn hdegC hfragC
  have hTC : T ⊆ Cᶜ := hunion ▸ Set.subset_union_left
  have hMC : M ⊆ Cᶜ := hunion ▸ Set.subset_union_right
  refine ⟨T, C, M, hT, hC, hM, Set.subset_compl_iff_disjoint_right.1 hTC, hTM,
    Set.subset_compl_iff_disjoint_left.1 hMC, ?_⟩
  rw [Set.union_right_comm, hunion, Set.compl_union_self]

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/MainResults.lean
section

/-!
# Main results

The four statements of `ThreeDecomposition/Statement.lean`, proved. Their dependencies on
Lean's standard axioms are checked in `ThreeDecomposition/AxiomAudit.lean`.
-/

namespace ThreeDecomposition

universe u v

/-- **Theorem 1.4.** -/
theorem fragileDecompositionTheorem : FragileDecompositionTheorem.{u} :=
  fragileDecompositionTheorem_of_protectedCycle protectedCycleTheorem

/-- **Corollary 1.5.** Every finite connected fragile subcubic loopless multigraph admits an
edge partition into a spanning tree and a matching. -/
theorem multigraphFragileDecomposition
    (V : Type u) (E : Type v) [Finite V] [Finite E] (G : LooplessMultigraph V E)
    (hconn : G.Connected) (hfrag : G.IsFragile) (hdeg : ∀ x, G.degree x ≤ 3) :
    ∃ T M : Set E, G.IsSpanningTree T ∧ G.IsMatching M ∧
      Disjoint T M ∧ T ∪ M = Set.univ := by
  exact LooplessMultigraph.exists_isSpanningTree_isMatching
    fragileDecompositionTheorem G Set.univ hconn
      (fun x => by rw [← G.degree_eq]; exact hdeg x)
      ((G.isFragileOn_univ_iff).2 hfrag)

/-- **The 2-Decomposition Conjecture** holds. -/
theorem twoDecompositionConjecture : TwoDecompositionConjecture.{u, v} :=
  twoDecompositionConjecture_of_fragileDecomposition fragileDecompositionTheorem

/-- **The 3-Decomposition Conjecture** holds (Theorem 1.2 of the paper). -/
theorem threeDecompositionConjecture : ThreeDecompositionConjecture.{u, v} :=
  threeDecompositionConjecture_of_fragileDecomposition fragileDecompositionTheorem

end ThreeDecomposition

end

-- Original file: ThreeDecomposition/Bridge.lean
section

/-!
# Bridge to the simple-graph statement

A finite simple graph `G` is read as the loopless multigraph whose edges are the edges of `G`.
The spanning tree, `2`-regular subgraph and matching given by the multigraph theorem are mapped
back to simple graphs with `SimpleGraph.fromEdgeSet`.
-/

namespace ThreeDecomposition

open SimpleGraph

section Bridge

variable {V : Type*} (G : SimpleGraph V)

/-- The loopless multigraph whose edges are the edges of the simple graph `G`. -/
def toMultigraph : LooplessMultigraph V G.edgeSet where
  ends e := e.1
  loopless e := G.not_isDiag_of_mem_edgeSet e.2

lemma toMultigraph_adjGraph (F : Set G.edgeSet) :
    (toMultigraph G).adjGraph F = fromEdgeSet (Subtype.val '' F) := by
  ext u v
  simp only [LooplessMultigraph.adjGraph, toMultigraph, fromEdgeSet_adj, Set.mem_image]
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨⟨e, he, h⟩, ?_⟩
    rintro rfl
    exact G.not_isDiag_of_mem_edgeSet e.2 (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
  · rintro ⟨⟨e, he, h⟩, -⟩
    exact ⟨e, he, h⟩

lemma fromEdgeSet_image_univ :
    fromEdgeSet (Subtype.val '' (Set.univ : Set G.edgeSet)) = G := by
  rw [Set.image_univ, Subtype.range_coe, fromEdgeSet_edgeSet]

lemma incidenceSet_fromEdgeSet_image (F : Set G.edgeSet) (v : V) :
    (fromEdgeSet (Subtype.val '' F)).incidenceSet v =
      Subtype.val '' ((toMultigraph G).incidentIn F v) := by
  ext e
  constructor
  · rintro ⟨he, hv⟩
    rw [edgeSet_fromEdgeSet] at he
    obtain ⟨⟨x, hxF, rfl⟩, -⟩ := he
    exact ⟨x, ⟨hxF, hv⟩, rfl⟩
  · rintro ⟨x, ⟨hxF, hv⟩, rfl⟩
    refine ⟨?_, hv⟩
    rw [edgeSet_fromEdgeSet]
    exact ⟨⟨x, hxF, rfl⟩, G.not_isDiag_of_mem_edgeSet x.2⟩

lemma ncard_neighborSet_fromEdgeSet_image (F : Set G.edgeSet) (v : V) :
    ((fromEdgeSet (Subtype.val '' F)).neighborSet v).ncard =
      ((toMultigraph G).incidentIn F v).ncard := by
  classical
  rw [← Nat.card_coe_set_eq,
    ← Nat.card_congr ((fromEdgeSet (Subtype.val '' F)).incidenceSetEquivNeighborSet v),
    Nat.card_coe_set_eq, incidenceSet_fromEdgeSet_image,
    Set.ncard_image_of_injective _ Subtype.val_injective]

lemma disjoint_fromEdgeSet_image {F F' : Set G.edgeSet} (h : Disjoint F F') :
    Disjoint (fromEdgeSet (Subtype.val '' F)) (fromEdgeSet (Subtype.val '' F')) := by
  rw [← disjoint_edgeSet, edgeSet_fromEdgeSet, edgeSet_fromEdgeSet]
  exact ((Set.disjoint_image_iff Subtype.val_injective).mpr h).mono Set.sdiff_subset
    Set.sdiff_subset

/-- The 3-Decomposition Conjecture for finite connected cubic simple graphs, in the form of
the statement on lefttosolve.com. -/
theorem simpleGraph_threeDecomposition :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      (∀ v : V, (G.neighborSet v).ncard = 3) →
        ∃ T C M : SimpleGraph V, T ⊔ C ⊔ M = G ∧
          Disjoint T C ∧ Disjoint T M ∧ Disjoint C M ∧
          T.IsTree ∧
          (∀ v : V, (C.neighborSet v).ncard = 0 ∨ (C.neighborSet v).ncard = 2) ∧
          (∀ v : V, (M.neighborSet v).ncard ≤ 1) := by
  intro V _ G hconn hdeg
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  have hconn' : (toMultigraph G).Connected := by
    change ((toMultigraph G).adjGraph Set.univ).Connected
    rw [toMultigraph_adjGraph, fromEdgeSet_image_univ]
    exact hconn
  have hdeg' : ∀ x, (toMultigraph G).degree x = 3 := by
    intro x
    change ((toMultigraph G).incidentIn Set.univ x).ncard = 3
    rw [← ncard_neighborSet_fromEdgeSet_image, fromEdgeSet_image_univ]
    exact hdeg x
  obtain ⟨T, C, M, hT, hC, hM, hTC, hTM, hCM, hU⟩ :=
    threeDecompositionConjecture V G.edgeSet (toMultigraph G) hconn' hdeg'
  refine ⟨fromEdgeSet (Subtype.val '' T), fromEdgeSet (Subtype.val '' C),
    fromEdgeSet (Subtype.val '' M), ?_, disjoint_fromEdgeSet_image G hTC,
    disjoint_fromEdgeSet_image G hTM, disjoint_fromEdgeSet_image G hCM, ?_, ?_, ?_⟩
  · rw [← fromEdgeSet_union, ← fromEdgeSet_union, ← Set.image_union, ← Set.image_union, hU,
      fromEdgeSet_image_univ]
  · rw [← toMultigraph_adjGraph]
    exact hT.2
  · intro v
    rw [ncard_neighborSet_fromEdgeSet_image]
    exact hC v
  · intro v
    rw [ncard_neighborSet_fromEdgeSet_image]
    exact Set.ncard_le_one_iff_subsingleton.mpr (hM v)

end Bridge

end ThreeDecomposition

end

end OMA3D

theorem OMA.solution : type_of% @OMA.S_opg_3_decomposition_conjecture.main :=
  OMA3D.ThreeDecomposition.simpleGraph_threeDecomposition
