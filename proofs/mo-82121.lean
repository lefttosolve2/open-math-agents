import OMAStatements.S_mo_82121
import Mathlib

/-!
Proof of mo-82121. The line graph of a connected graph with at least one edge is connected (two
edges are joined by following a walk between their endpoints), so it has a spanning tree; the
edge set of a tree on `k + 1` vertices has `k` elements. Induction on the number of levels
builds the regular vine: at each level take a spanning tree of the line graph of the previous
tree.
Credit: @yhay81
-/

open OMA.S_mo_82121 SimpleGraph

private theorem line_reach {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (_ : G.Walk x y) (e f : G.edgeSet), x ∈ (e : Sym2 V) → y ∈ (f : Sym2 V) →
      G.lineGraph.Reachable e f := by
  intro x y p
  induction p with
  | nil =>
    intro e f he hf
    by_cases hef : e = f
    · rw [hef]
    · exact (lineGraph_adj_iff_exists.2 ⟨hef, _, he, hf⟩).reachable
  | @cons x x' y h p ih =>
    intro e f he hf
    let g : G.edgeSet := ⟨s(x, x'), h⟩
    have h1 : G.lineGraph.Reachable e g := by
      by_cases heg : e = g
      · rw [heg]
      · exact (lineGraph_adj_iff_exists.2 ⟨heg, x, he, by simp [g]⟩).reachable
    exact h1.trans (ih g f (by simp [g]) hf)

private theorem line_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    [Nonempty G.edgeSet] : G.lineGraph.Connected := by
  refine ⟨fun e f => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∈ (e : Sym2 V) := ⟨(e : Sym2 V).out.1, Sym2.out_fst_mem _⟩
  obtain ⟨y, hy⟩ : ∃ y, y ∈ (f : Sym2 V) := ⟨(f : Sym2 V).out.1, Sym2.out_fst_mem _⟩
  obtain ⟨p⟩ := hG.preconnected x y
  exact line_reach p e f hx hy

private theorem vine : ∀ (k : ℕ) {V : Type} [Fintype V] (T : SimpleGraph V),
    Fintype.card V = k + 1 → T.IsTree → HasRegularVine k T := by
  intro k
  induction k with
  | zero => intro V _ T _ _; trivial
  | succ k ih =>
    intro V _ T hcard hT
    classical
    cases k with
    | zero => exact hT
    | succ k =>
      refine ⟨hT, ?_⟩
      have hE : Fintype.card T.edgeSet = k + 2 := by
        have := hT.card_edgeFinset
        rw [SimpleGraph.edgeFinset_card] at this
        omega
      have : Nonempty T.edgeSet := Fintype.card_pos_iff.1 (by omega)
      obtain ⟨U, hU, hUt⟩ := (line_connected hT.isConnected).exists_isTree_le
      exact ⟨U, hU, ih U hE hUt⟩

theorem OMA.solution : type_of% @OMA.S_mo_82121.main := by
  intro n T hT
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    obtain ⟨v⟩ := hT.isConnected.nonempty
    exact v.elim0
  exact vine (n - 1) T (by simp; omega) hT
