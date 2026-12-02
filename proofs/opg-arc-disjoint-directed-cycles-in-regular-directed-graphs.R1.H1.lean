import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Arc-disjoint cycles in a symmetric regular digraph

Each undirected edge gives a two-cycle. The degree-sum identity supplies
enough such edges, and distinct edges give disjoint arc sets.
-/

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open scoped BigOperators

theorem OMA.solution : OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1.H1 := by
  intro V _ _ _ G _ k hloop hout _ hsym
  classical
  let H : SimpleGraph V := ⟨G.Adj, ⟨hsym⟩, ⟨hloop⟩⟩
  let _ : DecidableRel H.Adj := inferInstanceAs (DecidableRel G.Adj)
  have hdeg (v : V) : H.degree v = k := by
    rw [SimpleGraph.degree]
    have h : H.neighborFinset v = Finset.univ.filter (fun w => G.Adj v w) := by
      ext w
      simp [H]
    rw [h, hout v]
  have hnk : k + 1 ≤ Fintype.card V := by
    let v : V := Classical.arbitrary V
    have h := H.degree_lt_card_verts v
    rw [hdeg] at h
    exact h
  have hs := H.sum_degrees_eq_twice_card_edges
  have hcount : Fintype.card V * k = 2 * H.edgeFinset.card := by
    simpa [hdeg, nsmul_eq_mul] using hs
  have hchoose : (k + 1) * k = (k + 1).choose 2 * 2 := by
    simpa using Nat.add_one_mul_choose_eq k 1
  have hedges : (k + 1).choose 2 ≤ H.edgeFinset.card := by
    have h := Nat.mul_le_mul_right k hnk
    rw [hchoose, hcount] at h
    omega
  let Index := Fin ((k + 1).choose 2)
  have hsize : (k + 1).choose 2 ≤ Fintype.card ↥H.edgeFinset := by
    rw [Fintype.card_coe]
    exact hedges
  let pick : Index ↪ ↥H.edgeFinset :=
    (Fin.castLEEmb hsize).trans (Fintype.equivFin ↥H.edgeFinset).symm.toEmbedding
  have hrep (j : Index) : ∃ x y : V, (pick j : Sym2 V) = s(x, y) :=
    Sym2.inductionOn (pick j : Sym2 V) fun x y => ⟨x, y, rfl⟩
  choose x y hxy using hrep
  have hadj (j : Index) : G.Adj (x j) (y j) := by
    have h := SimpleGraph.mem_edgeFinset.mp (pick j).2
    rw [hxy j] at h
    exact (SimpleGraph.mem_edgeSet (G := H)).mp h
  have hne (j : Index) : x j ≠ y j := fun h => hloop (y j) (h ▸ hadj j)
  let cycle (j : Index) : Fin 2 → V := ![x j, y j]
  refine ⟨fun _ => 2, cycle, ?_, ?_⟩
  · intro j
    refine ⟨le_rfl, ?_, ?_⟩
    · intro a b h
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hne j h).elim
      · exact (hne j h.symm).elim
      · rfl
    · intro i
      fin_cases i
      · exact hadj j
      · exact hsym _ _ (hadj j)
  · have harc (j : Index) {p : V × V} (hp : p ∈ arcSet (cycle j)) :
        s(p.1, p.2) = (pick j : Sym2 V) := by
      obtain ⟨i, rfl⟩ := hp
      rw [hxy j]
      fin_cases i
      · rfl
      · exact Sym2.eq_swap
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p ha hb
    exact hij (pick.injective (Subtype.ext ((harc i ha).symm.trans (harc j hb))))
