import OMAReductions.R_opg_m_n_cycle_covers_R1

-- Credit: @para1lel

/-!
A labeling by the three nonzero elements of the Klein four group is a flow
when the three incident counts have equal parity at every vertex. For each
label, take the edges carrying either of the other two labels. Each set has
even degree at every vertex, and each edge lies in exactly two sets. This
criterion applies to any disjoint union of components with such a flow.
-/

namespace OMA.R_opg_m_n_cycle_covers_R1_H2_R1

open SimpleGraph OMA.S_opg_m_n_cycle_covers

private def labelNeighbors {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (label : Sym2 V → Fin 3) (x : V) (i : Fin 3) : Finset V :=
  Finset.univ.filter fun y => G.Adj x y ∧ label s(x, y) = i

private def ThreeLabelFlow {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ label : Sym2 V → Fin 3, ∀ x i j,
    (labelNeighbors G label x i).card % 2 = (labelNeighbors G label x j).card % 2

private def FiveCover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ C : Fin 5 → Finset (Sym2 V), (∀ i, IsBinaryCycle G (C i)) ∧
    ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ C i).card = 2

private theorem cover_of_threeLabelFlow {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (flow : ThreeLabelFlow G) : FiveCover G := by
  classical
  obtain ⟨label, parity⟩ := flow
  let C (i : Fin 5) := G.edgeFinset.filter fun e => i.val < 3 ∧ i.val ≠ (label e).val
  have pairEven (x : V) (i : Fin 5) (j k : Fin 3) (jk : j ≠ k)
      (labels : ∀ l : Fin 3, (i.val < 3 ∧ i.val ≠ l.val) ↔ l = j ∨ l = k) :
      Even (Finset.univ.filter fun y => s(x, y) ∈ C i).card := by
    have asUnion : (Finset.univ.filter fun y => s(x, y) ∈ C i) =
        labelNeighbors G label x j ∪ labelNeighbors G label x k := by
      ext y
      simp only [C, labelNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
        G.mem_edgeFinset, mem_edgeSet, Finset.mem_union, labels]
      tauto
    have disjoint : Disjoint (labelNeighbors G label x j) (labelNeighbors G label x k) := by
      refine Finset.disjoint_left.mpr fun y hj hk => jk ?_
      exact (Finset.mem_filter.mp hj).2.2.symm.trans (Finset.mem_filter.mp hk).2.2
    rw [asUnion, Finset.card_union_of_disjoint disjoint, Nat.even_iff]
    have congruent := parity x j k
    omega
  refine ⟨C, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact fun e he => G.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
  · intro x
    fin_cases i
    · exact pairEven x 0 1 2 (by decide) (by decide)
    · exact pairEven x 1 0 2 (by decide) (by decide)
    · exact pairEven x 2 0 1 (by decide) (by decide)
    · simp [C]
    · simp [C]
  · intro e he
    have countSet : (Finset.univ.filter fun i => e ∈ C i) =
        (Finset.univ.filter fun i : Fin 5 => i.val < 3 ∧ i.val ≠ (label e).val) := by
      ext i
      simp [C, G.mem_edgeFinset.mpr he]
    rw [countSet]
    generalize label e = l
    fin_cases l <;> decide

/-- The maximum-degree-three case without a three-label flow. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) → G.maxDegree = 3 →
    (∃ v : V, Odd (G.degree v)) → ¬ G.Connected → ¬ ThreeLabelFlow G → FiveCover G

/-- The case of maximum degree at least four without a three-label flow. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) → 4 ≤ G.maxDegree →
    (∃ v : V, Odd (G.degree v)) → ¬ G.Connected → ¬ ThreeLabelFlow G → FiveCover G

theorem main : H1 → H2 → OMA.R_opg_m_n_cycle_covers_R1.H2 := by
  intro h1 h2 V _ _ G _ bridgeless maxDegree odd disconnected
  by_cases flow : ThreeLabelFlow G
  · exact cover_of_threeLabelFlow G flow
  by_cases cubicBound : G.maxDegree = 3
  · exact h1 V G bridgeless cubicBound odd disconnected flow
  · exact h2 V G bridgeless (by omega) odd disconnected flow

end OMA.R_opg_m_n_cycle_covers_R1_H2_R1
