import OMAReductions.R_opg_domination_in_cubic_graphs_R1_H2_R1

-- Reduction opg-domination-in-cubic-graphs.R1.H2.R1.H3.R1 of step opg-domination-in-cubic-graphs.R1.H2.R1.H3
-- Credit: @para1lel

/-!
Choose a shortest short cycle. A triangle-free graph has no chords in a
4- or 5-cycle, since each possible chord closes a triangle. In the pentagon
case, excluding squares also rules out shared outside neighbors at distance two.
-/

namespace OMA.R_opg_domination_in_cubic_graphs_R1_H2_R1_H3_R1

open OMA.S_opg_domination_in_cubic_graphs (IsDominating IsKConnected)

private theorem no_short_chord {V : Type} (G : SimpleGraph V) {n : ℕ} [NeZero n]
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (c : Fin n → V) (edge : ∀ i, G.Adj (c i) (c (i + 1))) (i : Fin n) :
    ¬ G.Adj (c i) (c ((i + 1) + 1)) := by
  intro chord
  exact noTriangle _ _ _ (edge i) (edge (i + 1)) chord.symm

private theorem square_of_two_paths {V : Type} (G : SimpleGraph V)
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (da : G.Adj d a) (ac : a ≠ c) (bd : b ≠ d) :
    ∃ s : Fin 4 → V, Function.Injective s ∧ ∀ i, G.Adj (s i) (s (i + 1)) := by
  refine ⟨![a, b, c, d], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (ab.ne (by simpa using hij)).elim
    | exact (ab.ne (by simpa using hij.symm)).elim
    | exact (bc.ne (by simpa using hij)).elim
    | exact (bc.ne (by simpa using hij.symm)).elim
    | exact (cd.ne (by simpa using hij)).elim
    | exact (cd.ne (by simpa using hij.symm)).elim
    | exact (da.ne (by simpa using hij)).elim
    | exact (da.ne (by simpa using hij.symm)).elim
    | exact (ac (by simpa using hij)).elim
    | exact (ac (by simpa using hij.symm)).elim
    | exact (bd (by simpa using hij)).elim
    | exact (bd (by simpa using hij.symm)).elim
  · intro i
    fin_cases i <;> first | exact ab | exact bc | exact cd | exact da

/-- Graphs containing a triangle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 →
    (¬ ∃ (m : ℕ) (c : Fin (m + 1) → V), Function.Bijective c ∧ ∀ i, G.Adj (c i) (c (i + 1))) →
    (¬ ∃ ps : List (List V), (∀ p ∈ ps, p.IsChain G.Adj) ∧ (∀ v : V, ∃ p ∈ ps, v ∈ p) ∧
      (ps.map (fun p => (p.length + 2) / 3)).sum ≤ (Fintype.card V + 2) / 3) →
    40 < Fintype.card V →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

/-- Triangle-free graphs with a chordless square. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 →
    (¬ ∃ (m : ℕ) (c : Fin (m + 1) → V), Function.Bijective c ∧ ∀ i, G.Adj (c i) (c (i + 1))) →
    (¬ ∃ ps : List (List V), (∀ p ∈ ps, p.IsChain G.Adj) ∧ (∀ v : V, ∃ p ∈ ps, v ∈ p) ∧
      (ps.map (fun p => (p.length + 2) / 3)).sum ≤ (Fintype.card V + 2) / 3) →
    40 < Fintype.card V → (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∃ c : Fin 4 → V, Function.Injective c ∧ (∀ i, G.Adj (c i) (c (i + 1))) ∧
      (∀ i, ¬ G.Adj (c i) (c ((i + 1) + 1)))) →
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

/-- Graphs of girth five with the local constraints of a shortest pentagon. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 →
    (¬ ∃ (m : ℕ) (c : Fin (m + 1) → V), Function.Bijective c ∧ ∀ i, G.Adj (c i) (c (i + 1))) →
    (¬ ∃ ps : List (List V), (∀ p ∈ ps, p.IsChain G.Adj) ∧ (∀ v : V, ∃ p ∈ ps, v ∈ p) ∧
      (ps.map (fun p => (p.length + 2) / 3)).sum ≤ (Fintype.card V + 2) / 3) →
    40 < Fintype.card V → (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (¬ ∃ s : Fin 4 → V, Function.Injective s ∧ ∀ i, G.Adj (s i) (s (i + 1))) →
    (∃ c : Fin 5 → V, Function.Injective c ∧ (∀ i, G.Adj (c i) (c (i + 1))) ∧
      (∀ i, ¬ G.Adj (c i) (c ((i + 1) + 1))) ∧
      (∀ i v, v ∉ Set.range c → G.Adj (c i) v → ¬ G.Adj (c ((i + 1) + 1)) v)) →
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

theorem main : H1 → H2 → H3 → OMA.R_opg_domination_in_cubic_graphs_R1_H2_R1.H3 := by
  classical
  intro h1 h2 h3 V _ _ G _ regular connected noHam noCover large short
  by_cases triangle : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · exact h1 V G regular connected noHam noCover large triangle
  have noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a :=
    fun a b c ab bc ca => triangle ⟨a, b, c, ab, bc, ca⟩
  by_cases square : ∃ c : Fin 4 → V, Function.Injective c ∧ ∀ i, G.Adj (c i) (c (i + 1))
  · obtain ⟨c, inj, edge⟩ := square
    exact h2 V G regular connected noHam noCover large noTriangle
      ⟨c, inj, edge, no_short_chord G noTriangle c edge⟩
  obtain ⟨k, c, small, inj, edge⟩ := short
  interval_cases k
  · exact (triangle ⟨c 0, c 1, c 2, edge 0, edge 1, edge 2⟩).elim
  · exact (square ⟨c, inj, edge⟩).elim
  · refine h3 V G regular connected noHam noCover large noTriangle square
      ⟨c, inj, edge, no_short_chord G noTriangle c edge, ?_⟩
    intro i v outside iv jv
    have ac : c i ≠ c ((i + 1) + 1) := by
      intro eq
      have fixed := inj eq
      fin_cases i <;> exact (by decide : _ ≠ _) fixed
    have bd : c (i + 1) ≠ v := fun eq => outside ⟨i + 1, eq⟩
    exact square (square_of_two_paths G (edge i) (edge (i + 1)) jv iv.symm ac bd)

end OMA.R_opg_domination_in_cubic_graphs_R1_H2_R1_H3_R1
