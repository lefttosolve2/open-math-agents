import FormalConjectures.ErdosProblems.«64»

/-!
Reduction of `Erdos64.erdos_64` (power-of-two cycles in graphs of minimum degree at least 3):
1. Unconditionally discharges `|V| ≤ 3` (impossible for `G.minDegree ≥ 3`) and `|V| = 4`
   (forces `K_4`, containing an explicit 4-cycle of length `2^2`).
2. Transfers arbitrary-universe graphs (`5 ≤ |V|`) to canonical vertex sets `Fin n`, splitting
   the solved Carr–Temeller regime (`G.minDegree ≥ 4 ∧ G.ediam ≤ 3`, `H1`) from the remaining
   open core (`H2`).
-/

namespace OMA.R_Erdos64_erdos_64_R7

open SimpleGraph

/-- Canonical finite graphs on `Fin n` (`5 ≤ n`) with `minDegree ≥ 4` and `ediam ≤ 3`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.minDegree ≥ 4 → G.ediam ≤ 3 →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Canonical finite graphs on `Fin n` (`5 ≤ n`) with `minDegree ≥ 3` outside `H1`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.minDegree ≥ 3 → ¬ (G.minDegree ≥ 4 ∧ G.ediam ≤ 3) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k

lemma cycle_four_of_card_four (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (hmin : G.minDegree ≥ 3) :
    ∃ (v : Fin 4) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by
  have hadj : ∀ u w : Fin 4, u ≠ w → G.Adj u w := by
    intro u w huw
    have hdeg3 : 3 ≤ (G.neighborFinset u).card :=
      le_trans hmin (G.minDegree_le_degree u)
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
      intro x hx
      rw [Finset.mem_erase]
      exact ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u x).mp hx)).symm, Finset.mem_univ x⟩
    have hcard_erase : (Finset.univ.erase u : Finset (Fin 4)).card = 3 := by
      simp [Finset.card_erase_of_mem]
    have heq : G.neighborFinset u = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hw : w ∈ G.neighborFinset u := by
      rw [heq, Finset.mem_erase]
      exact ⟨huw.symm, Finset.mem_univ w⟩
    exact (SimpleGraph.mem_neighborFinset G u w).mp hw
  let c : G.Walk (0 : Fin 4) 0 :=
    Walk.cons (hadj 0 1 (by decide))
      (Walk.cons (hadj 1 2 (by decide))
        (Walk.cons (hadj 2 3 (by decide))
          (Walk.cons (hadj 3 0 (by decide)) Walk.nil)))
  refine ⟨0, c, ?_, rfl⟩
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, (by intro h; have hl := congrArg Walk.length h; simp [c] at hl), ?_⟩
  · simp [c, Walk.edges]
  · simp [c, Walk.support]

theorem main : H1 → H2 → type_of% @Erdos64.erdos_64 := by
  intro h1 h2 V G _ _ hmin
  classical
  generalize hn_def : Fintype.card V = n
  have hge4 : 4 ≤ n := by
    by_contra hlt
    by_cases hne : Nonempty V
    · obtain ⟨v⟩ := hne
      have h1 : 3 ≤ G.degree v := le_trans hmin (G.minDegree_le_degree v)
      have h2 : G.degree v < n := hn_def ▸ G.degree_lt_card_verts v
      omega
    · have h0 : G.minDegree = 0 := by
        unfold SimpleGraph.minDegree
        have hempty : (Finset.univ : Finset V) = ∅ := by
          ext v; exact (hne ⟨v⟩).elim
        simp [hempty]
      omega
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hn_def
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {u v} => by simp [G', SimpleGraph.comap_adj] }
  have hdeg_eq : ∀ w : Fin n, G'.degree w = G.degree (e.symm w) := by
    intro w
    change (G'.neighborFinset w).card = (G.neighborFinset (e.symm w)).card
    refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      exact hx
    · intro a _ b _ h; exact e.symm.injective h
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      refine ⟨e y, ?_, e.symm_apply_apply y⟩
      rw [SimpleGraph.mem_neighborFinset]
      show G.Adj (e.symm w) (e.symm (e y))
      rw [e.symm_apply_apply]
      exact hy
  have hmin' : G'.minDegree ≥ 3 := by
    have hne' : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨w, hw⟩ := G'.exists_minimal_degree_vertex
    rw [hw, hdeg_eq w]
    exact le_trans hmin (G.minDegree_le_degree (e.symm w))
  have hsol' : ∃ (k : ℕ) (w : Fin n) (c' : G'.Walk w w),
      k ≥ 2 ∧ c'.IsCycle ∧ c'.length = 2 ^ k := by
    by_cases hn4 : n = 4
    · subst hn4
      obtain ⟨w, c', hcyc, hlen⟩ := cycle_four_of_card_four G' hmin'
      exact ⟨2, w, c', le_rfl, hcyc, by simpa using hlen⟩
    · have hn5 : 5 ≤ n := by omega
      by_cases hct : G'.minDegree ≥ 4 ∧ G'.ediam ≤ 3
      · exact h1 n hn5 G' hct.1 hct.2
      · exact h2 n hn5 G' hmin' hct
  obtain ⟨k, w, c', hk, hcyc', hlen'⟩ := hsol'
  refine ⟨k, e.symm w, c'.map iso.symm.toHom, hk, hcyc'.map iso.symm.injective, ?_⟩
  exact (Walk.length_map iso.symm.toHom c').trans hlen'

end OMA.R_Erdos64_erdos_64_R7
