import OMAStatements.S_mo_254454

/-!
# Proof for mo-254454: Sequence of formulae and limit objects

We prove all three conjuncts of `OMA.S_mo_254454.main`:
1. Eventual membership in closed sets passes to topological limits.
2. `AtMostOneNeighbor` at a vertex `v` depends only on the induced subgraph
   on the open graph ball `G.ball v 2`.
3. On the three-vertex path `0 - 1 - 2` rooted at `r = 0` with radius `R = 1`,
   `AtMostOneNeighbor` holds on `G.ball 0 1 = {0}` while failing at vertex `1`.
-/

namespace OMA.P_mo_254454

open Filter Topology OMA.S_mo_254454

private lemma closed_eventual_mem {X : Type*} [TopologicalSpace X] (x : ℕ → X) (x₀ : X)
    (P : ℕ → Set X) (hx : Tendsto x atTop (𝓝 x₀))
    (hclosed : ∀ i, IsClosed (P i)) (hmem : ∀ i, ∀ j ≥ i, x j ∈ P i) (i : ℕ) :
    x₀ ∈ P i :=
  (hclosed i).mem_of_tendsto hx (Filter.eventually_atTop.mpr ⟨i, hmem i⟩)

private lemma atMostOneNeighbor_ball_two {V : Type*} (G : SimpleGraph V) (v : V) :
    AtMostOneNeighbor G v ↔
      AtMostOneNeighbor (G.induce (G.ball v 2)) ⟨v, G.mem_ball_self (by decide)⟩ := by
  constructor
  · intro hv y z hy hz
    exact Subtype.ext (hv y.1 z.1 hy hz)
  · intro hv y z hy hz
    have hy_ball : y ∈ G.ball v 2 := by
      rw [SimpleGraph.mem_ball, G.edist_eq_one_iff_adj.mpr hy.symm]
      norm_num
    have hz_ball : z ∈ G.ball v 2 := by
      rw [SimpleGraph.mem_ball, G.edist_eq_one_iff_adj.mpr hz.symm]
      norm_num
    have heq := hv ⟨y, hy_ball⟩ ⟨z, hz_ball⟩ hy hz
    exact congrArg Subtype.val heq

private def path3 : SimpleGraph (Fin 3) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
  symm := ⟨by
    intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨by
    intro a h
    fin_cases a <;> simp at h⟩

private lemma path3_connected : path3.Connected := by
  have h01 : path3.Reachable 0 1 := SimpleGraph.Adj.reachable (by simp [path3])
  have h12 : path3.Reachable 1 2 := SimpleGraph.Adj.reachable (by simp [path3])
  have h02 : path3.Reachable 0 2 := h01.trans h12
  refine ⟨fun u v => ?_⟩
  fin_cases u <;> fin_cases v
  · rfl
  · exact h01
  · exact h02
  · exact h01.symm
  · rfl
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · rfl

private lemma path3_counterexample :
    ∃ (G : SimpleGraph (Fin 3)) (r : Fin 3) (R : ℕ),
      G.Connected ∧ 0 < R ∧
      (∀ v ∈ G.ball r R, AtMostOneNeighbor G v) ∧
      ∃ v, ¬ AtMostOneNeighbor G v := by
  refine ⟨path3, 0, 1, path3_connected, Nat.one_pos, ?_, 1, ?_⟩
  · intro v hv
    have hv' : v ∈ path3.ball 0 (1 : ℕ∞) := hv
    rw [SimpleGraph.ball_one, Set.mem_singleton_iff] at hv'
    subst hv'
    intro y z hy hz
    fin_cases y <;> fin_cases z <;> simp_all [path3]
  · intro h
    have h01 : path3.Adj 1 0 := by simp [path3]
    have h12 : path3.Adj 1 2 := by simp [path3]
    have h02 : (0 : Fin 3) = 2 := h 0 2 h01 h12
    exact (by decide : (0 : Fin 3) ≠ 2) h02

end OMA.P_mo_254454

open OMA.S_mo_254454 OMA.P_mo_254454

/-- Full proof of `OMA.S_mo_254454.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_254454.main := by
  refine ⟨?_, ?_, path3_counterexample⟩
  · exact fun _ _ x x₀ P hx hclosed hmem i => closed_eventual_mem x x₀ P hx hclosed hmem i
  · exact fun _ G v => atMostOneNeighbor_ball_two G v
