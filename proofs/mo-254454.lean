import OMAStatements.S_mo_254454

open OMA.S_mo_254454
open scoped BigOperators

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_254454.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ x x₀ P hx hc he i
    exact (hc i).mem_of_tendsto hx (eventually_ge_atTop i |>.mono (he i))
  · intro V G v
    constructor
    · intro h y z hy hz
      exact Subtype.ext (h y z hy hz)
    · intro h y z hy hz
      have hb (w : V) (hw : G.Adj v w) : w ∈ G.ball v 2 := by
        rw [SimpleGraph.mem_ball, G.edist_eq_one_iff_adj.mpr hw.symm]
        decide
      exact congrArg Subtype.val (h ⟨y, hb y hy⟩ ⟨z, hb z hz⟩ hy hz)
  · let G := SimpleGraph.pathGraph 3
    refine ⟨G, 0, 1, SimpleGraph.pathGraph_connected 2, by decide, ?_, 1, ?_⟩
    · intro v hv
      have hdist : G.edist v 0 = 0 := by
        apply Order.lt_one_iff.mp
        simpa [SimpleGraph.mem_ball] using hv
      have he := G.edist_eq_zero_iff.mp hdist
      subst v
      intro y z hy hz
      fin_cases y <;> fin_cases z <;> simp_all [G, SimpleGraph.pathGraph_adj]
    · intro h
      exact (by decide : (0 : Fin 3) ≠ 2) (h 0 2 (SimpleGraph.pathGraph_adj.mpr (Or.inr rfl))
        (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))
