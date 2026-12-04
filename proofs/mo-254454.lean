import OMAStatements.S_mo_254454
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_254454.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ x x₀ P hx hP hxP i
    exact (hP i).mem_of_tendsto hx (eventually_atTop.2 ⟨i, fun j hj => hxP i j hj⟩)
  · intro V G v
    constructor
    · intro h y z hy hz
      apply Subtype.ext
      exact h y.1 z.1 hy hz
    · intro h y z hy hz
      have hyb : y ∈ G.ball v 2 := by
        rw [SimpleGraph.mem_ball, SimpleGraph.edist_comm, SimpleGraph.edist_eq_one_iff_adj.2 hy]
        decide
      have hzb : z ∈ G.ball v 2 := by
        rw [SimpleGraph.mem_ball, SimpleGraph.edist_comm, SimpleGraph.edist_eq_one_iff_adj.2 hz]
        decide
      have := h ⟨y, hyb⟩ ⟨z, hzb⟩ hy hz
      exact congrArg Subtype.val this
  · refine ⟨SimpleGraph.pathGraph 3, 0, 1, SimpleGraph.pathGraph_connected 2, one_pos, ?_, ?_⟩
    · intro v hv
      rw [SimpleGraph.mem_ball, Nat.cast_one, ENat.lt_one_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at hv
      subst hv
      intro y z hy hz
      rw [SimpleGraph.pathGraph_adj] at hy hz
      apply Fin.ext
      simp at hy hz
      omega
    · refine ⟨1, fun h => ?_⟩
      have := h 0 2 (by rw [SimpleGraph.pathGraph_adj]; decide)
        (by rw [SimpleGraph.pathGraph_adj]; decide)
      exact absurd this (by decide)
