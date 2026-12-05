import OMAStatements.S_mo_254454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254454.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ x x₀ P hx hP h i
    exact IsClosed.mem_of_tendsto (hP i) hx
      (Filter.eventually_atTop.2 ⟨i, fun j hj => h i j hj⟩)
  · intro V G v
    constructor
    · intro h y z hy hz
      exact Subtype.ext (h y.1 z.1 hy hz)
    · intro h y z hy hz
      have hy' : y ∈ G.ball v 2 := by
        rw [SimpleGraph.mem_ball, SimpleGraph.edist_eq_one_iff_adj.mpr hy.symm]
        decide
      have hz' : z ∈ G.ball v 2 := by
        rw [SimpleGraph.mem_ball, SimpleGraph.edist_eq_one_iff_adj.mpr hz.symm]
        decide
      exact congrArg Subtype.val (h ⟨y, hy'⟩ ⟨z, hz'⟩ hy hz)
  · refine ⟨SimpleGraph.fromRel (fun a b : Fin 3 => a.val + 1 = b.val), 0, 1,
      ?_, Nat.one_pos, ?_, ?_⟩
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨1, fun w => ?_⟩
      have h10 : (SimpleGraph.fromRel (fun a b : Fin 3 => a.val + 1 = b.val)).Adj 1 0 := by
        decide
      have h12 : (SimpleGraph.fromRel (fun a b : Fin 3 => a.val + 1 = b.val)).Adj 1 2 := by
        decide
      fin_cases w
      · exact h10.reachable
      · exact SimpleGraph.Reachable.refl _
      · exact h12.reachable
    · intro v hv
      rw [SimpleGraph.mem_ball, Nat.cast_one, ENat.lt_one_iff_eq_zero,
        SimpleGraph.edist_eq_zero_iff] at hv
      subst hv
      have key : ∀ y : Fin 3,
          (SimpleGraph.fromRel (fun a b : Fin 3 => a.val + 1 = b.val)).Adj 0 y → y = 1 := by
        decide
      intro y z hy hz
      rw [key y hy, key z hz]
    · refine ⟨1, fun h => ?_⟩
      have h10 : (SimpleGraph.fromRel (fun a b : Fin 3 => a.val + 1 = b.val)).Adj 1 0 := by
        decide
      have h12 : (SimpleGraph.fromRel (fun a b : Fin 3 => a.val + 1 = b.val)).Adj 1 2 := by
        decide
      exact absurd (h 0 2 h10 h12) (by decide)
