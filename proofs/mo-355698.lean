import OMAStatements.S_mo_355698
import Mathlib

theorem OMA.sig_eq : OMA.S_mo_355698.sigma (![1, 2, 0] : Fin 3 → Fin 3) =
    OMA.S_mo_355698.sigma (![2, 0, 1] : Fin 3 → Fin 3) := by
  funext x j
  unfold OMA.S_mo_355698.sigma
  fin_cases x <;> fin_cases j <;> decide

theorem OMA.conn_f : (OMA.S_mo_355698.underlyingGraph (![1, 2, 0] : Fin 3 → Fin 3)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w => ?_⟩
  fin_cases w
  · exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    simp [OMA.S_mo_355698.underlyingGraph, SimpleGraph.fromRel_adj]
  · apply SimpleGraph.Adj.reachable
    simp [OMA.S_mo_355698.underlyingGraph, SimpleGraph.fromRel_adj]

theorem OMA.conn_g : (OMA.S_mo_355698.underlyingGraph (![2, 0, 1] : Fin 3 → Fin 3)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w => ?_⟩
  fin_cases w
  · exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    simp [OMA.S_mo_355698.underlyingGraph, SimpleGraph.fromRel_adj]
  · apply SimpleGraph.Adj.reachable
    simp [OMA.S_mo_355698.underlyingGraph, SimpleGraph.fromRel_adj]

theorem OMA.cyc_f : OMA.S_mo_355698.HasCycleLength (![1, 2, 0] : Fin 3 → Fin 3) 3 := by
  refine ⟨by norm_num, 0, ?_⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply Function.minimalPeriod_eq_prime
  · show (![1, 2, 0] : Fin 3 → Fin 3)^[3] 0 = 0
    decide
  · show ¬ ((![1, 2, 0] : Fin 3 → Fin 3) 0 = 0)
    decide

theorem OMA.cyc_g : OMA.S_mo_355698.HasCycleLength (![2, 0, 1] : Fin 3 → Fin 3) 3 := by
  refine ⟨by norm_num, 0, ?_⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply Function.minimalPeriod_eq_prime
  · show (![2, 0, 1] : Fin 3 → Fin 3)^[3] 0 = 0
    decide
  · show ¬ ((![2, 0, 1] : Fin 3 → Fin 3) 0 = 0)
    decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355698.main) := by
  intro h
  have key := (h 3 (by norm_num)).2 _ _ OMA.sig_eq OMA.conn_f OMA.conn_g 3 OMA.cyc_f OMA.cyc_g
  have h0 := congrFun key 0
  revert h0
  decide
