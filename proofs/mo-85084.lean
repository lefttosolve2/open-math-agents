import OMAStatements.S_mo_85084
import Mathlib
open Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_85084.main := by
  let s (k n : ℕ) := decide (n = k)
  have L : Tendsto s atTop (nhds fun _ => false) := tendsto_pi_nhds.2 fun n =>
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n + 1, fun k hk => by simp [s]; omega⟩)
  refine ⟨fun a h => by simpa using h, fun a h => ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩,
    ⟨fun n => (continuous_apply (A := fun _ => Bool) n).isOpen_preimage {true} (isOpen_discrete _), fun a => ?_,
      fun h => by simpa using h.ge (mem_univ fun _ => false)⟩, fun ⟨F, hF, e⟩ => ?_⟩
  · by_cases h : ∃ n, a n = true
    · exact subset_closure (mem_iUnion.2 h)
    · obtain rfl : a = fun _ => false := funext fun n => by simpa using not_exists.1 h n
      exact mem_closure_of_tendsto L (Eventually.of_forall fun k => mem_iUnion.2 ⟨k, by simp [s]⟩)
  · exact not_tendsto_atTop_of_tendsto_nhds (((hF.tendsto _).comp L).congr fun k =>
      (e _ ⟨k, by simp [s]⟩).trans (by simp [OMA.S_mo_85084.search, Nat.find_eq_iff, s]; exact fun _ => Nat.ne_of_lt)) tendsto_id
