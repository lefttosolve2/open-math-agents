import OMAStatements.S_mse_349826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_349826.main := by
  refine ⟨Multiplicative ℤ, Unit, ℕ → Multiplicative ℤ, inferInstance, inferInstance, inferInstance, ⟨?_⟩, ?_⟩
  · exact
      { toFun := fun p => ((), fun n => if n = 0 then p.1 else p.2 (n - 1))
        invFun := fun q => (q.2 0, fun n => q.2 (n + 1))
        left_inv := fun p => by
          refine Prod.ext ?_ ?_
          · simp
          · funext n
            simp
        right_inv := fun q => by
          refine Prod.ext rfl ?_
          funext n
          rcases n with _ | n
          · simp
          · simp
        map_mul' := fun p q => by
          refine Prod.ext rfl ?_
          funext n
          by_cases h : n = 0
          · simp [h]
          · simp [h] }
  · refine ⟨fun e => ?_⟩
    have h := e.injective (Subsingleton.elim (e (Multiplicative.ofAdd (0 : ℤ))) (e (Multiplicative.ofAdd 1)))
    have h2 := congrArg Multiplicative.toAdd h
    simp at h2
