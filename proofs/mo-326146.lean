import OMAStatements.S_mo_326146
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326146.main := by
  intro n p hn
  let T : (Fin 10 → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c i => ∑ j, c j * OMA.S_mo_326146.monomials (p i) j
      map_add' := by
        intro c d
        funext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        funext i
        simp [Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hn
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨c, hc0, fun i => ?_⟩
  have h := LinearMap.mem_ker.mp hc
  exact congrFun h i
