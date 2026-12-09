import OMAStatements.S_mo_156594
import Mathlib

-- Problem: mo-156594
-- Upstream: https://mathoverflow.net/questions/156594
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_156594.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u p₀ p₁ p₂ y₀ y₁ hu hp
    linear_combination y₀ ^ 5 * hp + y₁ ^ 5 * hu
  · intro u p₀ p₁ p₂ hp a b hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    have h2 := congrFun hab 2
    have h4 := congrFun hab 4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2 h4
    have e1 : a.1 = b.1 := by
      by_cases q0 : p₀ = 0
      · by_cases q1 : p₁ = 0
        · have q2 : p₂ ≠ 0 := by
            intro q2; exact hp (by simp [q0, q1, q2])
          exact mul_left_cancel₀ q2 h2
        · exact mul_left_cancel₀ q1 h1
      · exact mul_left_cancel₀ q0 h0
    exact Prod.ext e1 h4
  · have hy : ∀ x : ℂ, ∃ y : ℂ, y ^ 5 = -1 - x ^ 5 := fun x =>
      IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
    choose f hf using hy
    refine Set.infinite_of_injective_forall_mem (f := fun x : ℂ => (x, f x)) ?_ ?_
    · intro a b h; exact (Prod.ext_iff.1 h).1
    · intro x
      simp only [Set.mem_ofPred_eq]
      rw [hf x]; ring
