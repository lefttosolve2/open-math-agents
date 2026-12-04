import OMAStatements.S_mo_412635
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412635.main := by
  refine ⟨?_, ?_⟩
  · intro x y
    refine ⟨fun t => x + t * (y - x), by simp, by simp, ?_⟩
    intro t
    have h := ((hasDerivAt_id t).mul_const (y - x)).const_add x
    rw [one_mul] at h
    exact h
  · intro ρ h x
    have hd : Differentiable ℝ (fun s => ρ s x) := fun t => (h x t).differentiableAt
    have hz : ∀ t, deriv (fun s => ρ s x) t = 0 := fun t => (h x t).deriv
    exact is_const_of_deriv_eq_zero hd hz 1 0
