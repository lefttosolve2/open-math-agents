import OMAStatements.S_mo_236687
import Mathlib


-- Problem: Principal orbits for hamiltonian actions
-- Upstream: formal-conjectures statements/mo-236687.lean:0 (declaration OMA.S_mo_236687.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨fun x y => ⟨fun h => ?_, ?_⟩, fun g z hz h => ?_, ⟨-1, by simp, by norm_num, by simp⟩, fun x y v w => ?_⟩
  · have hx2 : x^2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy2 : y^2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨(pow_eq_zero_iff (by norm_num)).mp hx2, (pow_eq_zero_iff (by norm_num)).mp hy2⟩
  · rintro ⟨rfl, rfl⟩
    norm_num
  · exact mul_right_cancel₀ hz (by rw [h, one_mul])
  · have h1 : HasDerivAt (fun t : ℝ => x + t * v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add x
    have h2 : HasDerivAt (fun t : ℝ => y + t * w) w 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const w).const_add y
    have h : HasDerivAt (fun t : ℝ => ((x+t*v)^2+(y+t*w)^2)/2)
        ((((2:ℕ):ℝ)*(x+0*v)^(2-1)*v + ((2:ℕ):ℝ)*(y+0*w)^(2-1)*w)/2) 0 :=
      ((h1.pow 2).add (h2.pow 2)).div_const 2
    exact h.congr_deriv (by norm_num <;> ring)

