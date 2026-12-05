import OMAStatements.S_mo_139906

-- Problem: A problem on graph theory and complex numbers!
-- Upstream: formal-conjectures statements/mo-139906.lean:0 (declaration OMA.S_mo_139906.main)
-- Credit: @poyih (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Answer: yes. The path graph 0 - 1 - 2 on three vertices is connected, is not complete,
-- and has the property. At a leaf i (i = 0 or i = 2) the only neighbour is 1, so the
-- equation reads z i + z 1 = a i * z i, that is z 1 = (a i - 1) * z i: a real multiple of
-- z i. Both numbers have norm one, so the real factor is 1 or -1 and z i = z 1 or
-- z i = - z 1. Hence every z i lies in {w, -w} for w = z 1.
-- In the Lean proof, nbr0 and nbr2 compute the neighbour sets of the two leaves, and
-- pm_of_real_mul turns each leaf equation into this choice of sign.

namespace OMA.P139906

open SimpleGraph

/-- A unit complex number that is a real multiple of another unit complex number is equal
to it or to its negative. -/
theorem pm_of_real_mul {z z' : ℂ} (c : ℝ) (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (h : z' = (c : ℂ) * z) : z = z' ∨ z = -z' := by
  have hc : |c| = 1 := by
    have h1 := congrArg (fun t : ℂ => ‖t‖) h
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, hz', mul_one] at h1
    exact h1.symm
  rcases (abs_eq zero_le_one).mp hc with hc | hc
  · left
    rw [h, hc]
    simp
  · right
    rw [h, hc]
    simp

/-- In the path graph on three vertices, the only neighbour of 0 is 1 (for any choice of
the finiteness instance). -/
theorem nbr0 (inst : Fintype ((pathGraph 3).neighborSet 0)) :
    @neighborFinset _ (pathGraph 3) 0 inst = {1} := by
  ext j
  rw [mem_neighborFinset, Finset.mem_singleton, pathGraph_adj]
  fin_cases j <;> simp

/-- In the path graph on three vertices, the only neighbour of 2 is 1. -/
theorem nbr2 (inst : Fintype ((pathGraph 3).neighborSet 2)) :
    @neighborFinset _ (pathGraph 3) 2 inst = {1} := by
  ext j
  rw [mem_neighborFinset, Finset.mem_singleton, pathGraph_adj]
  fin_cases j <;> simp

end OMA.P139906

open SimpleGraph OMA.P139906

theorem OMA.solution : type_of% @OMA.S_mo_139906.main := by
  refine ⟨3, pathGraph 3, pathGraph_connected 2, ?_, ?_⟩
  · intro h
    have hadj : (pathGraph 3).Adj 0 2 := by
      rw [h]
      exact (top_adj 0 2).mpr (by decide)
    rw [pathGraph_adj] at hadj
    simp at hadj
  · intro z a hz _ heq
    have h0 := heq 0
    have h2 := heq 2
    rw [nbr0, Finset.sum_singleton] at h0
    rw [nbr2, Finset.sum_singleton] at h2
    have e0 : z 1 = ((a 0 - 1 : ℝ) : ℂ) * z 0 := by
      push_cast
      linear_combination h0
    have e2 : z 1 = ((a 2 - 1 : ℝ) : ℂ) * z 2 := by
      push_cast
      linear_combination h2
    refine ⟨z 1, fun i => ?_⟩
    fin_cases i
    · exact pm_of_real_mul _ (hz 0) (hz 1) e0
    · left
      rfl
    · exact pm_of_real_mul _ (hz 2) (hz 1) e2
