import FormalConjectures.OpenQuantumProblems.«23»

/-! Shortened from the merged proof of OpenQuantumProblem23.hasSICPOVM_three on main. The pairwise
overlaps are evaluated as in the merged proof of hesseFamily_pairwise. -/

open OpenQuantumProblem23 Complex Real

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OpenQuantumProblem23.hasSICPOVM_three := by
  refine ⟨_, hesseFamily_normalized, fun i j _ => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [overlapSq, hesseFamily, vec3, Fin.sum_univ_three] <;>
    simp [normSq_apply, ω, sicOverlapSq, sq] at * <;>
    ring_nf <;> norm_num [hesseS, sqrt_eq_rpow, ← rpow_mul_natCast]
