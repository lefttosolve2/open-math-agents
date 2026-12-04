import FormalConjectures.OpenQuantumProblems.«23»

/-!
The original proof is by @iskan-ai, with earlier shortenings by @jacklarmer and @suii00.
An earlier shortening by @AlfredMelson unfolded the amplitudes and cube root.
The square-root powers are evaluated via real powers, following the coordinate proof
of hesseFamily_pairwise.
-/

open OpenQuantumProblem23 Complex Real in
theorem OMA.solution : type_of% @OpenQuantumProblem23.qubitSICFamily_pairwise := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [overlapSq, qubitSICFamily, vec2, normSq_apply, sq, ω, sicOverlapSq] <;>
    ring_nf <;> norm_num [tetraA, tetraB, sqrt_eq_rpow, ← rpow_mul_natCast] <;>
    ring_nf <;> norm_num [← rpow_mul_natCast]
