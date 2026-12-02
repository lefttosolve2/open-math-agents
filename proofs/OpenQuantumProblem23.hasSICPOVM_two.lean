import FormalConjectures.OpenQuantumProblems.«23»

/-! Construct the qubit SIC witness directly. Adapted by @chimestone from the
coordinate proof of qubitSICFamily_pairwise: @iskan-ai, @jacklarmer, @suii00,
and @AlfredMelson. The original existence proof remains credited in history. -/

open OpenQuantumProblem23 in
theorem OMA.solution : type_of% @OpenQuantumProblem23.hasSICPOVM_two := by
  refine ⟨qubitSICFamily, qubitSICFamily_normalized, ?_⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h <;>
    simp [overlapSq, qubitSICFamily, vec2, Complex.normSq_apply, pow_two, ω, sicOverlapSq] <;>
    ring_nf <;>
    norm_num [tetraA, tetraB, Real.sq_sqrt, div_pow, mul_pow,
      show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 ∧ x ^ 6 = (x ^ 2) ^ 3 by intro; constructor <;> ring] <;>
    ring_nf <;> norm_num [Real.sq_sqrt]
