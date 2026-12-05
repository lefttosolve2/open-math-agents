import OMAStatements.S_mo_209075

/-!
# Proof for `mo-209075`

Direct verification of the explicit ODE derivative for `m(t) = (sin t - cos t + exp(-t)) / 2`,
initial condition `m 0 = 0`, `2π`-periodicity and non-constancy (`q 0 ≠ q π`) of the asymptotic
profile `q(t) = (sin t - cos t) / 2`, and exponential convergence `m(t) - q(t) → 0` as `t → ∞`.
-/

namespace OMA.P_mo_209075

open Filter
open scoped Topology

theorem solution_proof : type_of% @OMA.S_mo_209075.main := by
  intro m q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hd : HasDerivAt m ((Real.cos t - -Real.sin t + Real.exp (-t) * (-1)) / 2) t :=
      (((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).add
        ((hasDerivAt_neg t).exp)).div_const 2
    have heq : (Real.cos t - -Real.sin t + Real.exp (-t) * -1) / 2 = Real.sin t - m t := by
      dsimp [m]
      ring
    rwa [← heq]
  · simp [m]
  · intro t
    dsimp [q]
    rw [Real.sin_add_two_pi, Real.cos_add_two_pi]
  · dsimp [q]
    norm_num
  · have hdiff : (fun t : ℝ => m t - q t) = fun t : ℝ => Real.exp (-t) / 2 := by
      ext t
      dsimp [m, q]
      ring
    rw [hdiff]
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_const 2

end OMA.P_mo_209075

theorem OMA.solution : type_of% @OMA.S_mo_209075.main :=
  OMA.P_mo_209075.solution_proof
