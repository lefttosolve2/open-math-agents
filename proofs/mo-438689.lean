import OMAStatements.S_mo_438689
import Mathlib

namespace OMA.P_mo_438689

open Real Filter Topology MeasureTheory

lemma adm : OMA.S_mo_438689.IsAdmissibleSolution 1 1 1 (fun t => exp (-t)) (fun _ => 0)
    (fun t => 1 - exp (-t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    have h1 : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    refine ⟨?_, ?_, ?_⟩
    · convert h1 using 1; ring
    · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)
    · exact (h1.const_sub 1).congr_deriv (by simp)
  · intro t _
    refine ⟨(exp_pos _).le, le_refl _, ?_⟩
    have : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  · simp
  · have h0 : Tendsto (fun t : ℝ => exp (-t)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
    have h1 : Tendsto (fun t : ℝ => 1 - exp (-t)) atTop (𝓝 1) := by
      simpa using h0.const_sub (1 : ℝ)
    exact h0.prodMk_nhds (tendsto_const_nhds.prodMk_nhds h1)
  · exact integrableOn_exp_neg_Ioi 0
  · exact integrableOn_zero

end OMA.P_mo_438689

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438689.main) := by
  intro h
  have := h 1 1 1 one_pos one_pos one_pos _ _ _ OMA.P_mo_438689.adm
  rw [integral_exp_neg_Ioi_zero] at this
  simp at this
