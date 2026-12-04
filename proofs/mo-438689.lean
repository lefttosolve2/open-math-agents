import OMAStatements.S_mo_438689
import Mathlib
open MeasureTheory Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438689.main) := by
  intro h
  have key := h 1 1 1 one_pos one_pos one_pos (fun t => Real.exp (-t)) (fun _ => 0) (fun t => 1 - Real.exp (-t)) (by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t :=
        (hasDerivAt_neg t).exp.congr_deriv (by ring)
      refine ⟨?_, ?_, ?_⟩
      · exact h1.congr_deriv (by simp)
      · exact (hasDerivAt_const t (0:ℝ)).congr_deriv (by simp)
      · exact ((hasDerivAt_const t (1:ℝ)).sub h1).congr_deriv (by simp)
    · intro t _
      have := Real.exp_pos (-t)
      have h2 : Real.exp (-t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
      exact ⟨this.le, le_refl _, by linarith⟩
    · simp
    · have h2 : Tendsto (fun t : ℝ => 1 - Real.exp (-t)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h1
      exact h1.prodMk_nhds (tendsto_const_nhds.prodMk_nhds h2)
    · exact (integrableOn_exp_neg_Ioi 0)
    · simp)
  simp only [integral_zero, mul_zero, one_mul] at key
  rw [integral_exp_neg_Ioi_zero] at key
  norm_num at key
