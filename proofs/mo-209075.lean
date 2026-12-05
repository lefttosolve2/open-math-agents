import OMAStatements.S_mo_209075
open OMA.S_mo_209075
open Filter
open scoped Topology
namespace OMAAux_S_mo_209075
open Filter
open scoped Topology
theorem main_aux :
    let m : ℝ → ℝ := fun t => (Real.sin t - Real.cos t + Real.exp (-t))/2
    let q : ℝ → ℝ := fun t => (Real.sin t - Real.cos t)/2
    (∀ t, HasDerivAt m (Real.sin t - m t) t) ∧ m 0 = 0 ∧
    Function.Periodic q (2*Real.pi) ∧ q 0 ≠ q Real.pi ∧
    Tendsto (fun t => m t - q t) atTop (𝓝 0)  := by
  intro m q
  refine ⟨fun t => ?_, ?_, ?_, ?_, ?_⟩
  · have h := (((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).add
      ((hasDerivAt_neg t).exp)).div_const 2
    refine h.congr_deriv ?_
    simp only [m]
    ring
  · simp [m]
  · intro t
    simp [q, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · simp only [q, Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi]
    norm_num
  · have h : (fun t => m t - q t) = fun t => Real.exp (-t) / 2 := by
      funext t; simp only [m, q]; ring
    rw [h]
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.div_const 2
end OMAAux_S_mo_209075

theorem OMA.solution : type_of% @OMA.S_mo_209075.main := by exact @OMAAux_S_mo_209075.main_aux
