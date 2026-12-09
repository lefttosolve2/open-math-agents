import OMAStatements.S_mo_133805
import Mathlib

open OMA.S_mo_133805

theorem scal_eq (b : F) (r z : ℝ) (hr : r ≠ 0) :
    scal b r z = -(r ^ 2 / 2) * (deriv (fun t => b t z) r) ^ 2 := by
  have h2 : G b 0 2 0 = fun _ _ => 0 := by
    funext s w
    simp [G, C]
  have h3 : G b 1 2 1 = fun _ _ => 0 := by
    funext s w
    simp [G, C]
  simp only [scal, K, E, Fin.sum_univ_three, h2, h3]
  simp [G, C, deriv_inv]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_133805.main := by
  refine ⟨fun p => expNegInvGlue (1 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)),
    fun r z => expNegInvGlue (1 - (r ^ 2 + z ^ 2)), ?_, ?_, ?_, ?_, ?_⟩
  · exact expNegInvGlue.contDiff.comp (contDiff_const.sub (by fun_prop))
  · intro p v hv
    by_contra h
    refine hv (funext fun i => ?_)
    unfold twist at h
    have h2 : v 2 = 0 := by
      nlinarith [sq_nonneg (v 0 - p 1 * expNegInvGlue (1 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) * v 2),
        sq_nonneg (v 1 + p 0 * expNegInvGlue (1 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) * v 2), sq_nonneg (v 2)]
    simp only [h2] at h
    fin_cases i <;> simp [h2] <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · intro p
    simp only
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  · intro r z hr hrz
    rw [scal_eq _ _ _ hr.ne']
    have hu0 : 0 < 1 - (r ^ 2 + z ^ 2) := by linarith
    have hE : HasDerivAt expNegInvGlue
        (Real.exp (-(1 - (r ^ 2 + z ^ 2))⁻¹) * (-(-((1 - (r ^ 2 + z ^ 2)) ^ 2)⁻¹)))
        (1 - (r ^ 2 + z ^ 2)) := by
      have h := ((hasDerivAt_inv hu0.ne').neg).exp
      apply h.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hu0] with x hx
      simp [expNegInvGlue, (show ¬ x ≤ 0 from not_le.2 hx)]
    have hI : HasDerivAt (fun t => 1 - (t ^ 2 + z ^ 2)) (-(2 * r)) r := by
      simpa using ((hasDerivAt_pow 2 r).add_const (z ^ 2)).const_sub 1
    have hC := hE.comp r hI
    rw [show deriv (fun t => expNegInvGlue (1 - (t ^ 2 + z ^ 2))) r = _ from hC.deriv]
    simp only [neg_neg]
    have : -(2 * r) ≠ 0 := by linarith
    have : 0 < (Real.exp (-(1 - (r ^ 2 + z ^ 2))⁻¹) * ((1 - (r ^ 2 + z ^ 2)) ^ 2)⁻¹ * (-(2 * r))) ^ 2 := by
      positivity
    nlinarith [mul_pos (pow_pos hr 2) this]
  · intro p hp v
    unfold twist
    rcases hp with h | h
    · beta_reduce
      rw [expNegInvGlue.zero_of_nonpos (by linarith : 1 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) ≤ 0)]
      ring
    · have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      rw [h0, h1]
      ring
