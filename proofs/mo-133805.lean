import OMAStatements.S_mo_133805
import Mathlib
open OMA.S_mo_133805
open scoped ContDiff
private theorem formula (b : F) (r z : ℝ) : scal b r z = -(r*deriv (fun t => b t z) r)^2/2 := by
  have h₀ : G b 0 2 0 r = fun _ => 0 := by funext z; simp [G,C]
  have h₁ : G b 1 2 1 r = fun _ => 0 := by funext z; simp [G,C]
  simp [scal,K,G,C,E,Fin.sum_univ_three,h₀,h₁]
  ring
private theorem dr (r z : ℝ) (hr : 0 < r) (h : r^2+z^2 < 1) : deriv (fun t => expNegInvGlue (1-(t^2+z^2))) r < 0 := by
  let f := fun t : ℝ => 1-(t^2+z^2)
  have hf : HasDerivAt f (0-(2*r^1*1+0)) r := (hasDerivAt_const r 1).sub (((hasDerivAt_id r).pow 2).add (hasDerivAt_const r (z^2)))
  have hp : 0 < f r := by dsimp [f]; linarith
  have hd := (hf.inv hp.ne').neg.exp
  have he : (fun t => expNegInvGlue (f t)) =ᶠ[nhds r] (fun t => Real.exp (-(f t)⁻¹)) := by
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hp)] with t ht
    simp [expNegInvGlue,not_le.mpr ht]
  rw [show (fun t => expNegInvGlue (1-(t^2+z^2))) = (fun t => expNegInvGlue (f t)) from rfl, he.deriv_eq]
  have hh : (fun x => Real.exp (-(f x)⁻¹)) = (fun x => Real.exp ((-f⁻¹) x)) := by rfl
  rw [hh, hd.deriv]
  simp only [pow_one,mul_one,add_zero,zero_sub,neg_neg]
  apply mul_neg_of_pos_of_neg (Real.exp_pos _)
  apply neg_neg_of_pos
  exact div_pos (by positivity) (sq_pos_of_pos hp)
private theorem positive (a : P → ℝ) (p v : P) (hv : v ≠ 0) : 0 < twist a p v := by
  by_contra h
  have hn : twist a p v ≤ 0 := le_of_not_gt h
  have hz : v 2 = 0 := by unfold twist at hn; nlinarith [sq_nonneg (v 0-p 1*a p*v 2),sq_nonneg (v 1+p 0*a p*v 2)]
  have hx : v 0 = 0 := by simp [twist,hz] at hn; nlinarith [sq_nonneg (v 1)]
  have hy : v 1 = 0 := by simp [twist,hz,hx] at hn; nlinarith
  apply hv
  funext i
  fin_cases i <;> simpa using (by assumption : v _ = 0)
theorem OMA.solution : type_of% @OMA.S_mo_133805.main := by
  refine ⟨fun p => expNegInvGlue (1-((p 0)^2+(p 1)^2+(p 2)^2)), fun r z => expNegInvGlue (1-(r^2+z^2)), ?_, positive _, ?_, ?_, ?_⟩
  · apply expNegInvGlue.contDiff.comp
    fun_prop
  · intro p
    dsimp
    rw [Real.sq_sqrt (by positivity)]
  · intro r z hr h
    rw [formula]
    have hn := dr r z hr h
    have hs := sq_pos_of_ne_zero (mul_ne_zero hr.ne' hn.ne)
    linarith
  · intro p hp v
    rcases hp with h|h
    · simp [twist,expNegInvGlue.zero_of_nonpos (by linarith : 1-((p 0)^2+(p 1)^2+(p 2)^2) ≤ 0)]
    · have h₀ : p 0 = 0 := by nlinarith [sq_nonneg (p 1)]
      have h₁ : p 1 = 0 := by nlinarith [sq_nonneg (p 0)]
      simp [twist,h₀,h₁]
