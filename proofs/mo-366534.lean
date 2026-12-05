import OMAStatements.S_mo_366534
import Mathlib

open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_366534.main := by
  intro E _ _ _ a g ha hg t
  dsimp only
  let b := fun s : ℝ => g (s, 0, t)
  let Y := fun s : ℝ => deriv (fun r : ℝ => g (s, r, t)) 0
  let V := fun s r : ℝ => deriv (fun u : ℝ => g (s, r, u)) t
  let W := fun s : ℝ => deriv (V s) 0
  have hv (s r : ℝ) : V s r = fderiv ℝ g (s,r,t) (0,0,1) := by
    have h : HasDerivAt (fun u : ℝ => (s,r,u)) (0,0,1) t := by
      exact (hasDerivAt_const t s).prodMk ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))
    exact ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h).deriv
  have hy (s : ℝ) : Y s = fderiv ℝ g (s,0,t) (0,1,0) := by
    have h : HasDerivAt (fun r : ℝ => (s,r,t)) (0,1,0) 0 := by
      exact (hasDerivAt_const 0 s).prodMk ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 t))
    exact ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h).deriv
  have hgf : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have haf : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  have hV : ContDiff ℝ ∞ (fun z : ℝ × ℝ => V z.1 z.2) := by
    have he : (fun z : ℝ × ℝ => V z.1 z.2) = fun z : ℝ × ℝ => fderiv ℝ g (z.1,z.2,t) (0,0,1) := by
      funext z; exact hv _ _
    rw [he]
    fun_prop
  have hY : Differentiable ℝ Y := by
    rw [show Y = _ from funext hy]
    apply ContDiff.differentiable (n := ∞) _ (by simp)
    fun_prop
  have hVf : ContDiff ℝ ∞ (fderiv ℝ (fun z : ℝ × ℝ => V z.1 z.2)) := hV.fderiv_right (by simp)
  have hw (s : ℝ) : W s = fderiv ℝ (fun z : ℝ × ℝ => V z.1 z.2) (s,0) (0,1) := by
    have h := (hasDerivAt_const (0:ℝ) s).prodMk (hasDerivAt_id (0:ℝ))
    exact ((hV.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h).deriv
  have hW : Differentiable ℝ W := by
    rw [show W = _ from funext hw]
    apply ContDiff.differentiable (n := ∞) _ (by simp)
    fun_prop
  have hb : Differentiable ℝ b := by
    dsimp [b]
    apply ContDiff.differentiable (n := ∞) _ (by simp)
    fun_prop
  have hv0 : Differentiable ℝ (fun s : ℝ => V s 0) := by
    exact (hV.differentiable (by simp)).comp (f := fun s : ℝ => (s,(0:ℝ))) (by fun_prop)
  have inner (s : ℝ) : deriv (fun r : ℝ => a (g (s,r,t)) (V s r)) 0 =
      (fderiv ℝ a (b s) (Y s)) (V s 0) + a (b s) (W s) := by
    have hg' : DifferentiableAt ℝ (fun r : ℝ => g (s,r,t)) 0 :=
      (hg.differentiable (by simp) _).comp (0:ℝ) (f := fun r : ℝ => (s,r,t)) (by fun_prop)
    have hv' : DifferentiableAt ℝ (V s) 0 :=
      (hV.differentiable (by simp) _).comp (0:ℝ) (f := fun r : ℝ => (s,r)) (by fun_prop)
    exact (((ha.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hg'.hasDerivAt).clm_apply hv'.hasDerivAt).deriv
  rw [show (fun s : ℝ => deriv (fun r : ℝ => a (g (s,r,t)) (V s r)) 0) = _ from funext inner]
  have ha' := (ha.differentiable (by simp) (b 0)).hasFDerivAt.comp_hasDerivAt 0 (hb 0).hasDerivAt
  have haf' := (haf.differentiable (by simp) (b 0)).hasFDerivAt.comp_hasDerivAt 0 (hb 0).hasDerivAt
  have hp := ((haf'.clm_apply (hY 0).hasDerivAt).clm_apply (hv0 0).hasDerivAt).add (ha'.clm_apply (hW 0).hasDerivAt)
  simpa only [ContinuousLinearMap.add_apply, Pi.add_def, Function.comp_apply, add_assoc, b, W, Y, V] using hp.deriv
