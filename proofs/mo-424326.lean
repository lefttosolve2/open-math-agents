import OMAStatements.S_mo_424326
import Mathlib
open OMA.S_mo_424326 Set Filter
open scoped ContDiff Topology
namespace HeatEx
private def R (x y : ℝ) := (x-3)^2+y^2
private noncomputable def V (x y t : ℝ) := Real.exp ((-R x y)/(4*(t-2))) / (t-2)
private noncomputable def U (p : P) := if 2 < p.2.2 then V p.1 p.2.1 p.2.2 else 0
private lemma rpos {x : ℝ} (hx : x < 2) (y : ℝ) : 0 < R x y := by unfold R; nlinarith [sq_nonneg y, sq_pos_of_ne_zero (show x-3 ≠ 0 by linarith)]
private lemma dg {s : ℝ} (hs : 0 < s) : deriv expNegInvGlue s = Real.exp (-s⁻¹) / s^2 := by
  have he := (((hasDerivAt_id s).inv hs.ne').neg.exp)
  have he' := he.congr_of_eventuallyEq (f₁ := expNegInvGlue) (by filter_upwards [Ioi_mem_nhds hs] with z hz; change 0 < z at hz; simp [expNegInvGlue, not_le.mpr hz])
  rw [he'.deriv]; simp; ring
private lemma dgneg {s : ℝ} (hs : s < 0) : deriv expNegInvGlue s = 0 := by
  apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq _ |>.deriv
  filter_upwards [Iio_mem_nhds hs] with z hz using expNegInvGlue.zero_of_nonpos (le_of_lt hz)
private noncomputable def W (p : P) := let r := R p.1 p.2.1; let s := 4*(p.2.2-2)/r; 4/r*s*deriv expNegInvGlue s
private lemma ew (p : P) (hp : p.1 < 2) : U p = W p := by
  have hr := rpos hp p.2.1
  unfold U W V
  dsimp only
  split_ifs with h
  · have hs : 0 < 4*(p.2.2-2)/R p.1 p.2.1 := by positivity
    rw [dg hs, show -(4*(p.2.2-2)/R p.1 p.2.1)⁻¹ = -R p.1 p.2.1/(4*(p.2.2-2)) by field_simp]; field_simp
  · rcases lt_or_eq_of_le (le_of_not_gt h) with h'|h'
    · rw [dgneg (div_neg_of_neg_of_pos (by linarith) hr), mul_zero]
    · simp [h']
private lemma smooth : ContDiffOn ℝ ∞ U {p | p.1 < 2} := by
  apply ContDiffOn.congr (f := W) _ ew
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hr := (rpos hp p.2.1).ne'
  have hg : ContDiff ℝ ∞ (deriv expNegInvGlue) := by apply ContDiff.deriv'; simpa using (expNegInvGlue.contDiff (n := ⊤))
  unfold W R at *
  fun_prop (disch := assumption)
private lemma vx (x y t : ℝ) : HasDerivAt (fun z => V z y t) (V x y t * (-(2*(x-3))/(4*(t-2)))) x := by
  have h := (((hasDerivAt_id x).sub_const 3).pow 2).add_const (y^2) |>.neg |>.div_const (4*(t-2)) |>.exp |>.div_const (t-2)
  apply h.congr_deriv; simp [V,R]; ring
private lemma vy (x y t : ℝ) : HasDerivAt (fun z => V x z t) (V x y t * (-(2*y)/(4*(t-2)))) y := by
  have h := ((hasDerivAt_const y ((x-3)^2)).add ((hasDerivAt_id y).pow 2)) |>.neg |>.div_const (4*(t-2)) |>.exp |>.div_const (t-2)
  apply h.congr_deriv; simp [V,R]; ring
private lemma eqn (x y t : ℝ) (ht : 2 < t) : dt U (x,y,t) = dx (dx U) (x,y,t) + dy (dy U) (x,y,t) := by
  have hn : t-2 ≠ 0 := by linarith
  have h4 : 4*(t-2) ≠ 0 := by positivity
  have hs := (hasDerivAt_id t).sub_const 2
  have ht' := ((hasDerivAt_const t (-R x y)).div (hs.const_mul 4) h4).exp.div hs hn
  have ht'' : dt U (x,y,t) = _ := (ht'.congr_of_eventuallyEq (f₁ := fun z => U (x,y,z)) (by filter_upwards [Ioi_mem_nhds ht] with z hz; change 2 < z at hz; simp [U, hz, V])).deriv
  have hx (z : ℝ) : dx U (z,y,t) = V z y t * (-(2*(z-3))/(4*(t-2))) := by simpa only [dx,U,if_pos ht] using (vx z y t).deriv
  have hy (z : ℝ) : dy U (x,z,t) = V x z t * (-(2*z)/(4*(t-2))) := by simpa only [dy,U,if_pos ht] using (vy x z t).deriv
  have hax : HasDerivAt (fun z : ℝ => -(2*(z-3))/(4*(t-2))) (-(2*1)/(4*(t-2))) x := ((((hasDerivAt_id x).sub_const 3).const_mul 2).neg.div_const _)
  have hay : HasDerivAt (fun z : ℝ => -(2*z)/(4*(t-2))) (-(2*1)/(4*(t-2))) y := (((hasDerivAt_id y).const_mul 2).neg.div_const _)
  change _ = deriv (fun z => dx U (z,y,t)) x + deriv (fun z => dy U (x,z,t)) y
  simp only [hx, hy, ht'', ((vx x y t).fun_mul hax).deriv, ((vy x y t).fun_mul hay).deriv]; unfold V R; simp; field_simp <;> ring
private lemma cold (x y t : ℝ) (ht : t ≤ 2) : dx U (x,y,t) = 0 ∧ dy U (x,y,t) = 0 := by simp [dx, dy, U, not_lt.mpr ht]
private lemma coldtime (x y t : ℝ) (hx : x < 2) (ht : t ≤ 2) : dt U (x,y,t) = 0 := by
  have hU : ContDiffAt ℝ ∞ U (x,y,t) := smooth.contDiffAt ((isOpen_lt continuous_fst continuous_const).mem_nhds hx)
  have hi : DifferentiableAt ℝ (fun z : ℝ => (x,y,z)) t := by fun_prop
  have hd : DifferentiableAt ℝ (fun z => U (x,y,z)) t := by exact DifferentiableAt.comp (f := fun z : ℝ => (x,y,z)) (g := U) t (hU.differentiableAt (by simp)) hi
  change deriv (fun z => U (x,y,z)) t = 0
  rw [← hd.derivWithin (uniqueDiffWithinAt_Iic t)]; rw [derivWithin_congr (f := fun _ : ℝ => (0:ℝ)) (by intro z hz; simp [U, not_lt.mpr (le_trans hz ht)]) (by simp [U, not_lt.mpr ht])]; simp
end HeatEx
open HeatEx
theorem OMA.solution : type_of% @OMA.S_mo_424326.main := by
  refine ⟨U, smooth, ?_, ?_, 0,0,3,by norm_num,by constructor <;> norm_num,?_⟩
  · intro x y t hxy _; by_cases h : 2 < t
    · exact eqn x y t h
    · have ht := le_of_not_gt h; rw [coldtime x y t (by nlinarith [sq_nonneg y, sq_nonneg (x-1)]) ht]; change _ = deriv (fun z => dx U (z,y,t)) x + deriv (fun z => dy U (x,z,t)) y; simp [(cold _ _ _ ht).1, (cold _ _ _ ht).2]
  · intro x y t _ ht; exact ⟨if_neg (not_lt.mpr ht.2), cold x y t ht.2⟩
  · norm_num [U, V, R, Real.exp_ne_zero]
