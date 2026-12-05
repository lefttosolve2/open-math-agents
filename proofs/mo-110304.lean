import OMAStatements.S_mo_110304
import Mathlib

/-!
# A planar counterexample to the proposed spatial Vogt equality case

Take an arclength curve in the horizontal plane with tangent angle
θ(s) = s + s² on [0, 1/4]. Its curvature 1 + 2s increases strictly and
its torsion vanishes. Both endpoint osculating planes are horizontal.
The chord is nonzero because the first component of the tangent is
positive throughout the interval.
-/

namespace SpatialVogt
open OMA.S_mo_110304
noncomputable section

private def angle (s : ℝ) := s + s^2
private def curvature (s : ℝ) := 1 + 2*s
private def tangent (s : ℝ) : V := ![Real.cos (angle s), Real.sin (angle s), 0]
private def normal (s : ℝ) : V := ![-Real.sin (angle s), Real.cos (angle s), 0]
private def binormal (_ : ℝ) : V := ![0,0,1]

private theorem angle_deriv (s : ℝ) : HasDerivAt angle (curvature s) s := by
  unfold angle curvature
  simpa using (hasDerivAt_id s).fun_add ((hasDerivAt_id s).fun_pow 2)

private theorem plane_frame : Frenet (1/4) tangent normal binormal curvature (fun _ => 0) := by
  intro s hs
  have h := Real.sin_sq_add_cos_sq (angle s)
  have hs₀ := hs.1
  have dc := (angle_deriv s).cos
  have ds := (angle_deriv s).sin
  refine ⟨by dsimp [curvature]; linarith, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dot, tangent, Fin.sum_univ_three]; nlinarith
  · simp [dot, normal, Fin.sum_univ_three]; nlinarith
  · simp [dot, tangent, normal, Fin.sum_univ_three]; ring
  · ext i
    fin_cases i <;> simp [binormal, cross, tangent, normal]
    nlinarith
  · intro i
    fin_cases i
    · change HasDerivAt (fun t => Real.cos (angle t)) _ _ ∧
        HasDerivAt (fun t => -Real.sin (angle t)) _ _ ∧ HasDerivAt (fun _ : ℝ => (0:ℝ)) _ _
      simpa [tangent,normal,binormal,mul_comm] using
        And.intro dc (And.intro ds.fun_neg (hasDerivAt_const s (0:ℝ)))
    · change HasDerivAt (fun t => Real.sin (angle t)) _ _ ∧
        HasDerivAt (fun t => Real.cos (angle t)) _ _ ∧ HasDerivAt (fun _ : ℝ => (0:ℝ)) _ _
      simpa [tangent,normal,binormal,mul_comm] using
        And.intro ds (And.intro dc (hasDerivAt_const s (0:ℝ)))
    · simp [tangent,normal,binormal,hasDerivAt_const]

private theorem chord_nonzero : chord (1/4) tangent ≠ 0 := by
  have pos : 0 < ∫ s in (0:ℝ)..1/4, Real.cos (angle s) := by
    apply intervalIntegral.integral_pos (by norm_num)
    · exact (Real.continuous_cos.comp (by unfold angle; fun_prop)).continuousOn
    · intro s hs
      refine (Real.cos_pos_of_mem_Ioo ⟨?_,?_⟩).le
      · dsimp [angle]
        nlinarith [Real.pi_pos, hs.1, sq_nonneg s]
      · have bound : 0 ≤ (1/4-s) * (1/4+s) := mul_nonneg (by linarith [hs.2]) (by linarith [hs.1])
        dsimp [angle]
        nlinarith [Real.pi_gt_three, hs.2]
    · exact ⟨0, by norm_num, by simp [angle]⟩
  intro h
  have z := congrFun h (0 : Fin 3)
  exact pos.ne' (by simpa [chord,tangent] using z)

theorem counterexample : ¬ (type_of% @OMA.S_mo_110304.main) := by
  intro claim
  have mono : MonotoneOn curvature (Set.Icc 0 (1/4)) := by
    intro a _ b _ le
    dsimp [curvature]; linarith
  have rigid := (claim _ _ _ _ _ _ (by norm_num) plane_frame mono
    (fun _ _ _ _ _ => le_rfl) chord_nonzero).2 rfl (1/4) (by norm_num)
  norm_num [curvature] at rigid

end
end SpatialVogt

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110304.main) := SpatialVogt.counterexample
