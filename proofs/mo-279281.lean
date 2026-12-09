import OMAStatements.S_mo_279281
import Mathlib

open OMA.S_mo_279281 MeasureTheory Set


lemma phi_strict : StrictMono Phi := by
  have hi : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) := by
    convert integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num) using 1 <;> ext u <;> ring_nf
  intro a b hab
  have hp : 0 < ∫ u in a..b, Real.exp (-(u ^ 2) / 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos hi.intervalIntegrable (fun _ => Real.exp_pos _) hab
  have hd := intervalIntegral.integral_Iic_sub_Iic (a := a) (b := b)
    hi.integrableOn hi.integrableOn
  have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  unfold Phi
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279281.main) := by
  intro h
  have hn : ∀ x : ℝ, g 1 (-1) x < 0 := by
    intro x
    have := phi_strict (show -x + -1 < -x by linarith)
    simpa [g] using sub_neg.mpr this
  have hs := h 1 (-1) (by norm_num) (by norm_num)
  obtain ⟨x,y,hxy,hx,hy⟩ := hs.2.2 (hn _)
  have := hn x
  linarith

