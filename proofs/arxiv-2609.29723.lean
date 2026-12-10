import OMAStatements.S_arxiv_2609_29723
import Mathlib

-- Problem: arxiv-2609.29723
-- Upstream: https://arxiv.org/abs/2609.29723
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_arxiv_2609_29723
open OMA.S_arxiv_2609_29723 Complex

theorem slit (t : ℝ) : (t : ℂ) + I ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right; simp

theorem ne0 (t : ℝ) : (t : ℂ) + I ≠ 0 := slitPlane_ne_zero (slit t)

theorem hd (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((s : ℂ) + I) ^ c) (c * ((t : ℂ) + I) ^ (c - 1)) t := by
  have h := ((hasDerivAt_id (t : ℂ)).add_const I).cpow_const (c := c) (slit t)
  have h2 := h.comp_ofReal
  simpa using h2

theorem hd1 (a t : ℝ) : HasDerivAt (beta a) (a * ((t : ℂ) + I) ^ ((a : ℂ) - 1)) t :=
  hd (a : ℂ) t

theorem hd2 (a t : ℝ) : HasDerivAt (fun s : ℝ => (a : ℂ) * ((s : ℂ) + I) ^ ((a : ℂ) - 1))
      (a * (a - 1) * ((t : ℂ) + I) ^ ((a : ℂ) - 2)) t := by
  have h := (hd ((a : ℂ) - 1) t).const_mul (a : ℂ)
  rw [show (a : ℂ) - 1 - 1 = (a : ℂ) - 2 by ring, ← mul_assoc] at h
  exact h

theorem dfun (a : ℝ) : deriv (beta a) = fun s : ℝ => (a : ℂ) * ((s : ℂ) + I) ^ ((a : ℂ) - 1) :=
  funext fun s => (hd1 a s).deriv

theorem normW (a t : ℝ) : ‖((t : ℂ) + I) ^ ((a : ℂ) - 1)‖ = ‖(t : ℂ) + I‖ ^ (a - 1) := by
  rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; ring]
  exact norm_cpow_real _ _

theorem r2 (t : ℝ) : ‖(t : ℂ) + I‖ ^ 2 = 1 + t ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]; simp; ring

theorem normD (a t : ℝ) (ha : 0 < a) : ‖deriv (beta a) t‖ = a * ‖(t : ℂ) + I‖ ^ (a - 1) := by
  rw [(hd1 a t).deriv, norm_mul, normW, norm_real, Real.norm_eq_abs, abs_of_pos ha]

theorem imval (a t : ℝ) :
    ((starRingEnd ℂ) (deriv (beta a) t) * deriv (deriv (beta a)) t).im
      = - (a ^ 2 * (a - 1) * (‖(t : ℂ) + I‖ ^ (a - 1)) ^ 2) / (1 + t ^ 2) := by
  rw [(hd1 a t).deriv, dfun, (hd2 a t).deriv]
  have hW : ((t : ℂ) + I) ^ ((a : ℂ) - 2) = ((t : ℂ) + I) ^ ((a : ℂ) - 1) / ((t : ℂ) + I) := by
    rw [show (a : ℂ) - 2 = ((a : ℂ) - 1) - 1 by ring, cpow_sub _ _ (ne0 t), cpow_one]
  rw [hW, ← normW]
  have hn : normSq ((t : ℂ) + I) = 1 + t ^ 2 := by rw [← Complex.sq_norm, r2]
  rw [← hn]
  generalize ((t : ℂ) + I) ^ ((a : ℂ) - 1) = W
  have key : (starRingEnd ℂ) ((a : ℂ) * W) * ((a : ℂ) * ((a : ℂ) - 1) * (W / ((t : ℂ) + I)))
      = ((a ^ 2 * (a - 1) * ‖W‖ ^ 2 : ℝ) : ℂ) * ((t : ℂ) + I)⁻¹ := by
    rw [map_mul, conj_ofReal]
    push_cast
    rw [← conj_mul' W]
    ring
  rw [key, im_ofReal_mul, inv_im]
  simp
  ring

theorem qrel (a t : ℝ) : ‖(t : ℂ) + I‖ ^ (a - 1) * (1 + t ^ 2) = (1 + t ^ 2) ^ ((a + 1) / 2) := by
  have hR : 0 < 1 + t ^ 2 := by positivity
  have hs : ‖(t : ℂ) + I‖ = (1 + t ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, ← r2, Real.sqrt_sq (norm_nonneg _)]
  rw [hs, ← Real.rpow_mul hR.le]
  conv_lhs => rhs; rw [← Real.rpow_one (1 + t ^ 2)]
  rw [← Real.rpow_add hR]
  congr 1; ring

theorem curv_eq (a t : ℝ) (ha : 0 < a) :
    curv a t = (1 - a) / a * (‖(t : ℂ) + I‖ ^ (a - 1) * (1 + t ^ 2))⁻¹ := by
  unfold curv
  rw [imval, normD a t ha]
  have hq : 0 < ‖(t : ℂ) + I‖ ^ (a - 1) := Real.rpow_pos_of_pos (norm_pos_iff.2 (ne0 t)) _
  have hR : 0 < 1 + t ^ 2 := by positivity
  generalize ‖(t : ℂ) + I‖ ^ (a - 1) = q at hq ⊢
  field_simp
  ring

end OMA.Aux_arxiv_2609_29723

open OMA.S_arxiv_2609_29723 OMA.Aux_arxiv_2609_29723 Complex in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_29723.main := by
  intro a ha ha1
  refine ⟨hd1 a, hd2 a, ?_, ?_⟩
  · intro t
    have hR : 0 < 1 + t ^ 2 := by positivity
    have e : (1 + t ^ 2) ^ (-(a + 1) / 2) = (‖(t : ℂ) + I‖ ^ (a - 1) * (1 + t ^ 2))⁻¹ := by
      rw [qrel, ← Real.rpow_neg hR.le]; congr 1; ring
    rw [curv_eq a t ha, e]
    refine ⟨rfl, ?_⟩
    have hq : 0 < ‖(t : ℂ) + I‖ ^ (a - 1) := Real.rpow_pos_of_pos (norm_pos_iff.2 (ne0 t)) _
    exact mul_nonneg (div_nonneg (by linarith) ha.le) (inv_nonneg.2 (by positivity))
  · have h : ∀ t : ℝ, curv a t * ‖deriv (beta a) t‖ = (1 - a) * (1 + t ^ 2)⁻¹ := by
      intro t
      rw [curv_eq a t ha, normD a t ha]
      have hq : 0 < ‖(t : ℂ) + I‖ ^ (a - 1) := Real.rpow_pos_of_pos (norm_pos_iff.2 (ne0 t)) _
      have hR : 0 < 1 + t ^ 2 := by positivity
      generalize ‖(t : ℂ) + I‖ ^ (a - 1) = q at hq ⊢
      field_simp
    simp_rw [h]
    rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
