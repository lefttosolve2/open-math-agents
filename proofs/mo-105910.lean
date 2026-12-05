import OMAStatements.S_mo_105910
import Mathlib

open OMA.S_mo_105910

theorem OMA.aux_fwd (w0 w1 w2 v0 v1 v2 t : ℝ) :
    (w1*v2 - w2*v1)^2 + (w2*v0 - w0*v2)^2 + (w0*v1 - w1*v0)^2 ≤
      (v0^2+v1^2+v2^2) * ((w0 - t*v0)^2 + (w1 - t*v1)^2 + (w2 - t*v2)^2) := by
  nlinarith [sq_nonneg ((w0 - t*v0)*v0 + (w1 - t*v1)*v1 + (w2 - t*v2)*v2)]

theorem OMA.aux_bwd (w0 w1 w2 v0 v1 v2 : ℝ) (hv : 0 < v0^2+v1^2+v2^2) :
    (v0^2+v1^2+v2^2) *
      ((w0 - (w0*v0+w1*v1+w2*v2)/(v0^2+v1^2+v2^2)*v0)^2
        + (w1 - (w0*v0+w1*v1+w2*v2)/(v0^2+v1^2+v2^2)*v1)^2
        + (w2 - (w0*v0+w1*v1+w2*v2)/(v0^2+v1^2+v2^2)*v2)^2) =
    (w1*v2 - w2*v1)^2 + (w2*v0 - w0*v2)^2 + (w0*v1 - w1*v0)^2 := by
  have hne : v0^2+v1^2+v2^2 ≠ 0 := ne_of_gt hv
  field_simp
  ring

theorem OMA.aux_normSq (u : Point3) : normSq u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  simp [normSq, Fin.sum_univ_three]

theorem OMA.aux_perp (p a v : Point3) : perpSq p a v =
    ((p 1 - a 1)*v 2 - (p 2 - a 2)*v 1)^2 + ((p 2 - a 2)*v 0 - (p 0 - a 0)*v 2)^2
      + ((p 0 - a 0)*v 1 - (p 1 - a 1)*v 0)^2 := by
  simp [perpSq, normSq, cross, Fin.sum_univ_three]

theorem OMA.aux_res (p a v : Point3) (t : ℝ) : originalResidualSq p a v t =
    ((p 0 - a 0) - t * v 0)^2 + ((p 1 - a 1) - t * v 1)^2 + ((p 2 - a 2) - t * v 2)^2 := by
  simp [originalResidualSq, normSq, Fin.sum_univ_three]

theorem OMA.solution : type_of% @OMA.S_mo_105910.main := by
  intro n model anchor direction budget hdir
  constructor
  · rintro ⟨pose, g, t, hc, hg, hsum⟩
    refine ⟨pose, g,
      fun i => Real.sqrt (originalResidualSq (pose (g i)) (anchor i) (direction i) (t i)),
      hc, hg, ?_, hsum⟩
    intro i
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have hnn : 0 ≤ originalResidualSq (pose (g i)) (anchor i) (direction i) (t i) := by
      rw [OMA.aux_res]; positivity
    rw [Real.sq_sqrt hnn, OMA.aux_perp, OMA.aux_res, OMA.aux_normSq]
    exact OMA.aux_fwd _ _ _ _ _ _ _
  · rintro ⟨pose, g, s, hc, hg, hs, hsum⟩
    refine ⟨pose, g,
      fun i => ((pose (g i) 0 - anchor i 0) * direction i 0
        + (pose (g i) 1 - anchor i 1) * direction i 1
        + (pose (g i) 2 - anchor i 2) * direction i 2)
        / (direction i 0 ^ 2 + direction i 1 ^ 2 + direction i 2 ^ 2),
      hc, hg, ?_⟩
    refine le_trans (Finset.sum_le_sum ?_) hsum
    intro i _
    obtain ⟨hs0, hs1⟩ := hs i
    have hpos := hdir i
    rw [OMA.aux_normSq] at hpos hs1
    rw [OMA.aux_perp] at hs1
    have key := OMA.aux_bwd (pose (g i) 0 - anchor i 0) (pose (g i) 1 - anchor i 1)
      (pose (g i) 2 - anchor i 2) (direction i 0) (direction i 1) (direction i 2) hpos
    rw [← key] at hs1
    have hle := le_of_mul_le_mul_left hs1 hpos
    rw [OMA.aux_res]
    calc Real.sqrt _ ≤ Real.sqrt (s i ^ 2) := Real.sqrt_le_sqrt hle
      _ = s i := Real.sqrt_sq hs0
