import OMAStatements.S_mo_105910

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_105910

private theorem residual_identity (p a v : Point3) (t : ℝ) :
    normSq v * originalResidualSq p a v t =
      perpSq p a v + (dot3 (p-a) v - t * normSq v)^2 := by
  simp [originalResidualSq, perpSq, dot3, normSq, cross, Fin.sum_univ_three,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem residual_nonneg (p a v : Point3) (t : ℝ) :
    0 ≤ originalResidualSq p a v t := by
  unfold originalResidualSq normSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem OMA.solution : type_of% @OMA.S_mo_105910.main := by
  intro n model anchor direction budget hv
  constructor
  · rintro ⟨p, g, t, hp, hg, hb⟩
    refine ⟨p, g, fun i => Real.sqrt (originalResidualSq (p (g i)) (anchor i) (direction i) (t i)),
      hp, hg, fun i => ⟨Real.sqrt_nonneg _, ?_⟩, hb⟩
    rw [Real.sq_sqrt (residual_nonneg ..), residual_identity]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rintro ⟨p, g, s, hp, hg, hs, hb⟩
    let t := fun i => dot3 (p (g i) - anchor i) (direction i) / normSq (direction i)
    refine ⟨p, g, t, hp, hg, le_trans (Finset.sum_le_sum fun i _ => ?_) hb⟩
    apply (Real.sqrt_le_iff).2
    refine ⟨(hs i).1, (mul_le_mul_iff_right₀ (hv i)).mp ?_⟩
    rw [residual_identity, show dot3 (p (g i) - anchor i) (direction i) -
      t i * normSq (direction i) = 0 by simp [t, (hv i).ne']]
    simpa using (hs i).2
