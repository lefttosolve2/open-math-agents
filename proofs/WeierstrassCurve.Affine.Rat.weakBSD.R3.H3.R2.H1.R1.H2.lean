import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1.R1.H2: a ℤ-module of nonzero finrank has an element of infinite order.
-- finrank ≠ 0 forces rank ≠ 0, and by `rank_eq_zero_iff` some element is killed by no nonzero integer.

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1.H2 := by
  intro A _ h
  have hr : Module.rank ℤ A ≠ 0 := fun h0 => h (Module.finrank_eq_zero_of_rank_eq_zero h0)
  rw [Ne, rank_eq_zero_iff] at hr
  push_neg at hr
  obtain ⟨x, hx⟩ := hr
  refine ⟨x, fun n hn h0 => hx (n : ℤ) (by exact_mod_cast hn) ?_⟩
  rw [natCast_zsmul]
  exact h0
