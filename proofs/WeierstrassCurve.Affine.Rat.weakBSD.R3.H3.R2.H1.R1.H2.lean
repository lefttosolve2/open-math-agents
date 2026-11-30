import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1.R1
-- Credit: @shenxicao
-- H2 := ∀ (A : Type) [AddCommGroup A], Module.finrank ℤ A ≠ 0 →   ∃ a : A, ∀ n : ℕ, n ≠ 0 → n • a ≠ 0

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1.H2 := by
  intro A _ h
  have hr : Module.rank ℤ A ≠ 0 := by
    intro h0
    apply h
    simp [Module.finrank, h0]
  rw [Ne, rank_eq_zero_iff] at hr
  push_neg at hr
  obtain ⟨x, hx⟩ := hr
  refine ⟨x, fun n hn => ?_⟩
  have := hx (n : ℤ) (by exact_mod_cast hn)
  rwa [natCast_zsmul] at this
