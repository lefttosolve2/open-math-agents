import OMAStatements.S_mo_430750

open OMA.S_mo_430750

theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  constructor
  · intro W X Y _ _ f g h ⟨_, A, B, hA, _, hlower⟩ ⟨C, hC⟩
    refine ⟨A * C + B, fun x => (hlower (f x) (g x)).trans ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (hC x) (show 0 ≤ A by linarith)
    simpa only [Function.comp_apply] using add_le_add hmul (le_refl B)
  · have hconst : CoarseLipschitz (fun _ : ℝ => (0 : ℝ)) := by
      exact ⟨1, 0, le_rfl, le_rfl, by simp⟩
    refine ⟨id, fun _ => 0, fun _ => 0, ⟨1, 0, le_rfl, le_rfl, by simp⟩,
      hconst, hconst, ⟨0, by simp⟩, ?_⟩
    rintro ⟨C, hC⟩
    have h := hC (C + 1)
    simp only [id_eq, Real.dist_eq, sub_zero] at h
    linarith [le_abs_self (C + 1)]
