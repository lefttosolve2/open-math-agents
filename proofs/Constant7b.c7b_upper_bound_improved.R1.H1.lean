import OMAReductions.R_Constant7b_c7b_upper_bound_improved_R1

/-!
Proof of `H1` for `Constant7b.c7b_upper_bound_improved.R1`.
-/

open ENNReal NNReal in
theorem OMA.solution :
    OMA.R_Constant7b_c7b_upper_bound_improved_R1.H1 := by
  rintro ⟨μ, hμ, hnot⟩
  have hle : Constant7b.C7b ≤ (μ : ℝ≥0∞) := by
    unfold Constant7b.C7b Constant7a.irrationalityExponent
    refine sSup_le ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [ENNReal.coe_le_coe]
    by_contra! hlt
    exact hnot (LiouvilleWith.mono hp (le_of_lt (NNReal.coe_lt_coe.mpr hlt)))
  exact lt_of_le_of_lt hle hμ
