import OMAReductions.R_Constant7b_c7b_lower_bound_improved_R1

/-!
Proof of `H1` for `Constant7b.c7b_lower_bound_improved.R1`.
-/

open ENNReal NNReal in
theorem OMA.solution :
    OMA.R_Constant7b_c7b_lower_bound_improved_R1.H1 := by
  rintro ⟨μ, hμ, hliou⟩
  have hle : (μ : ℝ≥0∞) ≤ Constant7b.C7b := by
    unfold Constant7b.C7b Constant7a.irrationalityExponent
    exact le_sSup ⟨μ, hliou, rfl⟩
  have h2 : (2 : ℝ≥0∞) < (μ : ℝ≥0∞) := by exact_mod_cast hμ
  exact lt_of_lt_of_le h2 hle
