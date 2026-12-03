import OMAStatements.S_mse_318451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_318451.main := by
  intro G _ x y
  refine QuotientGroup.induction_on x (fun a => QuotientGroup.induction_on y (fun b => ?_))
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  apply Subgroup.subset_normalClosure
  exact ⟨b⁻¹, a⁻¹, by group⟩
