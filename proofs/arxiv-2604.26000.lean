import OMAStatements.S_arxiv_2604_26000
import Mathlib

open OMA.S_arxiv_2604_26000


theorem X_main : ∀ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p q slope : V) (_ : LinearIndependent ℝ ![p, q])
    (start : ℝ) (_ : 0 < start),
    (∃ length finish : ℝ, 0 < length ∧ 0 < finish ∧
      start • p + length • slope = finish • q) ↔
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ slope = a • (-p) + b • q) := by
  intro V _ _ p q slope _ start hs
  constructor
  · rintro ⟨L, F, hL, hF, h⟩
    refine ⟨start / L, F / L, by positivity, by positivity, ?_⟩
    have : slope = L⁻¹ • (L • slope) := by rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
    rw [this, show L • slope = F • q - start • p by rw [← h]; abel]
    rw [smul_sub, smul_smul, smul_smul, smul_neg, div_eq_inv_mul, div_eq_inv_mul]
    abel
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨start / a, b * start / a, by positivity, by positivity, ?_⟩
    simp only [smul_add, smul_neg, smul_smul]
    rw [div_mul_cancel₀ _ ha.ne', show start / a * b = b * start / a by ring]
    abel


theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26000.main := X_main
