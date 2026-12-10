import OMAStatements.S_arxiv_1907_04555
import Mathlib
open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04555.main := by
  intro Ω ε u g lam C hlam hC hpsd hu hg hgε hpoinc
  have hpt : ∀ x, lam * (g x ⬝ᵥ g x) ≤ g x ⬝ᵥ (ε *ᵥ g x) := by
    intro x
    have h := hpsd.dotProduct_mulVec_nonneg (g x)
    have hs : star (g x) = g x := by ext i; simp
    rw [hs, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h
    linarith
  have hI : lam * (∫ x in Ω, g x ⬝ᵥ g x) ≤ ∫ x in Ω, g x ⬝ᵥ (ε *ᵥ g x) := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono (hg.const_mul lam) hgε hpt
  have hgg : 0 ≤ ∫ x in Ω, g x ⬝ᵥ g x :=
    MeasureTheory.integral_nonneg (fun x => by
      simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _))
  have h1 : (∫ x in Ω, u x ^ (2 : ℕ)) + (∫ x in Ω, g x ⬝ᵥ g x) ≤
      (1 + C) * (∫ x in Ω, g x ⬝ᵥ g x) := by linarith
  calc lam / (1 + C) * ((∫ x in Ω, u x ^ (2 : ℕ)) + (∫ x in Ω, g x ⬝ᵥ g x))
      ≤ lam / (1 + C) * ((1 + C) * (∫ x in Ω, g x ⬝ᵥ g x)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = lam * (∫ x in Ω, g x ⬝ᵥ g x) := by field_simp
    _ ≤ _ := hI
