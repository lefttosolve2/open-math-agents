import OMAStatements.S_arxiv_2110_14740
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14740.main := by
  intro K _ ℓ
  have hHV : OMA.S_arxiv_2110_14740.H K ℓ * OMA.S_arxiv_2110_14740.V K ℓ =
      OMA.S_arxiv_2110_14740.Jb K (ℓ + 1) := by
    ext i j
    simp only [Matrix.mul_apply, OMA.S_arxiv_2110_14740.H, OMA.S_arxiv_2110_14740.V,
      OMA.S_arxiv_2110_14740.Jb, Matrix.of_apply]
    by_cases h : (i : ℕ) < ℓ
    · rw [Finset.sum_eq_single ⟨i, h⟩]
      · simp
      · intro b _ hb
        have hne : (i : ℕ) ≠ b := fun e => hb (Fin.ext e.symm)
        simp [hne]
      · simp
    · rw [Finset.sum_eq_zero]
      · have := j.isLt
        rw [if_neg (by omega)]
      · intro k _
        have hne : (i : ℕ) ≠ k := by have := k.isLt; omega
        simp [hne]
  have hVH : OMA.S_arxiv_2110_14740.V K ℓ * OMA.S_arxiv_2110_14740.H K ℓ =
      OMA.S_arxiv_2110_14740.Jb K ℓ := by
    ext i j
    simp only [Matrix.mul_apply, OMA.S_arxiv_2110_14740.H, OMA.S_arxiv_2110_14740.V,
      OMA.S_arxiv_2110_14740.Jb, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩]
    · simp [eq_comm]
    · intro b _ hb
      have hne : (b : ℕ) ≠ (i : ℕ) + 1 := fun e => hb (Fin.ext e)
      simp [hne]
    · simp
  refine ⟨⟨hHV, hVH⟩, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;>
    simp only [Matrix.mul_one, Matrix.one_mul, hHV, hVH] <;> simp
