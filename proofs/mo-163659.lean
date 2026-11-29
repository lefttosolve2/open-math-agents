import OMAStatements.S_mo_163659
import Mathlib

open OMA.S_mo_163659

theorem OMA.solution : type_of% @OMA.S_mo_163659.main := by
  intro n A hdet x C
  have hinv : entrySquares A⁻¹ = minorSquares A := by
    unfold entrySquares minorSquares
    have hA : A⁻¹ = A.adjugate := by
      rw [Matrix.inv_def, hdet]; simp
    rw [hA]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, mul_pow, ← pow_mul, pow_mul']
    simp
  have hnn : ∀ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, 0 ≤ entrySquares B := by
    intro B; unfold entrySquares; positivity
  have hm0 : 0 ≤ minorSquares A := by rw [← hinv]; exact hnn _
  have ha0 := hnn A
  unfold frobeniusNorm
  rw [hinv]
  constructor
  · constructor
    · rintro ⟨h1, h2⟩
      have hx : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) h1
      refine ⟨hx, max_lt ?_ ?_⟩
      · exact (Real.sqrt_lt' hx).1 h1
      · exact (Real.sqrt_lt' hx).1 h2
    · rintro ⟨hx, h⟩
      exact ⟨(Real.sqrt_lt' hx).2 (lt_of_le_of_lt (le_max_left _ _) h),
        (Real.sqrt_lt' hx).2 (lt_of_le_of_lt (le_max_right _ _) h)⟩
  · rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt ha0]
