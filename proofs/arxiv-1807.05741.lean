import OMAStatements.S_arxiv_1807_05741
import Mathlib

namespace OMA.S_arxiv_1807_05741

private theorem w_main :
    (∀ (n : ℕ) (β : ℝ),
      ∑ i, mass₁ n β i = 1 ∧
      expect₁ n β (fun x => x) = 0 ∧
      expect₁ n β (fun x => x ^ 2) = 1 ∧
      expect₁ n β (fun x => x ^ 3) = Real.sqrt n * β ∧
      expect₁ n β (fun x => x ^ 4) = 31 / 16) ∧
    (∀ (n : ℕ) (κ₃ κ₄ : ℝ),
      ∑ i, mass₂ n κ₃ κ₄ i = 1 ∧
      expect₂ n κ₃ κ₄ (fun x => x) = 0 ∧
      expect₂ n κ₃ κ₄ (fun x => x ^ 2) = 1 ∧
      cumulant₃ (expect₂ n κ₃ κ₄ (fun x => x)) (expect₂ n κ₃ κ₄ (fun x => x ^ 2))
          (expect₂ n κ₃ κ₄ (fun x => x ^ 3)) = Real.sqrt n * κ₃ ∧
      cumulant₄ (expect₂ n κ₃ κ₄ (fun x => x)) (expect₂ n κ₃ κ₄ (fun x => x ^ 2))
          (expect₂ n κ₃ κ₄ (fun x => x ^ 3)) (expect₂ n κ₃ κ₄ (fun x => x ^ 4)) = n * κ₄ ∧
      ((∀ i, 0 ≤ mass₂ n κ₃ κ₄ i) → expect₂ n κ₃ κ₄ (fun x => |x| ^ 5) ≤ 8)) := by
  constructor
  · intro n β
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [expect₁, mass₁, vals₁, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring)
  · intro n κ₃ κ₄
    have hsum : ∑ i, mass₂ n κ₃ κ₄ i = 1 := by
      simp only [mass₂, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    have hm1 : expect₂ n κ₃ κ₄ (fun x => x) = 0 := by
      simp only [expect₂, mass₂, vals₂, Fin.sum_univ_five, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hm2 : expect₂ n κ₃ κ₄ (fun x => x ^ 2) = 1 := by
      simp only [expect₂, mass₂, vals₂, Fin.sum_univ_five, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hk3 : cumulant₃ (expect₂ n κ₃ κ₄ (fun x => x)) (expect₂ n κ₃ κ₄ (fun x => x ^ 2))
        (expect₂ n κ₃ κ₄ (fun x => x ^ 3)) = Real.sqrt n * κ₃ := by
      rw [hm1, hm2]
      simp only [cumulant₃, expect₂, mass₂, vals₂, Fin.sum_univ_five, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hk4 : cumulant₄ (expect₂ n κ₃ κ₄ (fun x => x)) (expect₂ n κ₃ κ₄ (fun x => x ^ 2))
        (expect₂ n κ₃ κ₄ (fun x => x ^ 3)) (expect₂ n κ₃ κ₄ (fun x => x ^ 4)) = n * κ₄ := by
      rw [hm1, hm2]
      simp only [cumulant₄, expect₂, mass₂, vals₂, Fin.sum_univ_five, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    refine ⟨hsum, hm1, hm2, hk3, hk4, fun hnn => ?_⟩
    have h1 := hnn 1
    have h3 := hnn 3
    simp only [expect₂, mass₂, vals₂, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h1 h3 ⊢
    norm_num at h1 h3 ⊢
    linarith

end OMA.S_arxiv_1807_05741

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05741.main := OMA.S_arxiv_1807_05741.w_main
