import OMAStatements.S_mo_280601

namespace OMA.P_mo_280601
open OMA.S_mo_280601

theorem solution : ∀ s : ℝ, 0 < s → s^2=3 →
  (∀ i, ∑ k, p s i k * p s i k = 1) ∧
  (∀ i j, i ≠ j → ∑ k, p s i k * p s j k = -(1:ℝ)/3) := by
  intro s hs hs2
  have hs0 : s ≠ 0 := ne_of_gt hs
  constructor
  · rintro ⟨a, b⟩
    cases a <;> cases b <;>
    · simp only [p, Fin.sum_univ_three, ↓reduceIte, Bool.false_eq_true,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hs0]
      linarith
  · rintro ⟨a, b⟩ ⟨c, d⟩ hne
    cases a <;> cases b <;> cases c <;> cases d <;>
    first
    | exact absurd rfl hne
    | (simp only [p, Fin.sum_univ_three, ↓reduceIte, Bool.false_eq_true,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
       field_simp [hs0]; linarith)

end OMA.P_mo_280601

theorem OMA.solution : type_of% @OMA.S_mo_280601.main := OMA.P_mo_280601.solution
