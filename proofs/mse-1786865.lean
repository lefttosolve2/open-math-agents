import OMAStatements.S_mse_1786865
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1786865.main := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioo]
  have E : ∀ y : ℝ, 2 * y - 3 ≠ 0 → y - 3 ≠ 0 → (y + 1) / (2 * y - 3) - 1 / (y - 3) = y * (y - 4) / ((2 * y - 3) * (y - 3)) := by
    intro y h1 h2
    rw [div_sub_div _ _ h1 h2]
    ring
  constructor
  · rintro ⟨h1, h2, h⟩
    have h1' : 2 * x - 3 ≠ 0 := fun h' => h1 (by linarith)
    have h2' : x - 3 ≠ 0 := fun h' => h2 (by linarith)
    have hn := sub_neg.2 h
    rw [E x h1' h2', div_neg_iff] at hn
    rcases lt_or_gt_of_ne h1 with ha | ha <;> rcases lt_or_gt_of_ne h2 with hb | hb
    · rcases hn with ⟨hn1, hn2⟩ | ⟨hn1, hn2⟩
      · exfalso
        nlinarith [mul_pos (by linarith : (0:ℝ) < 3 - 2 * x) (by linarith : (0:ℝ) < 3 - x)]
      · exact Or.inl ⟨by nlinarith, ha⟩
    · exfalso
      linarith
    · exfalso
      rcases hn with ⟨hn1, hn2⟩ | ⟨hn1, hn2⟩
      · nlinarith [mul_pos (by linarith : (0:ℝ) < x) (by linarith : (0:ℝ) < 4 - x)]
      · nlinarith [mul_pos (by linarith : (0:ℝ) < 2 * x - 3) (by linarith : (0:ℝ) < 3 - x)]
    · rcases hn with ⟨hn1, hn2⟩ | ⟨hn1, hn2⟩
      · exfalso
        nlinarith [mul_pos (by linarith : (0:ℝ) < 2 * x - 3) (by linarith : (0:ℝ) < x - 3)]
      · exact Or.inr ⟨hb, by nlinarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨fun h => by linarith, fun h => by linarith, ?_⟩
      rw [← sub_neg, E x (fun h => by linarith) (fun h => by linarith), div_neg_iff]
      right
      exact ⟨by nlinarith [mul_pos h1 (by linarith : (0:ℝ) < 4 - x)], by nlinarith [mul_pos (by linarith : (0:ℝ) < 3 - 2 * x) (by linarith : (0:ℝ) < 3 - x)]⟩
    · refine ⟨fun h => by linarith, fun h => by linarith, ?_⟩
      rw [← sub_neg, E x (fun h => by linarith) (fun h => by linarith), div_neg_iff]
      right
      exact ⟨by nlinarith [mul_pos (by linarith : (0:ℝ) < x) (by linarith : (0:ℝ) < 4 - x)], by nlinarith [mul_pos (by linarith : (0:ℝ) < 2 * x - 3) (by linarith : (0:ℝ) < x - 3)]⟩
