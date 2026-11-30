import OMAStatements.S_mo_187680
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187680.main := by
  intro K _ a b hab
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  refine ⟨by simp [Matrix.det_fin_two]; exact hba, ?_⟩
  rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hy : (b - a) * (y1 - y2) = 0 := by linear_combination h2 - h1
  have hy' : y1 = y2 := by
    rcases mul_eq_zero.1 hy with h | h
    · exact absurd h hba
    · exact sub_eq_zero.1 h
  subst hy'
  have : x1 = x2 := by linear_combination h1
  rw [this]
