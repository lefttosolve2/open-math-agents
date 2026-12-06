import OMAStatements.S_mse_1415370
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1415370.main := by
  intro p1 p2 p3 q1 q2 q3 h12 h13 h23
  have s12 : p1 - p2 ≠ 0 := sub_ne_zero.mpr h12
  have s13 : p1 - p3 ≠ 0 := sub_ne_zero.mpr h13
  have s23 : p2 - p3 ≠ 0 := sub_ne_zero.mpr h23
  have s21 : p2 - p1 ≠ 0 := sub_ne_zero.mpr h12.symm
  have s31 : p3 - p1 ≠ 0 := sub_ne_zero.mpr h13.symm
  have s32 : p3 - p2 ≠ 0 := sub_ne_zero.mpr h23.symm
  have uniq : ∀ a b c a' b' c' : ℝ, a * p1 ^ 2 + b * p1 + c = a' * p1 ^ 2 + b' * p1 + c' →
      a * p2 ^ 2 + b * p2 + c = a' * p2 ^ 2 + b' * p2 + c' →
      a * p3 ^ 2 + b * p3 + c = a' * p3 ^ 2 + b' * p3 + c' → a = a' ∧ b = b' ∧ c = c' := by
    intro a b c a' b' c' e1 e2 e3
    have f1 : (p1 - p2) * ((a - a') * (p1 + p2) + (b - b')) = 0 := by linear_combination e1 - e2
    have f2 : (p1 - p3) * ((a - a') * (p1 + p3) + (b - b')) = 0 := by linear_combination e1 - e3
    have g1 := (mul_eq_zero.mp f1).resolve_left s12
    have g2 := (mul_eq_zero.mp f2).resolve_left s13
    have g3 : (a - a') * (p2 - p3) = 0 := by linear_combination g1 - g2
    have ha : a = a' := by
      have := (mul_eq_zero.mp g3).resolve_right s23
      linarith
    have hb : b = b' := by
      rw [ha] at g1
      linarith
    refine ⟨ha, hb, ?_⟩
    rw [ha, hb] at e1
    linarith
  obtain ⟨a, b, c, E1, E2, E3⟩ : ∃ a b c : ℝ, q1 = a * p1 ^ 2 + b * p1 + c ∧
      q2 = a * p2 ^ 2 + b * p2 + c ∧ q3 = a * p3 ^ 2 + b * p3 + c :=
    ⟨q1 / ((p1 - p2) * (p1 - p3)) + q2 / ((p2 - p1) * (p2 - p3)) + q3 / ((p3 - p1) * (p3 - p2)),
     -(q1 * (p2 + p3) / ((p1 - p2) * (p1 - p3)) + q2 * (p1 + p3) / ((p2 - p1) * (p2 - p3))
        + q3 * (p1 + p2) / ((p3 - p1) * (p3 - p2))),
     q1 * p2 * p3 / ((p1 - p2) * (p1 - p3)) + q2 * p1 * p3 / ((p2 - p1) * (p2 - p3))
        + q3 * p1 * p2 / ((p3 - p1) * (p3 - p2)),
     by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
  refine ⟨(a, b, c), ⟨E1, E2, E3⟩, ?_⟩
  rintro ⟨a', b', c'⟩ ⟨h1, h2, h3⟩
  obtain ⟨x, y, z⟩ := uniq a' b' c' a b c (h1.symm.trans E1) (h2.symm.trans E2) (h3.symm.trans E3)
  rw [x, y, z]
