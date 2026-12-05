import OMAStatements.S_mo_248557
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_248557.main := by
  intro X _ p q a b ha hb
  constructor
  · intro x y
    have htri : dist p q ≤ dist x y + (dist x p + dist y q) := by
      have h1 := dist_triangle p x q
      have h2 := dist_triangle x y q
      rw [dist_comm p x] at h1
      linarith
    have hma : min a b ≤ a := min_le_left a b
    have hmb : min a b ≤ b := min_le_right a b
    have hmn : 0 ≤ min a b := le_min ha hb
    have hmul : min a b * dist p q ≤ min a b * (dist x y + (dist x p + dist y q)) :=
      mul_le_mul_of_nonneg_left htri hmn
    nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := x) (y := p), dist_nonneg (x := y) (y := q)]
  · by_cases hab : a ≤ b
    · refine ⟨p, q, ?_⟩
      simp [min_eq_left hab]
    · push_neg at hab
      refine ⟨p, p, ?_⟩
      simp [min_eq_right hab.le]
