import OMAStatements.S_mo_445912
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_445912.main := by
  intro V _ _ T hT
  have hreal : ∀ (a b : ℝ) (x y : V),
      T x = a • x - b • y →
      T y = a • y + b • x →
      (x, y) ≠ (0, 0) →
      b = 0 := by
    intro a b x y hx hy hne
    have hsym' : a * ⟪x, y⟫_ℝ - b * ⟪y, y⟫_ℝ = a * ⟪x, y⟫_ℝ + b * ⟪x, x⟫_ℝ := by
      calc
        a * ⟪x, y⟫_ℝ - b * ⟪y, y⟫_ℝ = ⟪a • x, y⟫_ℝ - ⟪b • y, y⟫_ℝ := by
          rw [real_inner_smul_left, real_inner_smul_left]
        _ = ⟪a • x - b • y, y⟫_ℝ := by rw [inner_sub_left]
        _ = ⟪T x, y⟫_ℝ := by rw [hx]
        _ = ⟪x, T y⟫_ℝ := hT x y
        _ = ⟪x, a • y + b • x⟫_ℝ := by rw [hy]
        _ = ⟪x, a • y⟫_ℝ + ⟪x, b • x⟫_ℝ := by rw [inner_add_right]
        _ = a * ⟪x, y⟫_ℝ + b * ⟪x, x⟫_ℝ := by
          rw [real_inner_smul_right, real_inner_smul_right]
    have hb : b * (⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ) = 0 := by
      nlinarith [hsym']
    have hnotboth : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h
      simp only [not_or, not_not] at h
      exact hne (Prod.ext h.1 h.2)
    have hpos : 0 < ⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ := by
      rcases hnotboth with hx0 | hy0
      · have hxpos : 0 < ⟪x, x⟫_ℝ := real_inner_self_pos.2 hx0
        have hynonneg : 0 ≤ ⟪y, y⟫_ℝ := real_inner_self_nonneg
        linarith
      · have hypos : 0 < ⟪y, y⟫_ℝ := real_inner_self_pos.2 hy0
        have hxnonneg : 0 ≤ ⟪x, x⟫_ℝ := real_inner_self_nonneg
        linarith
    have hsum_ne : ⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ ≠ 0 := ne_of_gt hpos
    exact (mul_eq_zero.mp hb).resolve_right hsum_ne
  constructor
  · exact hreal
  · intro a b
    constructor
    · rintro ⟨x, y, hne, hx, hy⟩
      have hb : b = 0 := hreal a b x y hx hy hne
      refine ⟨hb, ?_⟩
      have hnotboth : x ≠ 0 ∨ y ≠ 0 := by
        by_contra h
        simp only [not_or, not_not] at h
        exact hne (Prod.ext h.1 h.2)
      rcases hnotboth with hx0 | hy0
      · refine ⟨x, hx0, ?_⟩
        simpa [hb] using hx
      · refine ⟨y, hy0, ?_⟩
        simpa [hb] using hy
    · rintro ⟨hb, v, hv0, hv⟩
      refine ⟨v, 0, ?_, ?_, ?_⟩
      · intro h
        exact hv0 (congrArg Prod.fst h)
      · simpa [hb] using hv
      · simp [hb]
