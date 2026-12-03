import OMAStatements.S_arxiv_2301_06318
import Mathlib

/-!
First part: all the terms on the left of the adjacency inequality are nonnegative, so
`β |E u| ≤ ζ` and `β |E v| ≤ ζ`. Second part: the rescaled inequality is the original one divided
by `ζ > 0`, because `dist (ζ⁻¹ x) (ζ⁻¹ y) = ζ⁻¹ dist x y` and `|β t / ζ| = β |t| / ζ`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_06318.main := by
  intro V d x _ E ζ β hζ hβ
  constructor
  · intro u v h
    obtain ⟨_, h2⟩ := h
    have hd : 0 ≤ dist (x u) (x v) := dist_nonneg
    have h3 : 0 ≤ |E u - E v| := abs_nonneg _
    have hu : 0 ≤ |E u| := abs_nonneg _
    have hv : 0 ≤ |E v| := abs_nonneg _
    constructor
    · rw [le_div_iff₀ hβ]
      nlinarith [mul_nonneg hβ.le hv, mul_nonneg hβ.le h3]
    · rw [le_div_iff₀ hβ]
      nlinarith [mul_nonneg hβ.le hu, mul_nonneg hβ.le h3]
  · intro u v _ _
    show (u ≠ v ∧ dist (x u) (x v) + β * (|E u| + |E v| + |E u - E v|) ≤ ζ) ↔
      (u ≠ v ∧ dist (ζ⁻¹ • x u) (ζ⁻¹ • x v)
        + 1 * (|β * E u / ζ| + |β * E v / ζ| + |β * E u / ζ - β * E v / ζ|) ≤ 1)
    refine and_congr Iff.rfl ?_
    have e1 : dist (ζ⁻¹ • x u) (ζ⁻¹ • x v) = ζ⁻¹ * dist (x u) (x v) := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hζ)]
    have e2 : ∀ t : ℝ, |β * t / ζ| = β * |t| / ζ := by
      intro t
      rw [abs_div, abs_mul, abs_of_pos hβ, abs_of_pos hζ]
    have e3 : |β * E u / ζ - β * E v / ζ| = β * |E u - E v| / ζ := by
      rw [← e2 (E u - E v)]
      congr 1
      ring
    have e4 : ζ⁻¹ * dist (x u) (x v)
        + (β * |E u| / ζ + β * |E v| / ζ + β * |E u - E v| / ζ)
        = (dist (x u) (x v) + β * (|E u| + |E v| + |E u - E v|)) / ζ := by
      ring
    rw [e1, e2 (E u), e2 (E v), e3, one_mul, e4, div_le_one hζ]
