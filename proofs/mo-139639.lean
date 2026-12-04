import OMAStatements.S_mo_139639
import Mathlib

/-!
For a fixed integer abscissa x, an integer ordinate strictly between the two lower lines and the two
upper lines exists iff the least integer above both lower lines, the floor of their max plus one,
is below both upper lines. Any such x satisfies min l u < x < max l u (subtract the inequalities and
divide by a - c), so it lies in the finite range of the statement.
-/

theorem OMA.solution : type_of% @OMA.S_mo_139639.main := by
  intro a c b₁ b₂ b₃ b₄ hac l u
  have key : ∀ x : ℤ, (∃ y : ℤ, (y : ℝ) < a * x + b₁ ∧ a * x + b₂ < y ∧
      (y : ℝ) < c * x + b₃ ∧ c * x + b₄ < y) ↔
      ((⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) < min (a * x + b₁) (c * x + b₃) := by
    intro x
    constructor
    · rintro ⟨y, h1, h2, h3, h4⟩
      have hy : ⌊max (a * x + b₂) (c * x + b₄)⌋ < y := by
        rw [Int.floor_lt]
        exact max_lt h2 h4
      have hy' : ((⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) ≤ y := by
        exact_mod_cast hy
      exact lt_of_le_of_lt hy' (lt_min h1 h3)
    · intro h
      have h0 : max (a * x + b₂) (c * x + b₄) <
          ((⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) := by
        rw [Int.cast_add, Int.cast_one]
        exact Int.lt_floor_add_one _
      rw [lt_min_iff] at h
      rw [max_lt_iff] at h0
      exact ⟨_, h.1, h0.1, h.2, h0.2⟩
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4⟩
    have hlu : min l u < x ∧ (x : ℝ) < max l u := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hac) with hn | hp
      · have hl : (x : ℝ) < l := by
          show (x : ℝ) < (b₄ - b₁) / (a - c)
          rw [lt_div_iff_of_neg hn]
          linarith
        have hu : u < x := by
          show (b₃ - b₂) / (a - c) < x
          rw [div_lt_iff_of_neg hn]
          linarith
        exact ⟨lt_of_le_of_lt (min_le_right _ _) hu, lt_of_lt_of_le hl (le_max_left _ _)⟩
      · have hl : l < x := by
          show (b₄ - b₁) / (a - c) < x
          rw [div_lt_iff₀ hp]
          linarith
        have hu : (x : ℝ) < u := by
          show (x : ℝ) < (b₃ - b₂) / (a - c)
          rw [lt_div_iff₀ hp]
          linarith
        exact ⟨lt_of_le_of_lt (min_le_left _ _) hl, lt_of_lt_of_le hu (le_max_right _ _)⟩
    have hf := Int.floor_lt.mpr hlu.1
    have hc := Int.lt_ceil.mpr hlu.2
    refine ⟨x, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (key x).1 ⟨y, h1, h2, h3, h4⟩⟩
  · rintro ⟨x, -, hx⟩
    obtain ⟨y, hy⟩ := (key x).2 hx
    exact ⟨x, y, hy⟩
