import OMAStatements.S_arxiv_2106_06668
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_2106_06668

theorem separated_sphere_equations
    {x₁ x₂ y u a b d c : ℝ} (hu : 0 ≤ u) (hd : 1 ≤ |d|) (hc : c ^ 2 = 4 / 3)
    (hx : x₂ - x₁ = 2 * d) (hab : a - b = 4 * d * (y + c))
    (ha : (x₁ ^ 2 + y ^ 2 + u) ^ 2 + a ^ 2 = 16 / 9)
    (hb : (x₂ ^ 2 + y ^ 2 + u) ^ 2 + b ^ 2 = 16 / 9) : False := by
  let A := x₁ ^ 2 + y ^ 2 + u
  let B := x₂ ^ 2 + y ^ 2 + u
  change A ^ 2 + a ^ 2 = 16 / 9 at ha
  change B ^ 2 + b ^ 2 = 16 / 9 at hb
  have hA₀ : 0 ≤ A := by
    dsimp [A]
    positivity
  have hB₀ : 0 ≤ B := by
    dsimp [B]
    positivity
  have hA : A ≤ 4 / 3 := (sq_le_sq₀ hA₀ (by norm_num)).mp (by
    nlinarith only [ha, sq_nonneg a])
  have hB : B ≤ 4 / 3 := (sq_le_sq₀ hB₀ (by norm_num)).mp (by
    nlinarith only [hb, sq_nonneg b])
  have hd₂ : 1 ≤ d ^ 2 := (one_le_sq_iff_one_le_abs d).mpr hd
  have hx₂ : (x₂ - x₁) ^ 2 = (2 * d) ^ 2 := by rw [hx]
  -- The two horizontal squares control the distance between the centers.
  have hsum : 2 + 2 * y ^ 2 ≤ A + B := by
    dsimp [A, B]
    nlinarith only [hd₂, hx₂, hu, sq_nonneg (x₁ + x₂)]
  have hy : |y| ≤ |c / 2| := sq_le_sq.mp (by
    nlinarith only [hsum, hA, hB, hc])
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hy
  have hyc : |c| / 2 ≤ |y + c| := by
    have ht : |c| ≤ |y + c| + |y| := by
      simpa only [show y + c + -y = c by ring, abs_neg] using abs_add_le (y + c) (-y)
    linarith only [hy, ht]
  -- The bound on y forces a lower bound on the vertical difference.
  have hgap : 2 * |c| ≤ |a - b| := by
    rw [hab, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hm := mul_le_mul hd hyc (by positivity : 0 ≤ |c| / 2) (abs_nonneg d)
    linarith only [hm]
  have hgap₂ : (2 * c) ^ 2 ≤ (a - b) ^ 2 := sq_le_sq.mpr (by
    simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hgap)
  have hsum₂ : (2 : ℝ) ^ 2 ≤ (A + B) ^ 2 :=
    (sq_le_sq₀ (by norm_num) (add_nonneg hA₀ hB₀)).mpr (by
      linarith only [hsum, sq_nonneg y])
  nlinarith only [ha, hb, hc, hgap₂, hsum₂, sq_nonneg (A - B), sq_nonneg (a + b)]

theorem distinct_index_gap {j k : ℤ} (hjk : j ≠ k) :
    1 ≤ |(k : ℝ) - (j : ℝ)| := by
  have hd : (1 : ℤ) ≤ |k - j| := by
    rcases lt_or_gt_of_ne hjk with h | h
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega
  exact_mod_cast hd

theorem vertical_offset_sq : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

end OMA.S_arxiv_2106_06668

open OMA.S_arxiv_2106_06668

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06668.main := by
  constructor
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro ⟨x, y, t, u⟩ ⟨hu, ha⟩ ⟨_, hb⟩
    refine separated_sphere_equations hu (distinct_index_gap hjk) vertical_offset_sq
      ?_ ?_ ha hb
    · ring
    · ring
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro ⟨x, y, t, u⟩ ⟨hu, ha⟩ ⟨_, hb⟩
    have hc : (-(2 / Real.sqrt 3)) ^ 2 = 4 / 3 := by
      rw [neg_sq, vertical_offset_sq]
    refine separated_sphere_equations hu (distinct_index_gap hjk) hc ?_ ?_ ha hb
    · ring
    · ring
