import OMAStatements.S_mo_83004
import Mathlib

/-!
# Proof of MO 83004: Certified approximation detects inequality

If `x ≠ y`, then `e n < |x - y| / 4` eventually, so `|a n - b n| > |x - y| - 2 * e n > 2 * e n`.
Conversely, if `x = y`, the triangle inequality gives `|a n - b n| ≤ 2 * e n` for all `n`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_83004.main := by
  intro x y a b e hxa hyb he
  constructor
  · intro hxy
    have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hev : ∀ᶠ n in Filter.atTop, (e n : ℝ) < |x - y| / 4 :=
      he.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev] with n hn
    have hxa_n := hxa n
    have hyb_n := hyb n
    have htri : |x - y| ≤ |x - (a n : ℝ)| + |(a n : ℝ) - (b n : ℝ)| + |y - (b n : ℝ)| := by
      have h1 : x - y = (x - (a n : ℝ)) + ((a n : ℝ) - (b n : ℝ)) + ((b n : ℝ) - y) := by ring
      calc
        |x - y| = |(x - (a n : ℝ)) + ((a n : ℝ) - (b n : ℝ)) + ((b n : ℝ) - y)| := by rw [h1]
        _ ≤ |(x - (a n : ℝ)) + ((a n : ℝ) - (b n : ℝ))| + |(b n : ℝ) - y| := abs_add_le _ _
        _ ≤ (|x - (a n : ℝ)| + |(a n : ℝ) - (b n : ℝ)|) + |y - (b n : ℝ)| :=
          add_le_add (abs_add_le _ _) (by rw [abs_sub_comm])
    have hreal : (2 * (e n : ℝ)) < |(a n : ℝ) - (b n : ℝ)| := by linarith
    exact_mod_cast hreal
  · intro hev hxy
    subst hxy
    rcases hev.exists with ⟨n, hn⟩
    have hxa_n := hxa n
    have hyb_n := hyb n
    have hreal : (2 * (e n : ℝ)) < |(a n : ℝ) - (b n : ℝ)| := by exact_mod_cast hn
    have htri : |(a n : ℝ) - (b n : ℝ)| ≤ |x - (a n : ℝ)| + |x - (b n : ℝ)| := by
      have h1 : (a n : ℝ) - (b n : ℝ) = ((a n : ℝ) - x) + (x - (b n : ℝ)) := by ring
      calc
        |(a n : ℝ) - (b n : ℝ)| = |((a n : ℝ) - x) + (x - (b n : ℝ))| := by rw [h1]
        _ ≤ |(a n : ℝ) - x| + |x - (b n : ℝ)| := abs_add_le _ _
        _ = |x - (a n : ℝ)| + |x - (b n : ℝ)| := by rw [abs_sub_comm]
    linarith
