import OMAStatements.S_mo_83004
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_83004.main := by
  intro x y a b e ha hb he
  constructor
  · intro hxy
    have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hev : ∀ᶠ n in atTop, (e n : ℝ) < |x - y| / 4 := he.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev] with n hn
    have h1 := ha n
    have h2 := hb n
    have key : |x - y| ≤ |x - a n| + |((a n : ℚ) : ℝ) - b n| + |y - b n| := by
      calc |x - y| = |(x - a n) + ((a n : ℝ) - b n) - (y - b n)| := by ring_nf
        _ ≤ |(x - a n) + ((a n : ℝ) - b n)| + |y - b n| := abs_sub _ _
        _ ≤ |x - a n| + |((a n : ℚ) : ℝ) - b n| + |y - b n| := by
          gcongr; exact abs_add_le _ _
    have hq : (2 * e n : ℝ) < |((a n : ℚ) : ℝ) - b n| := by linarith
    exact_mod_cast hq
  · intro hev hxy
    subst hxy
    obtain ⟨n, hn⟩ := hev.exists
    have h1 := ha n
    have h2 := hb n
    have : |((a n : ℚ) : ℝ) - b n| ≤ 2 * e n := by
      calc |((a n : ℚ) : ℝ) - b n| = |(x - b n) - (x - a n)| := by ring_nf
        _ ≤ |x - b n| + |x - a n| := abs_sub _ _
        _ ≤ 2 * e n := by linarith
    have hn' : (2 * e n : ℝ) < |((a n : ℚ) : ℝ) - b n| := by exact_mod_cast hn
    linarith
