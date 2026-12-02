import OMAStatements.S_mo_83004
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_83004.main := by
  intro x y a b e ha hb he
  constructor
  · intro hxy
    have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hev : ∀ᶠ n in Filter.atTop, (e n : ℝ) < |x - y| / 4 :=
      he.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev] with n hn
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp (ha n)
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp (hb n)
    have hdif : |x - y| ≤ |(a n : ℝ) - (b n : ℝ)| + 2 * (e n : ℝ) := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [neg_abs_le ((a n : ℝ) - (b n : ℝ))]
      · linarith [le_abs_self ((a n : ℝ) - (b n : ℝ))]
    have hh : 2 * (e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by linarith
    exact_mod_cast hh
  · intro hev hxy
    obtain ⟨n, hn⟩ := hev.exists
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp (ha n)
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp (hb n)
    have hle : |(a n : ℝ) - (b n : ℝ)| ≤ 2 * (e n : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hh : 2 * (e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by exact_mod_cast hn
    exact hh.not_ge hle
