import OMAStatements.S_mo_83004

/-!
# mo-83004: certified approximation detects inequality

If `x ≠ y`, then `e n < |x - y| / 4` eventually, and the triangle inequality gives
`|a n - b n| ≥ |x - y| - 2 e n > 2 e n`. Conversely, if `x = y` then `|a n - b n| ≤ 2 e n` for every `n`,
so the eventual certificate (atTop on `ℕ` is nontrivial) is impossible.
-/

-- Problem: MathOverflow 83004 (certified approximation detects inequality)
-- Credit: @SulkBash

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_83004.main := by
  intro x y a b e ha hb hlim
  constructor
  · intro hxy
    have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hev : ∀ᶠ n in atTop, (e n : ℝ) < |x - y| / 4 :=
      hlim.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev] with n hn
    have h1 := ha n
    have h2 := hb n
    have key : (2 * e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by
      rw [abs_le] at h1 h2
      rcases abs_cases ((a n : ℝ) - b n) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
        rcases abs_cases (x - y) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
        rw [h3] <;> rw [h4] at hn <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have : ((2 * e n : ℚ) : ℝ) < ((|a n - b n| : ℚ) : ℝ) := by push_cast; exact key
    exact_mod_cast this
  · intro h hxy
    subst hxy
    obtain ⟨n, hn⟩ := h.exists
    have h1 := ha n
    have h2 := hb n
    have key : |(a n : ℝ) - (b n : ℝ)| ≤ 2 * e n := by
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have : ((2 * e n : ℚ) : ℝ) < ((|a n - b n| : ℚ) : ℝ) := by exact_mod_cast hn
    push_cast at this
    linarith
