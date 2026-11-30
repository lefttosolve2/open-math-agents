import OMAStatements.S_mo_83004

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_83004.main := by
  intro x y a b e ha hb he
  constructor
  · intro hxy
    have hδ : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hev : ∀ᶠ n in atTop, (e n : ℝ) < |x - y| / 4 :=
      (tendsto_order.1 he).2 _ (by positivity)
    filter_upwards [hev] with n hn
    have h1 := ha n
    have h2 := hb n
    have key : (2 * e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by
      have t1 : |x - y| ≤ |x - (a n : ℝ)| + |(a n : ℝ) - (b n : ℝ)| + |y - (b n : ℝ)| := by
        calc |x - y| = |(x - (a n : ℝ)) + ((a n : ℝ) - (b n : ℝ)) - (y - (b n : ℝ))| := by ring_nf
          _ ≤ |(x - (a n : ℝ)) + ((a n : ℝ) - (b n : ℝ))| + |y - (b n : ℝ)| := abs_sub _ _
          _ ≤ |x - (a n : ℝ)| + |(a n : ℝ) - (b n : ℝ)| + |y - (b n : ℝ)| := by
              gcongr; exact abs_add_le _ _
      linarith
    have : ((2 * e n : ℚ) : ℝ) < ((|a n - b n| : ℚ) : ℝ) := by push_cast; exact key
    exact_mod_cast this
  · intro hev hxy
    subst hxy
    obtain ⟨n, hn⟩ := hev.exists
    have h1 := ha n
    have h2 := hb n
    have hr : ((2 * e n : ℚ) : ℝ) < ((|a n - b n| : ℚ) : ℝ) := by exact_mod_cast hn
    push_cast at hr
    have t1 : |(a n : ℝ) - (b n : ℝ)| ≤ |x - (a n : ℝ)| + |x - (b n : ℝ)| := by
      calc |(a n : ℝ) - (b n : ℝ)| = |(x - (b n : ℝ)) - (x - (a n : ℝ))| := by ring_nf
        _ ≤ |x - (b n : ℝ)| + |x - (a n : ℝ)| := abs_sub _ _
        _ = _ := add_comm _ _
    linarith
