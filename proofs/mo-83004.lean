import OMAStatements.S_mo_83004

open OMA.S_mo_83004
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_83004.main := by
  intro x y a b e hx hy he
  constructor
  · intro hxy
    have hdist : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hsmall : ∀ᶠ n in atTop, (e n : ℝ) < |x - y| / 4 :=
      (tendsto_order.1 he).2 _ (by linarith)
    filter_upwards [hsmall] with n hn
    have htri : |x - y| ≤
        |x - (a n : ℝ)| + |(a n : ℝ) - (b n : ℝ)| + |y - (b n : ℝ)| := by
      calc
        |x - y| ≤ |x - (a n : ℝ)| + |(a n : ℝ) - y| := abs_sub_le _ _ _
        _ ≤ |x - (a n : ℝ)| +
            (|(a n : ℝ) - (b n : ℝ)| + |(b n : ℝ) - y|) := by
          linarith [abs_sub_le (a n : ℝ) (b n : ℝ) y]
        _ = |x - (a n : ℝ)| + |(a n : ℝ) - (b n : ℝ)| +
            |y - (b n : ℝ)| := by
          rw [abs_sub_comm (b n : ℝ) y]
          ring
    have hreal : 2 * (e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by
      have hxn := hx n
      have hyn := hy n
      linarith
    exact_mod_cast hreal
  · intro hcert hxy
    subst y
    obtain ⟨n, hn⟩ := hcert.exists
    have hnr : 2 * (e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by
      exact_mod_cast hn
    have htri := abs_sub_le (a n : ℝ) x (b n : ℝ)
    rw [abs_sub_comm (a n : ℝ) x] at htri
    have hxn := hx n
    have hyn := hy n
    linarith
