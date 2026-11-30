import OMAStatements.S_mo_83004

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_83004.main := by
  intro x y a b e ha hb hlim
  constructor
  · intro h
    have hp : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr h)
    have hd : 0 < |x-y|/4 := by positivity
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hlim (|x-y|/4) hd
    filter_upwards [eventually_ge_atTop N] with n hn
    have he := hN n hn
    rw [Real.dist_eq,sub_zero] at he
    have epos : 0 ≤ (e n:ℝ) := (abs_nonneg _).trans (ha n)
    rw [abs_of_nonneg epos] at he
    have htri : |x-y| ≤ |(a n:ℝ)-(b n:ℝ)|+2*e n := by
      apply abs_le.mpr
      constructor <;>
        linarith only [(abs_le.mp (ha n)).1,(abs_le.mp (ha n)).2,
          (abs_le.mp (hb n)).1,(abs_le.mp (hb n)).2,
          le_abs_self ((a n:ℝ)-(b n:ℝ)), neg_le_abs ((a n:ℝ)-(b n:ℝ))]
    have hstrict : 2*(e n:ℝ) < |(a n:ℝ)-(b n:ℝ)| := by linarith only [htri,he]
    exact_mod_cast hstrict
  · intro h hx
    obtain ⟨n,hn⟩ := h.exists
    have hs : 2*(e n:ℝ) < |(a n:ℝ)-(b n:ℝ)| := by exact_mod_cast hn
    rw [hx] at ha
    have hbound : |(a n:ℝ)-(b n:ℝ)| ≤ 2*(e n:ℝ) := by
      apply abs_le.mpr
      constructor <;>
        linarith only [(abs_le.mp (ha n)).1,(abs_le.mp (ha n)).2,
          (abs_le.mp (hb n)).1,(abs_le.mp (hb n)).2]
    exact (not_lt_of_ge hbound) hs