import OMAStatements.S_arxiv_2404_07013

theorem OMA.X_arxiv_2404_07013.small {p s t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs : 0 ≤ s) (hst : s ≤ t) : |t ^ p - s ^ p| ≤ |t - s| ^ p := by
  have hle : s ^ p ≤ t ^ p := Real.rpow_le_rpow hs hst hp0
  rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hst)]
  have := Real.rpow_add_le_add_rpow hs (sub_nonneg.mpr hst) hp0 hp1
  rw [add_sub_cancel] at this
  linarith

theorem OMA.X_arxiv_2404_07013.big {p s t T : ℝ} (hp : 1 ≤ p)
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    |t ^ p - s ^ p| ≤ p * T ^ (p - 1) * |t - s| := by
  have hp0 : 0 ≤ p := by linarith
  have hle : s ^ p ≤ t ^ p := Real.rpow_le_rpow hs hst hp0
  rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hst)]
  rcases eq_or_lt_of_le (hs.trans hst) with ht0 | ht0
  · have : s = 0 := le_antisymm (ht0 ▸ hst) hs
    subst this; rw [← ht0]; simp
  · have hr : -1 ≤ s / t - 1 := by
      have : 0 ≤ s / t := div_nonneg hs ht0.le
      linarith
    have hb := one_add_mul_self_le_rpow_one_add hr hp
    rw [add_sub_cancel, Real.div_rpow hs ht0.le] at hb
    have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht0 p
    rw [le_div_iff₀ htp] at hb
    have htp' : t ^ p = t ^ (p - 1) * t := by
      rw [← Real.rpow_add_one ht0.ne']; ring_nf
    have key : t ^ p - s ^ p ≤ p * t ^ (p - 1) * (t - s) := by
      have e : (1 + p * (s / t - 1)) * t ^ p = t ^ p - p * t ^ (p - 1) * (t - s) := by
        rw [htp']; field_simp; ring
      linarith
    have hTt : t ^ (p - 1) ≤ T ^ (p - 1) :=
      Real.rpow_le_rpow ht0.le htT (by linarith)
    have : p * t ^ (p - 1) * (t - s) ≤ p * T ^ (p - 1) * (t - s) := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hst)
      exact mul_le_mul_of_nonneg_left hTt hp0
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07013.main := by
  intro H T t s hH ht hs
  constructor
  · intro hH2
    rcases le_total s t with h | h
    · exact OMA.X_arxiv_2404_07013.small (by linarith) (by linarith) hs.1 h
    · rw [abs_sub_comm, abs_sub_comm t s]
      exact OMA.X_arxiv_2404_07013.small (by linarith) (by linarith) ht.1 h
  · intro hH2
    rcases le_total s t with h | h
    · exact OMA.X_arxiv_2404_07013.big (by linarith) hs.1 h ht.2
    · rw [abs_sub_comm, abs_sub_comm t s]
      exact OMA.X_arxiv_2404_07013.big (by linarith) ht.1 h hs.2
