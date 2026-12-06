import OMAStatements.S_arxiv_2403_01531

open OMA.S_arxiv_2403_01531

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531.main := by
  constructor
  · rintro k hk
    refine Set.disjoint_left.mpr ?_
    rintro ⟨a, b, c, d⟩ h1 h2
    simp only [starSphere, Set.mem_ofPred_eq] at h1 h2
    obtain ⟨hd, h1b⟩ := h1
    obtain ⟨-, h2b⟩ := h2
    have hA : (a ^ 2 + b ^ 2 + d) ^ 2 + c ^ 2 = 1 := by simpa using h1b
    have hB : ((a + 2 * (k : ℝ)) ^ 2 + b ^ 2 + d) ^ 2 + (c - 4 * (k : ℝ) * b) ^ 2 = 1 := h2b
    have hsa : (0 : ℝ) ≤ a ^ 2 := sq_nonneg a
    have hsb : (0 : ℝ) ≤ b ^ 2 := sq_nonneg b
    have hsc : (0 : ℝ) ≤ c ^ 2 := sq_nonneg c
    have hsY : (0 : ℝ) ≤ (a + 2 * (k : ℝ)) ^ 2 := sq_nonneg _
    have hsZ : (0 : ℝ) ≤ (c - 4 * (k : ℝ) * b) ^ 2 := sq_nonneg _
    have hX1 : (a ^ 2 + b ^ 2 + d) ^ 2 ≤ 1 := by linarith only [hsc, hA]
    have hXabs : |a ^ 2 + b ^ 2 + d| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      exact hX1
    have hX2 : a ^ 2 + b ^ 2 + d ≤ 1 := by
      rw [abs_le] at hXabs
      linarith only [hXabs.2]
    have ha2 : a ^ 2 ≤ 1 := by linarith only [hsa, hsb, hd, hX2]
    have haabs : |a| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      exact ha2
    rw [abs_le] at haabs
    have ha_ge : -(1 : ℝ) ≤ a := by linarith only [haabs.1]
    have ha_le : a ≤ 1 := by linarith only [haabs.2]
    have hY1 : ((a + 2 * (k : ℝ)) ^ 2 + b ^ 2 + d) ^ 2 ≤ 1 := by linarith only [hsZ, hB]
    have hYabs : |(a + 2 * (k : ℝ)) ^ 2 + b ^ 2 + d| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      exact hY1
    have hY2 : (a + 2 * (k : ℝ)) ^ 2 + b ^ 2 + d ≤ 1 := by
      rw [abs_le] at hYabs
      linarith only [hYabs.2]
    have hY3 : (a + 2 * (k : ℝ)) ^ 2 ≤ 1 := by linarith only [hsY, hsb, hd, hY2]
    have habs : |a + 2 * (k : ℝ)| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      exact hY3
    rw [abs_le] at habs
    have hb1 : -(1 : ℝ) ≤ a + 2 * (k : ℝ) := by linarith only [habs.1]
    have hb2 : a + 2 * (k : ℝ) ≤ 1 := by linarith only [habs.2]
    have hkR_up : (k : ℝ) ≤ 1 := by
      have h2 : 2 * (k : ℝ) ≤ 2 := by linarith only [hb2, ha_ge]
      linarith only [h2]
    have hkR_low : (-1 : ℝ) ≤ (k : ℝ) := by
      have h2 : -2 ≤ 2 * (k : ℝ) := by linarith only [hb1, ha_le]
      linarith only [h2]
    rcases (by rw [le_abs] at hk; exact hk) with h | h
    · have h2 : ((2 : ℤ) : ℝ) ≤ ((k : ℤ) : ℝ) := Int.cast_le.mpr h
      push_cast at h2
      linarith only [h2, hkR_up]
    · have h2 : ((2 : ℤ) : ℝ) ≤ ((-k : ℤ) : ℝ) := Int.cast_le.mpr h
      push_cast at h2
      linarith only [h2, hkR_low]
  · ext p
    constructor
    · intro hp
      obtain ⟨h1, h2⟩ := hp
      rcases p with ⟨a, b, c, d⟩
      simp only [starSphere, Set.mem_ofPred_eq] at h1 h2
      obtain ⟨hd, h1b⟩ := h1
      obtain ⟨-, h2b⟩ := h2
      have hA : (a ^ 2 + b ^ 2 + d) ^ 2 + c ^ 2 = 1 := by simpa using h1b
      have hB : ((a + 2) ^ 2 + b ^ 2 + d) ^ 2 + (c - 4 * b) ^ 2 = 1 := by simpa using h2b
      have hsa : (0 : ℝ) ≤ a ^ 2 := sq_nonneg a
      have hsb : (0 : ℝ) ≤ b ^ 2 := sq_nonneg b
      have hsc : (0 : ℝ) ≤ c ^ 2 := sq_nonneg c
      have hsZ : (0 : ℝ) ≤ (c - 4 * b) ^ 2 := sq_nonneg _
      have hX1 : (a ^ 2 + b ^ 2 + d) ^ 2 ≤ 1 := by linarith only [hsc, hA]
      have hXabs : |a ^ 2 + b ^ 2 + d| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]
        exact hX1
      have hX2 : a ^ 2 + b ^ 2 + d ≤ 1 := by
        rw [abs_le] at hXabs
        linarith only [hXabs.2]
      have ha2 : a ^ 2 ≤ 1 := by linarith only [hsa, hsb, hd, hX2]
      have haabs : |a| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]
        exact ha2
      rw [abs_le] at haabs
      have ha_ge : -(1 : ℝ) ≤ a := by linarith only [haabs.1]
      have hY1 : ((a + 2) ^ 2 + b ^ 2 + d) ^ 2 ≤ 1 := by linarith only [hsZ, hB]
      have hYabs : |(a + 2) ^ 2 + b ^ 2 + d| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]
        exact hY1
      have hY2 : (a + 2) ^ 2 + b ^ 2 + d ≤ 1 := by
        rw [abs_le] at hYabs
        linarith only [hYabs.2]
      have hYX : (a + 2) ^ 2 = a ^ 2 + (4 * a + 4) := by ring
      have hle : a ^ 2 + b ^ 2 + d ≤ -(4 * a + 3) := by linarith only [hY2, hYX]
      have hquad : a ^ 2 + 4 * a + 3 ≤ 0 := by linarith only [hsa, hsb, hd, hle]
      have ha_le : a ≤ -1 := by
        by_contra h
        push Not at h
        nlinarith only [hquad, h, sq_nonneg (a + 1)]
      have ha : a = -1 := le_antisymm ha_le ha_ge
      have hXval : a ^ 2 + b ^ 2 + d = 1 := by nlinarith only [hsa, hsb, hd, ha, hX2]
      have hb : b = 0 := by nlinarith only [hsb, hd, ha, hXval]
      have hd0 : d = 0 := by nlinarith only [hsb, hd, ha, hXval, hb]
      rw [hXval] at hA
      have hc : c = 0 := by nlinarith only [hsc, hA]
      have hp' : (a, b, c, d) = ((-1 : ℝ), 0, 0, 0) := by simp [ha, hb, hc, hd0]
      rw [hp']
      simp
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      refine ⟨?_, ?_⟩ <;> norm_num [starSphere]
