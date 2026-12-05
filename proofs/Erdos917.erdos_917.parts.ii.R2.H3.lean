import OMAReductions.R_Erdos917_erdos_917_parts_ii_R2

open Filter Asymptotics

open scoped Topology

theorem OMA.solution : OMA.R_Erdos917_erdos_917_parts_ii_R2.H3 := by
  intro hu hl
  have hratio : Tendsto (fun n : ℕ => (Erdos917.f 6 n : ℝ) / ((n : ℝ) ^ 2 / 4)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let η : ℝ := δ / 8
    have hη : 0 < η := by dsimp [η]; positivity
    filter_upwards [hu η hη, hl η hη, eventually_ge_atTop 1]
    with n huη hlη hnn
    set r : ℝ := (Erdos917.f 6 n : ℝ) / ((n : ℝ) ^ 2 / 4)
    have hpos : 0 < (n : ℝ) ^ 2 / 4 := by
      have hn0 : 0 < (n : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) hnn)
      positivity
    have huη' : r ≤ 1 + 4 * η := by
      dsimp [r]
      rw [div_le_iff₀ hpos]
      have heq : ((1 / 4 : ℝ) + η) * (n : ℝ) ^ 2 = (1 + 4 * η) * ((n : ℝ) ^ 2 / 4) := by ring
      rw [← heq]
      exact huη
    have hlη' : 1 - 4 * η ≤ r := by
      dsimp [r]
      rw [le_div_iff₀ hpos]
      have heq : (1 - 4 * η) * ((n : ℝ) ^ 2 / 4) = ((1 / 4 : ℝ) - η) * (n : ℝ) ^ 2 := by ring
      rw [heq]
      exact hlη
    have hlo : -δ < r - 1 := by
      have : 1 - 4 * η ≤ r := hlη'
      dsimp [η] at this
      linarith
    have hhi : r - 1 < δ := by
      have : r ≤ 1 + 4 * η := huη'
      dsimp [η] at this
      linarith
    have habs : |r - 1| < δ := abs_lt.mpr ⟨hlo, hhi⟩
    simpa [r, dist_eq_norm] using habs
  exact isEquivalent_of_tendsto_one hratio
