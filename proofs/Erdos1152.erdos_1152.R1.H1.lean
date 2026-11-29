import OMAReductions.R_Erdos1152_erdos_1152_R1

-- Credit: @Oceanswave
/-! Floor degree-sequence squeeze and global-continuity bridge (`Erdos1152.erdos_1152.R1.H1`). -/

open Filter MeasureTheory
open scoped Topology Polynomial Classical

theorem OMA.solution : OMA.R_Erdos1152_erdos_1152_R1.H1 := by
  intro h2 nodes hcard hmem ε hε_pos hε_zero
  let d : ℕ → ℕ := fun n => ⌊(1 + ε n) * (n : ℝ)⌋₊
  have h1_add : Tendsto (fun n : ℕ => 1 + ε n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hε_zero
  have hinv_zero : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => 1 + ε n - (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using h1_add.sub hinv_zero
  have hd : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo h1_add ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hlt : (1 + ε n) * (n : ℝ) < (d n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hsub : (1 + ε n) * (n : ℝ) - 1 ≤ (d n : ℝ) := by linarith
      calc 1 + ε n - (1 : ℝ) / (n : ℝ)
          = ((1 + ε n) * (n : ℝ) - 1) / (n : ℝ) := by field_simp
        _ ≤ (d n : ℝ) / (n : ℝ) := by gcongr
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hnn : 0 ≤ (1 + ε n) * (n : ℝ) := by
        have := hε_pos n
        positivity
      have hle : (d n : ℝ) ≤ (1 + ε n) * (n : ℝ) := Nat.floor_le hnn
      calc (d n : ℝ) / (n : ℝ)
          ≤ ((1 + ε n) * (n : ℝ)) / (n : ℝ) := by gcongr
        _ = 1 + ε n := by field_simp
  obtain ⟨f, hf_cont, hdiv⟩ := h2 nodes hcard hmem d hd
  refine ⟨f, hf_cont.continuousOn, ?_⟩
  intro p hdeg hinterp
  refine hdiv p (fun n hn => ?_) hinterp
  exact Nat.le_floor (hdeg n hn).le
