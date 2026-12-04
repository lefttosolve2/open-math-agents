import OMAReductions.R_Erdos579_erdos_579_R2

/-! Pass from inverse-integer edge and independence bounds to real densities.
Credit: @ordinarybob. -/

open Filter SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos579_erdos_579_R2.H1 := by
  intro integer δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hmpos : 0 < (m : ℝ) := lt_trans (one_div_pos.mpr hδ) hm
  have hscale : 1 ≤ (m : ℝ) * δ := ((div_lt_iff₀ hδ).mp hm).le
  obtain ⟨k, hk, eventual⟩ := integer m (by exact_mod_cast hmpos)
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), one_div_pos.mpr hkpos, eventual.mono ?_⟩
  intro n atN G free dense
  have realEdges : (n : ℝ)^2 ≤ (m : ℝ) * G.edgeFinset.card := calc
    (n : ℝ)^2 = 1 * (n : ℝ)^2 := by ring
    _ ≤ ((m : ℝ) * δ) * (n : ℝ)^2 :=
      mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
    _ = (m : ℝ) * (δ * (n : ℝ)^2) := by ring
    _ ≤ (m : ℝ) * G.edgeFinset.card := mul_le_mul_of_nonneg_left dense hmpos.le
  have natEdges : n^2 ≤ m * G.edgeFinset.card := by exact_mod_cast realEdges
  have realInd : (n : ℝ) ≤ (k : ℝ) * G.indepNum := by exact_mod_cast atN G free natEdges
  rw [one_div, ← div_eq_inv_mul]
  exact (div_le_iff₀ hkpos).mpr (by simpa [mul_comm] using realInd)
