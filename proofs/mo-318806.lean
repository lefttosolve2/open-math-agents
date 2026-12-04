import OMAStatements.S_mo_318806

namespace OMA.P_mo_318806

open OMA.S_mo_318806 Filter
open scoped Topology

theorem solution : type_of% @OMA.S_mo_318806.main := by
  let P : ℝ → ℝ → Bool → Bool → ℝ := fun s t i j =>
    if s < 1 ∧ 1 ≤ t then (1 / 2 : ℝ) else if i = j then 1 else 0
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t _ i j
    dsimp only [P]
    split_ifs <;> norm_num
  · intro s t _ i
    dsimp only [P]
    cases i <;> simp
  · intro t i j
    dsimp only [P]
    have hnot : ¬ (t < 1 ∧ 1 ≤ t) := fun h => not_lt_of_ge h.2 h.1
    rw [if_neg hnot]
  · intro s u t hsu hut i j
    dsimp only [P]
    by_cases hst : s < 1 ∧ 1 ≤ t
    · rw [if_pos hst]
      by_cases hu : u < 1
      · have hsu_f : ¬ (s < 1 ∧ 1 ≤ u) := fun h => not_lt_of_ge h.2 hu
        have hut_t : u < 1 ∧ 1 ≤ t := ⟨hu, hst.2⟩
        simp only [if_neg hsu_f, if_pos hut_t]
        cases i <;> simp
      · push Not at hu
        have hsu_t : s < 1 ∧ 1 ≤ u := ⟨hst.1, hu⟩
        have hut_f : ¬ (u < 1 ∧ 1 ≤ t) := fun h => not_lt_of_ge hu h.1
        simp only [if_pos hsu_t, if_neg hut_f]
        cases j <;> simp
    · rw [if_neg hst]
      have hsu_f : ¬ (s < 1 ∧ 1 ≤ u) := fun h => hst ⟨h.1, h.2.trans hut⟩
      have hut_f : ¬ (u < 1 ∧ 1 ≤ t) := fun h => hst ⟨lt_of_le_of_lt hsu h.1, h.2⟩
      simp only [if_neg hsu_f, if_neg hut_f]
      cases i <;> cases j <;> simp
  · intro hcont
    have hval1 : P 0 1 false true = (1 / 2 : ℝ) := by
      dsimp only [P]
      rw [if_pos ⟨zero_lt_one, le_rfl⟩]
    have hball : Metric.ball (1 / 2 : ℝ) (1 / 4) ∈ 𝓝 (P 0 1 false true) := by
      rw [hval1]
      exact Metric.ball_mem_nhds _ (by norm_num)
    have hpre : (fun t => P 0 t false true) ⁻¹' Metric.ball (1 / 2 : ℝ) (1 / 4) ∈ 𝓝 (1 : ℝ) :=
      hcont hball
    rw [Metric.mem_nhds_iff] at hpre
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hpre
    let t : ℝ := 1 - min (δ / 2) (1 / 2)
    have ht_ball : t ∈ Metric.ball (1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp only [t]
      have hmin_pos : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
      have hmin_le : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
      rw [show 1 - min (δ / 2) (1 / 2) - 1 = -min (δ / 2) (1 / 2) by ring, abs_neg,
        abs_of_pos hmin_pos]
      linarith
    have ht_lt : t < 1 := by
      dsimp only [t]
      have hmin_pos : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
      linarith
    have hPt : P 0 t false true = 0 := by
      dsimp only [P]
      rw [if_neg (fun h => not_lt_of_ge h.2 ht_lt)]
      simp
    have hmem := hδ_sub ht_ball
    rw [Set.mem_preimage, hPt, Metric.mem_ball, Real.dist_eq] at hmem
    norm_num at hmem

end OMA.P_mo_318806

theorem OMA.solution : type_of% @OMA.S_mo_318806.main :=
  OMA.P_mo_318806.solution
