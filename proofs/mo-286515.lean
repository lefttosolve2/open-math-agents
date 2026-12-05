import OMAStatements.S_mo_286515

namespace OMA.P_mo_286515
open OMA.S_mo_286515

theorem solution : ∀ k : ℕ,
    (∃ x : ℝ, 1 < x ∧ x < 2 ∧ F k x = 0) ∧
    (∃ x : ℝ, 1 < x ∧ x < 2 ∧ G k x = 0) := by
  intro k
  constructor
  · have hF1 : F k 1 < 0 := by dsimp only [F]; norm_num
    have hF2 : 0 < F k 2 := by
      dsimp only [F]
      have hpow : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by rw [pow_succ']
      linarith
    have hcont : ContinuousOn (F k) (Set.Icc (1 : ℝ) 2) := by
      have : Continuous (F k) := by unfold F; fun_prop
      exact this.continuousOn
    have h0 : (0 : ℝ) ∈ Set.Icc (F k 1) (F k 2) := ⟨le_of_lt hF1, le_of_lt hF2⟩
    obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont h0
    refine ⟨x, lt_of_le_of_ne hx.1 (fun h => by rw [← h] at hFx; linarith),
      lt_of_le_of_ne hx.2 (fun h => by rw [h] at hFx; linarith), hFx⟩
  · have hG1 : G k 1 < 0 := by dsimp only [G]; norm_num
    have hG2 : 0 < G k 2 := by
      dsimp only [G]
      have hpow : (2 : ℝ) ^ (k + 4) = 2 * (2 : ℝ) ^ (k + 3) := by rw [pow_succ']
      have hpos : (1 : ℝ) < (2 : ℝ) ^ (k + 2) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have hcont : ContinuousOn (G k) (Set.Icc (1 : ℝ) 2) := by
      have : Continuous (G k) := by unfold G; fun_prop
      exact this.continuousOn
    have h0 : (0 : ℝ) ∈ Set.Icc (G k 1) (G k 2) := ⟨le_of_lt hG1, le_of_lt hG2⟩
    obtain ⟨x, hx, hGx⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont h0
    refine ⟨x, lt_of_le_of_ne hx.1 (fun h => by rw [← h] at hGx; linarith),
      lt_of_le_of_ne hx.2 (fun h => by rw [h] at hGx; linarith), hGx⟩

end OMA.P_mo_286515

theorem OMA.solution : type_of% @OMA.S_mo_286515.main := OMA.P_mo_286515.solution
