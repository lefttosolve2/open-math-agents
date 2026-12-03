import OMAStatements.S_mo_286515

open OMA.S_mo_286515 in
theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  have hF : ContinuousOn (F k) (Set.Icc 1 2) := by unfold F; fun_prop
  have hG : ContinuousOn (G k) (Set.Icc 1 2) := by unfold G; fun_prop
  have F1 : F k 1 = -1 := by unfold F; norm_num
  have F2 : F k 2 = 1 := by unfold F; rw [pow_succ 2 (k + 2)]; ring
  have G1 : G k 1 = -1 := by unfold G; norm_num
  have G2 : 0 < G k 2 := by
    unfold G
    have e1 : (2:ℝ) ^ (k + 4) = 2 ^ (k + 2) * 4 := by rw [show k + 4 = (k + 2) + 2 by ring, pow_add]; norm_num
    have e2 : (2:ℝ) ^ (k + 3) = 2 ^ (k + 2) * 2 := by rw [show k + 3 = (k + 2) + 1 by ring, pow_succ]
    have : (4 : ℝ) ≤ 2 ^ (k + 2) := by
      calc (4:ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [e1, e2]; nlinarith
  constructor
  · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) hF
      (show (0:ℝ) ∈ Set.Icc (F k 1) (F k 2) by rw [F1, F2]; norm_num)
    refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, hx0⟩
    · rintro rfl; rw [F1] at hx0; norm_num at hx0
    · rintro rfl; rw [F2] at hx0; norm_num at hx0
  · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) hG
      (show (0:ℝ) ∈ Set.Icc (G k 1) (G k 2) by rw [G1]; exact ⟨by norm_num, G2.le⟩)
    refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, hx0⟩
    · rintro rfl; rw [G1] at hx0; norm_num at hx0
    · rintro rfl; linarith
