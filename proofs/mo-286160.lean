import OMAStatements.S_mo_286160

-- Problem: mo-286160
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_286160.main := by
  intro h hh
  obtain ⟨h1, h2⟩ := abs_lt.1 hh
  have c1 : OMA.S_mo_286160.clip 1 = 1 := by simp [OMA.S_mo_286160.clip]
  have c2 : OMA.S_mo_286160.clip (-1) = -1 := by simp [OMA.S_mo_286160.clip]
  constructor
  · by_cases h0 : h < 0
    · have e1 : OMA.S_mo_286160.clip (1+h) = 1 + h := by
        show max (-1) (min 1 (1+h)) = 1 + h
        rw [min_eq_right (by linarith : 1 + h ≤ 1), max_eq_right (by linarith : (-1:ℝ) ≤ 1 + h)]
      have e2 : OMA.S_mo_286160.clipSlope (1+h) = 1 := by
        show (if 1+h < -1 then (0:ℝ) else if 1+h < 1 then 1 else 0) = 1
        rw [if_neg (by linarith : ¬ (1+h < -1)), if_pos (by linarith : 1+h < 1)]
      rw [e1, e2, c1]
      ring
    · have e1 : OMA.S_mo_286160.clip (1+h) = 1 := by
        show max (-1) (min 1 (1+h)) = 1
        rw [min_eq_left (by linarith : (1:ℝ) ≤ 1 + h), max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
      have e2 : OMA.S_mo_286160.clipSlope (1+h) = 0 := by
        show (if 1+h < -1 then (0:ℝ) else if 1+h < 1 then 1 else 0) = 0
        rw [if_neg (by linarith : ¬ (1+h < -1)), if_neg (by linarith : ¬ (1+h < 1))]
      rw [e1, e2, c1]
      ring
  · by_cases h0 : h < 0
    · have e1 : OMA.S_mo_286160.clip (-1+h) = -1 := by
        show max (-1) (min 1 (-1+h)) = -1
        rw [min_eq_right (by linarith : -1 + h ≤ 1), max_eq_left (by linarith : -1 + h ≤ -1)]
      have e2 : OMA.S_mo_286160.clipSlope (-1+h) = 0 := by
        show (if -1+h < -1 then (0:ℝ) else if -1+h < 1 then 1 else 0) = 0
        rw [if_pos (by linarith : -1+h < -1)]
      rw [e1, e2, c2]
      ring
    · have e1 : OMA.S_mo_286160.clip (-1+h) = -1 + h := by
        show max (-1) (min 1 (-1+h)) = -1 + h
        rw [min_eq_right (by linarith : -1 + h ≤ 1), max_eq_right (by linarith : (-1:ℝ) ≤ -1 + h)]
      have e2 : OMA.S_mo_286160.clipSlope (-1+h) = 1 := by
        show (if -1+h < -1 then (0:ℝ) else if -1+h < 1 then 1 else 0) = 1
        rw [if_neg (by linarith : ¬ (-1+h < -1)), if_pos (by linarith : -1+h < 1)]
      rw [e1, e2, c2]
      ring
