import OMAStatements.S_mo_179738

-- Problem: mo-179738
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_179738.main := by
  have ev1 : ∀ a b c : ℝ, OMA.S_mo_179738.plateau a b c (3 / 10) = a := by
    intro a b c
    simp only [OMA.S_mo_179738.plateau]
    rw [if_neg (by norm_num), if_pos (by norm_num)]
  have ev2 : ∀ a b c : ℝ, OMA.S_mo_179738.plateau a b c (1 / 2) = b := by
    intro a b c
    simp only [OMA.S_mo_179738.plateau]
    rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
  have ev3 : ∀ a b c : ℝ, OMA.S_mo_179738.plateau a b c (7 / 10) = c := by
    intro a b c
    simp only [OMA.S_mo_179738.plateau]
    rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro a b c ⟨h0, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      simp only [OMA.S_mo_179738.plateau]
      split_ifs <;> linarith
    · simp only [OMA.S_mo_179738.plateau]
      rw [if_pos (by norm_num)]
    · simp only [OMA.S_mo_179738.plateau]
      rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
  · rintro a b c d e f ⟨h0, h1, h2, h3⟩ ⟨g0, g1, g2, g3⟩
    refine ⟨⟨by positivity, ?_, ?_, ?_⟩, ?_⟩
    · exact mul_le_mul h1 g1 g0 (by linarith)
    · exact mul_le_mul h2 g2 (by linarith) (by linarith)
    · exact mul_le_one₀ h3 (by linarith) g3
    · intro x
      simp only [OMA.S_mo_179738.plateau]
      split_ifs <;> ring
  · rintro a b c ⟨h0, h1, h2, h3⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    intro x
    simp only [OMA.S_mo_179738.plateau]
    split_ifs <;> first | ring1 | (exfalso; linarith)
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
    have k1 : OMA.S_mo_179738.plateau a b c (3 / 10) = OMA.S_mo_179738.plateau d e f (3 / 10) := congrFun h (3 / 10)
    have k2 : OMA.S_mo_179738.plateau a b c (1 / 2) = OMA.S_mo_179738.plateau d e f (1 / 2) := congrFun h (1 / 2)
    have k3 : OMA.S_mo_179738.plateau a b c (7 / 10) = OMA.S_mo_179738.plateau d e f (7 / 10) := congrFun h (7 / 10)
    rw [ev1, ev1] at k1
    rw [ev2, ev2] at k2
    rw [ev3, ev3] at k3
    subst k1 k2 k3
    rfl
