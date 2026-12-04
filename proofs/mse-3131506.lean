import OMAStatements.S_mse_3131506

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mse_3131506.main := by
  constructor
  · intro n a b ha hb hab
    have ha2 : 2 ≤ a := ha.two_le
    have hb2 : 2 ≤ b := hb.two_le
    rcases le_total a b with hle | hle
    · refine ⟨b, hb, by omega, by omega, fun hnp => ?_⟩
      by_contra h
      have hbn : b = n := by omega
      exact hnp (hbn ▸ hb)
    · refine ⟨a, ha, by omega, by omega, fun hnp => ?_⟩
      by_contra h
      have han : a = n := by omega
      exact hnp (han ▸ ha)
  · intro n p q r hn hp1 hp2 hr1 hr2 hrp hgap
    have hqr : q ≤ r := by
      by_contra h
      push_neg at h
      exact hgap r (by omega) h hrp
    have hqn : q < (n + 2) ^ 2 := by omega
    have h1 : q * n ^ 2 < (n + 2) ^ 2 * n ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hqn (by positivity)
    have h2 : (n + 2) ^ 2 * n ^ 2 ≤ (n + 2) ^ 2 * p :=
      Nat.mul_le_mul_left _ hp1
    linarith
