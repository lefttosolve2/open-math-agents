import OMAStatements.S_mo_243480

theorem OMA.solution : type_of% @OMA.S_mo_243480.main := by
  intro η hη x e h0 he rec
  have hb : ∀ n, |x n| ≤ (1+η)^n-1 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [rec n]
      calc
        |(1+η)*x n+η*e n| ≤ |(1+η)*x n| + |η*e n| := abs_add_le _ _
        _ = (1+η)*|x n| + η*|e n| := by rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1+η), abs_of_pos hη]
        _ ≤ (1+η)*((1+η)^n-1)+η := by
          exact add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) (by nlinarith [he n])
        _ = (1+η)^(n+1)-1 := by rw [pow_succ]; ring
  exact ⟨hb, by intro n hn; linarith [hb n]⟩