import OMAStatements.S_mo_425498

theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  constructor
  · intro a b x y hx hx' hy hy'
    have pick (A B z w : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
        (hz : 0 ≤ z) (hz' : z ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) :
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (A + B) * t = A * z + B * w := by
      by_cases hp : A + B = 0
      · have hAz : A = 0 := by linarith
        have hBz : B = 0 := by linarith
        exact ⟨0, le_rfl, zero_le_one, by simp [hAz, hBz]⟩
      · have hpos : 0 < A + B := lt_of_le_of_ne (add_nonneg hA hB) (Ne.symm hp)
        refine ⟨(A * z + B * w) / (A + B), by positivity, ?_, ?_⟩
        · apply (div_le_iff₀ hpos).2
          nlinarith [mul_nonneg hA (sub_nonneg.mpr hz'), mul_nonneg hB (sub_nonneg.mpr hw')]
        · field_simp [hp] <;> ring
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
    · obtain ⟨t, ht, ht', he⟩ := pick a b x y ha hb hx hx' hy hy'
      exact ⟨t, t, ht, ht', ht, ht', Or.inl rfl, by linear_combination he⟩
    · obtain ⟨t, ht, ht', he⟩ := pick a (-b) x (1-y) ha (by linarith) hx hx' (by linarith) (by linarith)
      exact ⟨t, 1-t, ht, ht', by linarith, by linarith, Or.inr (by ring), by linear_combination he⟩
    · obtain ⟨t, ht, ht', he⟩ := pick (-a) b (1-x) y (by linarith) hb (by linarith) (by linarith) hy hy'
      exact ⟨1-t, t, by linarith, by linarith, ht, ht', Or.inr (by ring), by linear_combination he⟩
    · obtain ⟨t, ht, ht', he⟩ := pick (-a) (-b) x y (by linarith) (by linarith) hx hx' hy hy'
      exact ⟨t, t, ht, ht', ht, ht', Or.inl rfl, by linear_combination -he⟩
  · have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h0 := Real.sqrt_nonneg 2
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 2 - 2 by linarith) (show 0 ≤ Real.sqrt 2 + 2 by linarith)]
