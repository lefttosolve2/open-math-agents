import OMAStatements.S_arxiv_1803_07468

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_07468.main := by
  refine ⟨?_, ?_⟩
  · rintro D N K L S hD hDN ⟨hL, hS, hK, h1, h2⟩
    have hL2 : L ^ 2 = 1 := by rcases hL with rfl | rfl <;> norm_num
    have e1 : S ^ 2 * (N - D) = D * (N - 1) := by
      apply mul_left_cancel₀ hK
      subst h2
      linear_combination -(S ^ 2 + (S + L) * (S * (K - 1) + L) - 1) * h1
        - S * (S * (K - 1) + L) * hL2
    refine ⟨e1, ?_, ?_⟩
    · by_contra hlt
      have hS1 : S = 1 := by omega
      subst hS1
      have : N * (D - 1) = 0 := by linear_combination -e1
      rcases mul_eq_zero.mp this with h | h <;> omega
    · subst h2
      linear_combination (S + L) * h1
  · rintro D N K L S hD hDN hL hS0 e1 e2
    have hL2 : L ^ 2 = 1 := by rcases hL with rfl | rfl <;> norm_num
    have hS : 2 ≤ S := by
      by_contra hlt
      have : S = 0 ∨ S = 1 := by omega
      rcases this with rfl | rfl
      · have : D * (N - 1) = 0 := by linear_combination -e1
        rcases mul_eq_zero.mp this with h | h <;> omega
      · have : N * (D - 1) = 0 := by linear_combination -e1
        rcases mul_eq_zero.mp this with h | h <;> omega
    have ha : S + L ≠ 0 := by rcases hL with rfl | rfl <;> omega
    have hD0 : D ≠ 0 := by omega
    have hS0' : S ≠ 0 := by omega
    have k1 : K * D = S * (S * (K - 1) + L) := by
      have : D * (S + L) * (K * (S ^ 2 - D)) = D * (S + L) * (S * (S - L)) := by
        linear_combination (S ^ 2 - D) * e2 + S * e1 + D * S * hL2
      have := mul_left_cancel₀ (mul_ne_zero hD0 ha) this
      linear_combination -this
    refine ⟨hL, by omega, ?_, k1, ?_⟩
    · rintro rfl
      have : S * (S - L) = 0 := by linear_combination k1
      rcases mul_eq_zero.mp this with h | h
      · omega
      · rcases hL with rfl | rfl <;> omega
    · apply mul_left_cancel₀ hS0'
      linear_combination -e2 + (S + L) * k1
