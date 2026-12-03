import OMAStatements.S_arxiv_2512_02641

open OMA.S_arxiv_2512_02641

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_02641.main := by
  intro s u v hs₀ hs₁ hu hv
  have hs : 0 < s := by linarith
  let D := s*u + (1-s)*v
  have hd : 0 < D := add_pos (mul_pos hs hu) (mul_pos (by linarith) hv)
  change IsLeast (possibleCoefficients s u v) (min (s/v) (s^2/D))
  have left : s/v ∈ possibleCoefficients s u v := by
    refine ⟨0, 1/v, le_rfl, by positivity, ?_, ?_⟩
    · field_simp <;> ring
    · simp [div_eq_mul_inv, le_of_lt (mul_pos hs (inv_pos.mpr hv))]
  have middle : s^2/D ∈ possibleCoefficients s u v := by
    refine ⟨s/D, (1-s)/D, by positivity, div_nonneg (by linarith) hd.le, ?_, ?_⟩
    · field_simp
      dsimp [D]
      ring
    · rw [show s * ((1-s)/D) + (2*s-1)*(s/D) = s*(s/D) by ring, max_self]
      ring
  refine ⟨by rcases le_total (s/v) (s^2/D) with h|h
             · simpa [min_eq_left h] using left
             · simpa [min_eq_right h] using middle, ?_⟩
  rintro a ⟨x,y,hx,hy,hxy,rfl⟩
  let a := max (s*x) (s*y+(2*s-1)*x)
  have A : s*x ≤ a := le_max_left _ _
  have B : s*y+(2*s-1)*x ≤ a := le_max_right _ _
  by_cases hc : 0 ≤ s*u - (2*s-1)*v
  · apply (min_le_right _ _).trans
    apply (div_le_iff₀ hd).mpr
    change s^2 ≤ a*D
    dsimp [D]
    linear_combination (norm := ring_nf <;> norm_num) s^2*hxy.symm +
      (s*u-(2*s-1)*v)*A + (s*v)*B
  · apply (min_le_left _ _).trans
    apply (div_le_iff₀ hv).mpr
    change s ≤ a*v
    nlinarith only [mul_nonneg (show 0 ≤ (2*s-1)*v-s*u by linarith) hx,
      mul_le_mul_of_nonneg_right B hv.le, congrArg (s * ·) hxy]
