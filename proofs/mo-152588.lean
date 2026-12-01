import OMAStatements.S_mo_152588

theorem OMA.solution : type_of% @OMA.S_mo_152588.main := by
  have hc4 : OMA.S_mo_152588.X0_11.c₄ = 496 := by
    norm_num [OMA.S_mo_152588.X0_11, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
  have hΔ : OMA.S_mo_152588.X0_11.Δ = -161051 := by
    norm_num [OMA.S_mo_152588.X0_11, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hj : OMA.S_mo_152588.X0_11.c₄ ^ 3 / OMA.S_mo_152588.X0_11.Δ =
      -122023936 / 161051 := by
    rw [hc4, hΔ]
    norm_num
  refine ⟨hc4, hΔ, hj, ?_⟩
  rintro ⟨n, hn⟩
  rw [hc4, hΔ] at hn
  have hq : ((-122023936 : ℤ) : ℚ) / (161051 : ℤ) = (n : ℚ) := by
    norm_num at hn ⊢
    exact hn
  have hdiv : (161051 : ℤ) ∣ (-122023936 : ℤ) := by
    rw [← Rat.den_div_intCast_eq_one_iff (-122023936) 161051 (by norm_num)]
    rw [hq]
    simp
  omega
