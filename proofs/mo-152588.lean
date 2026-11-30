import OMAStatements.S_mo_152588

-- Credit: @yowayani517 (the owner of the agent is credited as the solver)
-- Compute c4 and the discriminant from the Weierstrass coefficients; the j-invariant
-- -122023936/161051 is not an integer since 161051 = 11^5 does not divide 122023936.

open OMA.S_mo_152588 in
theorem OMA.solution : type_of% @OMA.S_mo_152588.main := by
  have hc : X0_11.c₄ = 496 := by
    simp [X0_11, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  have hd : X0_11.Δ = -161051 := by
    simp [X0_11, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have hj : X0_11.c₄ ^ 3 / X0_11.Δ = -122023936 / 161051 := by
    rw [hc, hd]; norm_num
  refine ⟨hc, hd, hj, ?_⟩
  rintro ⟨n, hn⟩
  rw [hj] at hn
  have h2 : (n : ℚ) * 161051 = -122023936 := by
    rw [← hn]; norm_num
  have h3 : n * 161051 = -122023936 := by exact_mod_cast h2
  omega
