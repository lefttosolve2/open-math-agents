import OMAStatements.S_mo_152588

open OMA.S_mo_152588

theorem OMA.solution : type_of% @OMA.S_mo_152588.main := by
  have hc4 : X0_11.c₄ = 496 := by
    norm_num [X0_11, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  have hD : X0_11.Δ = -161051 := by
    norm_num [X0_11, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hj : X0_11.c₄ ^ 3 / X0_11.Δ = -122023936 / 161051 := by
    rw [hc4, hD]
    norm_num
  refine ⟨hc4, hD, hj, ?_⟩
  rw [hj]
  rintro ⟨n, hn⟩
  have hq : (-122023936 : ℚ) = 161051 * (n : ℚ) := by linarith
  have hz : (-122023936 : ℤ) = 161051 * n := by exact_mod_cast hq
  omega
