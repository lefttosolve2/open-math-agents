import OMAStatements.S_mo_152588

open OMA.S_mo_152588

theorem OMA.solution : type_of% @OMA.S_mo_152588.main := by
  have hc : X0_11.c₄ = 496 := by decide +kernel
  have hd : X0_11.Δ = -161051 := by decide +kernel
  have hj : X0_11.c₄ ^ 3 / X0_11.Δ = -122023936 / 161051 := by
    rw [hc, hd]
    decide +kernel
  refine ⟨hc, hd, hj, ?_⟩
  rintro ⟨n, hn⟩
  rw [hj] at hn
  have hden := congrArg Rat.den hn
  rw [Rat.den_intCast] at hden
  exact (by decide +kernel : (-122023936 / 161051 : ℚ).den ≠ 1) hden
