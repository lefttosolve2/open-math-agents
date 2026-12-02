import OMAStatements.S_mo_302691

theorem OMA.solution : type_of% @OMA.S_mo_302691.main := by
  intro G _ δ hpos hne
  obtain ⟨g₀, hg₀⟩ := hne
  have hl : (Real.log (δ g₀) : ℂ) ≠ 0 := by
    exact_mod_cast Real.log_ne_zero_of_pos_of_ne_one (hpos _) hg₀
  let c : ℂ := (Real.pi : ℂ) * Complex.I / (Real.log (δ g₀) : ℂ)
  let D : G →* ℂ :=
    { toFun := fun g => Complex.exp (c * (Real.log (δ g) : ℂ))
      map_one' := by simp
      map_mul' := by
        intro x y
        rw [map_mul, Real.log_mul (hpos x).ne' (hpos y).ne', Complex.ofReal_add,
          mul_add, Complex.exp_add] }
  refine ⟨D, g₀, ?_⟩
  change Complex.exp (c * (Real.log (δ g₀) : ℂ)) = -1
  rw [show c * (Real.log (δ g₀) : ℂ) = (Real.pi : ℂ) * Complex.I from div_mul_cancel₀ _ hl]
  exact Complex.exp_pi_mul_I
