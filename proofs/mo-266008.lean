import OMAStatements.S_mo_266008

open OMA.S_mo_266008


theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hS hY
  calc
    (∏ p ∈ S, (1 - f p / p)⁻¹) ≤ ∏ p ∈ S, (1 - f p)⁻¹ := by
      apply Finset.prod_le_prod
      · intro p hp
        have hfp0 : 0 ≤ f p := (hS p hp).2.1
        have hfp1 : f p < 1 := (hS p hp).2.2
        have hden : 0 < 1 - f p / p := by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1.two_le
          have hppos : (0 : ℝ) < p := by exact_mod_cast (hS p hp).1.pos
          have hdivle : f p / p ≤ f p := by
            rw [div_le_iff₀ hppos]
            nlinarith
          linarith
        exact inv_nonneg.mpr (le_of_lt hden)
      · intro p hp
        have hp' : Nat.Prime p := (hS p hp).1
        have hfp0 : 0 ≤ f p := (hS p hp).2.1
        have hfp1 : f p < 1 := (hS p hp).2.2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
        have hppos : (0 : ℝ) < p := by exact_mod_cast hp'.pos
        have hden1 : 0 < 1 - f p := by linarith
        have hdivle : f p / p ≤ f p := by
          rw [div_le_iff₀ hppos]
          nlinarith
        have hden2 : 0 < 1 - f p / p := by linarith
        have hle : 1 - f p ≤ 1 - f p / p := by linarith
        exact (inv_le_inv₀ hden2 hden1).mpr hle
    _ ≤ Y := hY
