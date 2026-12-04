import OMAStatements.S_mo_481875
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.P_mo_481875

theorem solution :
    2 ^ 6 * (Real.sqrt ((5 + Real.sqrt 29) / 2) ^ (12 : ℤ) +
      Real.sqrt ((5 + Real.sqrt 29) / 2) ^ (-12 : ℤ)) ^ 2 = (396 : ℝ) ^ 4 := by
  set s : ℝ := Real.sqrt 29
  have hs2 : s ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  set α : ℝ := (5 + s) / 2
  set β : ℝ := (s - 5) / 2
  have hα_pos : 0 < α := by
    dsimp only [α, s]; positivity
  have hαβ : α * β = 1 := by
    dsimp only [α, β]
    calc (5 + s) / 2 * ((s - 5) / 2) = (s ^ 2 - 25) / 4 := by ring
      _ = (29 - 25) / 4 := by rw [hs2]
      _ = 1 := by norm_num
  have hα_inv : α⁻¹ = β := inv_eq_of_mul_eq_one_right hαβ
  set g : ℝ := Real.sqrt α
  have hg2 : g ^ 2 = α := Real.sq_sqrt (le_of_lt hα_pos)
  have hg12 : g ^ (12 : ℤ) = α ^ 6 := by
    rw [zpow_ofNat]
    calc g ^ 12 = (g ^ 2) ^ 6 := by ring
      _ = α ^ 6 := by rw [hg2]
  have hgm12 : g ^ (-12 : ℤ) = β ^ 6 := by
    rw [zpow_neg, zpow_ofNat]
    calc (g ^ 12)⁻¹ = ((g ^ 2) ^ 6)⁻¹ := by congr 1; ring
      _ = (α ^ 6)⁻¹ := by rw [hg2]
      _ = (α⁻¹) ^ 6 := (inv_pow α 6).symm
      _ = β ^ 6 := by rw [hα_inv]
  change 2 ^ 6 * (g ^ (12 : ℤ) + g ^ (-12 : ℤ)) ^ 2 = (396 : ℝ) ^ 4
  rw [hg12, hgm12]
  have hsum : α ^ 6 + β ^ 6 = 19602 := by
    have h1 : α + β = s := by dsimp only [α, β]; ring
    have h3 : α ^ 3 + β ^ 3 = 26 * s := by
      calc α ^ 3 + β ^ 3 = (α + β) ^ 3 - 3 * (α * β) * (α + β) := by ring
        _ = s ^ 3 - 3 * 1 * s := by rw [h1, hαβ]
        _ = (s ^ 2 - 3) * s := by ring
        _ = (29 - 3) * s := by rw [hs2]
        _ = 26 * s := by ring
    calc α ^ 6 + β ^ 6 = (α ^ 3 + β ^ 3) ^ 2 - 2 * (α * β) ^ 3 := by ring
      _ = (26 * s) ^ 2 - 2 * 1 ^ 3 := by rw [h3, hαβ]
      _ = 676 * s ^ 2 - 2 := by ring
      _ = 676 * 29 - 2 := by rw [hs2]
      _ = 19602 := by norm_num
  rw [hsum]
  norm_num

end OMA.P_mo_481875

theorem OMA.solution : type_of% @OMA.S_mo_481875.main :=
  OMA.P_mo_481875.solution
