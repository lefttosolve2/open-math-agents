import OMAStatements.S_mo_487403
open OMA.S_mo_487403
namespace OMAAux_S_mo_487403

theorem main_aux :
    15 * Real.arctan 1 ^ 2 - 10 * Real.arctan 2 ^ 2 - 2 * Real.arctan 3 ^ 2 +
      3 * Real.arctan 7 ^ 2 = 0  := by
  set t := Real.arctan (1 / 2) with ht
  set u := Real.arctan (1 / 3) with hu
  have a1 : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
  have tu : t + u = Real.pi / 4 := by
    rw [ht, hu, Real.arctan_add (by norm_num), ← a1]
    norm_num
  have a2 : Real.arctan 2 = Real.pi / 2 - t := by
    have h := Real.arctan_inv_of_pos (x := 1 / 2) (by norm_num)
    rw [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at h
    exact h
  have a3 : Real.arctan 3 = Real.pi / 4 + t := by
    rw [ht, ← a1, Real.arctan_add (by norm_num)]
    norm_num
  have uu : u + u = Real.arctan (3 / 4) := by
    rw [hu, Real.arctan_add (by norm_num)]
    norm_num
  have a7 : Real.arctan 7 = Real.pi / 4 + (u + u) := by
    rw [uu, ← a1, Real.arctan_add (by norm_num)]
    norm_num
  have eu : u = Real.pi / 4 - t := by linarith
  rw [a1, a2, a3, a7, eu]
  ring
end OMAAux_S_mo_487403

theorem OMA.solution : type_of% @OMA.S_mo_487403.main := by exact @OMAAux_S_mo_487403.main_aux
