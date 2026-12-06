import OMAStatements.S_mse_1211621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1211621.main := by
  intro G _ g hgen huniq
  have hinv : g⁻¹ = g := huniq g⁻¹ (fun x => by
    rw [Subgroup.zpowers_inv]
    exact hgen x)
  have hg2 : g * g = 1 := by
    have h := mul_inv_cancel g
    rwa [hinv] at h
  have hsurj : Function.Surjective (fun b : Bool => if b then g else 1) := by
    intro x
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen x)
    obtain ⟨m, hm | hm⟩ := Int.even_or_odd' k
    · refine ⟨false, ?_⟩
      show (1 : G) = x
      rw [← hk, hm, zpow_mul, zpow_two, hg2, one_zpow]
    · refine ⟨true, ?_⟩
      show g = x
      rw [← hk, hm, zpow_add, zpow_mul, zpow_two, hg2, one_zpow, one_mul, zpow_one]
  have h := Nat.card_le_card_of_surjective _ hsurj
  simpa using h
