import OMAStatements.S_mse_2372458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2372458.main := by
  intro N
  obtain ⟨p, hp, hN, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := 10) N (by norm_num)
  unfold Nat.ModEq at hmod
  exact ⟨p, hN, hp, Or.inl (by omega)⟩
