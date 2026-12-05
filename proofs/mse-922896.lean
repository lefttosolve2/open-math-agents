import OMAStatements.S_mse_922896
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_922896.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd : 19 ∣ 10 * 8 ^ m + 9 * 27 ^ m := by
    have h : 27 ^ m ≡ 8 ^ m [MOD 19] := Nat.ModEq.pow m (by decide)
    have h2 : 10 * 8 ^ m + 9 * 27 ^ m ≡ 10 * 8 ^ m + 9 * 8 ^ m [MOD 19] :=
      Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ h)
    apply (Nat.modEq_zero_iff_dvd).mp
    refine h2.trans ?_
    rw [show 10 * 8 ^ m + 9 * 8 ^ m = 19 * 8 ^ m by ring]
    exact (Nat.modEq_zero_iff_dvd).mpr (dvd_mul_right 19 _)
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, ?_⟩
  have hc' : (10 : ℚ) * 8 ^ m + 9 * 27 ^ m = 19 * c := by exact_mod_cast hc
  have hq : (3 : ℚ) ^ (3 * (m + 1) - 1) = 9 * 27 ^ m := by
    rw [show 3 * (m + 1) - 1 = 2 + 3 * m by omega, pow_add, pow_mul]
    norm_num
  rw [hq, pow_succ]
  linear_combination hc'
