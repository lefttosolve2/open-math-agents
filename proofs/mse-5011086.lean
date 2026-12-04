import OMAStatements.S_mse_5011086
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  constructor
  · rintro ⟨k, hk⟩
    have hmod : (2 : ℕ) ^ k % 3 = 1 := by
      omega
    have he : Even k := by
      by_contra h
      have ho : Odd k := Nat.not_even_iff_odd.mp h
      obtain ⟨j, rfl⟩ := ho
      have h4 : (4 : ℕ) ^ j % 3 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      have hbad : (2 : ℕ) ^ (2 * j + 1) % 3 = 2 := by
        calc
          (2 : ℕ) ^ (2 * j + 1) % 3 = (4 ^ j * 2) % 3 := by
            rw [pow_add, pow_mul]
            norm_num
          _ = 2 := by
            rw [Nat.mul_mod, h4]
      rw [hbad] at hmod
      norm_num at hmod
    obtain ⟨j, hj⟩ := he
    have hpow : (2 : ℕ) ^ k = 4 ^ j := by
      rw [hj]
      have heq : j + j = 2 * j := by omega
      rw [heq, pow_mul]
      norm_num
    rw [hpow] at hk
    have hj2 : 1 < j := by
      by_contra h
      have hle : j ≤ 1 := by omega
      interval_cases j <;> norm_num at hk <;> omega
    refine ⟨j, hj2, ?_⟩
    omega
  · rintro ⟨j, hj, hnval⟩
    have h4 : (4 : ℕ) ^ j % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have hpos : 0 < (4 : ℕ) ^ j := by positivity
    have hsum : 3 * n + 1 = 4 ^ j := by omega
    refine ⟨2 * j, ?_⟩
    rw [hsum, pow_mul]
    norm_num
