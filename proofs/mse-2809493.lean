import OMAStatements.S_mse_2809493
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2809493.main := by
  rintro ⟨q, hq⟩
  have hpos : (0 : ℝ) < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have hq0 : (0 : ℝ) < q := by
    rw [hq]
    exact hpos
  have hq0' : 0 < q := by exact_mod_cast hq0
  have key : (2 : ℝ) ^ (q : ℝ) = 3 := by
    rw [hq, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  have hnum : 0 < q.num := Rat.num_pos.mpr hq0'
  have hmul : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have h2 : (2 : ℝ) ^ (q.num : ℝ) = 3 ^ (q.den : ℝ) := by
    calc (2 : ℝ) ^ (q.num : ℝ) = ((2 : ℝ) ^ (q : ℝ)) ^ (q.den : ℝ) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hmul]
      _ = 3 ^ (q.den : ℝ) := by rw [key]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, q.num = a := ⟨q.num.toNat, (Int.toNat_of_nonneg hnum.le).symm⟩
  rw [ha] at h2
  have h3 : (2 : ℝ) ^ a = 3 ^ q.den := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast]
    exact_mod_cast h2
  have h4 : 2 ^ a = 3 ^ q.den := by exact_mod_cast h3
  have ha0 : a ≠ 0 := by omega
  have he : Even (2 ^ a) := Nat.even_pow.mpr ⟨even_two, ha0⟩
  rw [h4] at he
  have ho : Odd (3 ^ q.den) := Odd.pow ⟨1, rfl⟩
  exact (Nat.not_even_iff_odd.mpr ho) he
