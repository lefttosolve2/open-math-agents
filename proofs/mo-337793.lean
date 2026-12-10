import OMAStatements.S_mo_337793
import Mathlib

namespace OMA337793

open Real

theorem key (n : ℕ) : Real.cos (Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n)) =
    Real.cos (Real.pi / Real.sqrt 5 * (Real.goldenConj ^ 3) ^ n) := by
  obtain ⟨k, hk⟩ : 2 ∣ Nat.fib (3 * n) := by
    have := Nat.fib_dvd 3 (3 * n) (dvd_mul_right 3 n)
    rwa [show Nat.fib 3 = 2 by decide] at this
  have hb := Real.coe_fib_eq (3 * n)
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have hphi : Real.goldenRatio ^ (3 * n) = Real.sqrt 5 * (2 * k) + Real.goldenConj ^ (3 * n) := by
    rw [hk] at hb
    push_cast at hb
    field_simp at hb
    linarith
  rw [hphi, ← pow_mul]
  have : Real.pi / Real.sqrt 5 * (Real.sqrt 5 * (2 * k) + Real.goldenConj ^ (3 * n)) =
      Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n) + (k : ℕ) * (2 * Real.pi) := by
    field_simp
    ring
  rw [this, Real.cos_add_nat_mul_two_pi]

end OMA337793

theorem OMA.solution : type_of% @OMA.S_mo_337793.main := by
  have hfun : (fun n : ℕ => Real.cos (Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n))) =
      fun n : ℕ => Real.cos (Real.pi / Real.sqrt 5 * (Real.goldenConj ^ 3) ^ n) := by
    funext n; exact OMA337793.key n
  rw [hfun]
  have habs : |Real.goldenConj ^ 3| < 1 := by
    rw [abs_pow]
    have h1 : |Real.goldenConj| < 1 := by
      rw [abs_lt]; exact ⟨Real.neg_one_lt_goldenConj, by linarith [Real.goldenConj_neg]⟩
    calc |Real.goldenConj| ^ 3 ≤ |Real.goldenConj| ^ 1 :=
          pow_le_pow_of_le_one (abs_nonneg _) h1.le (by norm_num)
      _ < 1 := by simpa using h1
  have ht := tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have h2 := (ht.const_mul (Real.pi / Real.sqrt 5))
  rw [mul_zero] at h2
  have h3 := (Real.continuous_cos.tendsto 0).comp h2
  rw [Real.cos_zero] at h3
  exact h3
