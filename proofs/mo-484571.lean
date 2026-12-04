import OMAStatements.S_mo_484571
import Mathlib

namespace OMA.P_mo_484571

open OMA.S_mo_484571

theorem solution : type_of% @OMA.S_mo_484571.main := by
  refine ⟨by decide, ?_⟩
  intro p hp hp3
  have hp_odd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with rfl | hodd
    · omega
    · exact hodd
  have hp_mod3 : p % 3 ≠ 0 := by
    intro h0
    have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h | h <;> omega
  -- 70^2 = 4 * 25 * 49 with pairwise coprime factors!
  have hdvd4 : 4 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hterm : ∀ n : ℕ, ((n : ZMod 4) ^ (2 * p)) = (n : ZMod 4) ^ 2 := by
      intro n
      have hsq : ∀ x : ZMod 4, x ^ 2 = 0 ∨ x ^ 2 = 1 := by decide
      rw [pow_mul]
      rcases hsq (n : ZMod 4) with h0 | h1
      · rw [h0, zero_pow hp.ne_zero]
      · rw [h1, one_pow]
    simp_rw [hterm]
    decide
  have hdvd25 : 25 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    let r : ℕ := p % 10
    have hr_cases : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 := by omega
    have hterm : ∀ n : ℕ, ((n : ZMod 25) ^ (2 * p)) =
        if 5 ∣ n then 0 else (n : ZMod 25) ^ (2 * r) := by
      intro n
      split_ifs with h5
      · obtain ⟨k, rfl⟩ := h5
        rw [Nat.cast_mul, mul_pow]
        have h5pow : ((5 : ℕ) : ZMod 25) ^ (2 * p) = 0 := by
          have : 2 * p = 2 + (2 * p - 2) := by omega
          rw [this, pow_add]
          have h25 : ((5 : ℕ) : ZMod 25) ^ 2 = 0 := by decide
          rw [h25, zero_mul]
        rw [h5pow, zero_mul]
      · have hcop : Nat.Coprime n 25 := by
          have hcop5 : Nat.Coprime n 5 :=
            (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5 |>.symm
          exact hcop5.pow_right 2
        have htot : (n : ZMod 25) ^ 20 = 1 := by
          have h1 := ZMod.pow_totient (ZMod.unitOfCoprime n hcop)
          have hphi : Nat.totient 25 = 20 := by decide
          rw [hphi] at h1
          have := congrArg Units.val h1
          simpa using this
        have hp_eq : 2 * p = 20 * (p / 10) + 2 * r := by dsimp only [r]; omega
        rw [hp_eq, pow_add, pow_mul, htot, one_pow, one_mul]
    simp_rw [hterm]
    rcases hr_cases with h | h | h | h | h <;> rw [h] <;> decide
  have hdvd49 : 49 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    let r : ℕ := p % 21
    have hr_lt : r < 21 := Nat.mod_lt p (by decide)
    have hr_mod3 : r % 3 ≠ 0 := by dsimp only [r]; omega
    have hterm : ∀ n : ℕ, ((n : ZMod 49) ^ (2 * p)) =
        if 7 ∣ n then 0 else (n : ZMod 49) ^ (2 * r) := by
      intro n
      split_ifs with h7
      · obtain ⟨k, rfl⟩ := h7
        rw [Nat.cast_mul, mul_pow]
        have h7pow : ((7 : ℕ) : ZMod 49) ^ (2 * p) = 0 := by
          have : 2 * p = 2 + (2 * p - 2) := by omega
          rw [this, pow_add]
          have h49 : ((7 : ℕ) : ZMod 49) ^ 2 = 0 := by decide
          rw [h49, zero_mul]
        rw [h7pow, zero_mul]
      · have hcop : Nat.Coprime n 49 := by
          have hcop7 : Nat.Coprime n 7 :=
            (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h7 |>.symm
          exact hcop7.pow_right 2
        have htot : (n : ZMod 49) ^ 42 = 1 := by
          have h1 := ZMod.pow_totient (ZMod.unitOfCoprime n hcop)
          have hphi : Nat.totient 49 = 42 := by decide
          rw [hphi] at h1
          have := congrArg Units.val h1
          simpa using this
        have hp_eq : 2 * p = 42 * (p / 21) + 2 * r := by dsimp only [r]; omega
        rw [hp_eq, pow_add, pow_mul, htot, one_pow, one_mul]
    simp_rw [hterm]
    have hcheck : ∀ r : Fin 21, r.val % 3 ≠ 0 →
        (∑ n ∈ Finset.Icc (1 : ℕ) 24, if 7 ∣ n then (0 : ZMod 49) else (n : ZMod 49) ^ (2 * r.val)) = 0 := by
      decide
    exact hcheck ⟨r, hr_lt⟩ hr_mod3
  have hdvd100 : 100 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) :=
    (show Nat.Coprime 4 25 by decide).mul_dvd_of_dvd_of_dvd hdvd4 hdvd25
  have hdvd4900 : 4900 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) :=
    (show Nat.Coprime 100 49 by decide).mul_dvd_of_dvd_of_dvd hdvd100 hdvd49
  exact hdvd4900

end OMA.P_mo_484571

theorem OMA.solution : type_of% @OMA.S_mo_484571.main :=
  OMA.P_mo_484571.solution
