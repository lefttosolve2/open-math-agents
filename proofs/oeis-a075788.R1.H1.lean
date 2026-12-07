import OMAReductions.R_oeis_a075788_R1
import Mathlib

-- Step oeis-a075788.R1.H1: hypothesis H1 of reduction oeis-a075788.R1
-- Credit: @YummyNovaSoup
-- H1 := ∀ x y : ℕ, x ^ 2 ≠ y ^ 3 + 6 ∧ x ^ 2 ≠ y ^ 3 + 62 ∧ x ^ 2 ≠ y ^ 3 + 66
--
-- Strategy. Reduce each equation modulo 8 to pin down y (y = 3 for +6 and +62 via x^2 + 2,
-- y = 7 for +66 via x^2 - 2). Factor y^3 + 8 resp. y^3 + 64. The quadratic cofactor is a
-- positive odd number; every odd prime divisor p of it satisfies p ∣ x^2 + 2 (resp. x^2 - 2),
-- so by the quadratic character of -2 (resp. 2) modulo 8, p is 1 or 3 (resp. 1 or 7) mod 8.
-- A product of such primes is then 1 or 3 (resp. 1 or 7) mod 8, contradicting the cofactor's
-- actual residue (7 for the first two, 5 for the last).

namespace H1Descent

-- Residue forcings, checked by exhaustive computation in ZMod 8.
theorem mod8_six_forces_three : ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 6 → b = 3 := by decide
theorem mod8_sixtwo_forces_three : ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 62 → b = 3 := by decide
theorem mod8_sixsix_forces_seven : ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 66 → b = 7 := by decide

-- A positive odd natural number all of whose prime factors are 1 or 3 mod 8 is 1 or 3 mod 8.
theorem prod_eight_one_three (m : ℕ) :
    0 < m → m % 2 = 1 → (∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1 ∨ p % 8 = 3) →
    m % 8 = 1 ∨ m % 8 = 3 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hodd h
    by_cases h1 : m = 1
    · subst h1; left; rfl
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h1
      have hpN : p.Prime := hp
      have hp8 : p % 8 = 1 ∨ p % 8 = 3 := h p hpN hpm
      have hp2 : p % 2 = 1 := by rcases hp8 with h' | h' <;> omega
      have hdecomp : p * (m / p) = m := Nat.mul_div_cancel' hpm
      have hq_lt : m / p < m := Nat.div_lt_self hm (by linarith [hpN.two_le])
      have hq_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) hpN.pos
      have hq_odd : (m / p) % 2 = 1 := by
        have key : m % 2 = (p * (m / p)) % 2 := congrArg (· % 2) hdecomp.symm
        rw [Nat.mul_mod, hp2] at key
        omega
      have hmp_dvd : m / p ∣ m := ⟨p, by rw [Nat.mul_comm]; exact hdecomp.symm⟩
      have hq8 : (m / p) % 8 = 1 ∨ (m / p) % 8 = 3 :=
        ih (m / p) hq_lt hq_pos hq_odd (fun q hq hqd => h q hq (Nat.dvd_trans hqd hmp_dvd))
      rw [hdecomp.symm, Nat.mul_mod]
      rcases hp8 with (hp1 | hp3)
      · rcases hq8 with (hq1 | hq3)
        · simp [hp1, hq1]
        · simp [hp1, hq3]
      · rcases hq8 with (hq1 | hq3)
        · simp [hp3, hq1]
        · simp [hp3, hq3]

-- A positive odd natural number all of whose prime factors are 1 or 7 mod 8 is 1 or 7 mod 8.
theorem prod_eight_one_seven (m : ℕ) :
    0 < m → m % 2 = 1 → (∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1 ∨ p % 8 = 7) →
    m % 8 = 1 ∨ m % 8 = 7 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hodd h
    by_cases h1 : m = 1
    · subst h1; left; rfl
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h1
      have hpN : p.Prime := hp
      have hp8 : p % 8 = 1 ∨ p % 8 = 7 := h p hpN hpm
      have hp2 : p % 2 = 1 := by rcases hp8 with h' | h' <;> omega
      have hdecomp : p * (m / p) = m := Nat.mul_div_cancel' hpm
      have hq_lt : m / p < m := Nat.div_lt_self hm (by linarith [hpN.two_le])
      have hq_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) hpN.pos
      have hq_odd : (m / p) % 2 = 1 := by
        have key : m % 2 = (p * (m / p)) % 2 := congrArg (· % 2) hdecomp.symm
        rw [Nat.mul_mod, hp2] at key
        omega
      have hmp_dvd : m / p ∣ m := ⟨p, by rw [Nat.mul_comm]; exact hdecomp.symm⟩
      have hq8 : (m / p) % 8 = 1 ∨ (m / p) % 8 = 7 :=
        ih (m / p) hq_lt hq_pos hq_odd (fun q hq hqd => h q hq (Nat.dvd_trans hqd hmp_dvd))
      rw [hdecomp.symm, Nat.mul_mod]
      rcases hp8 with (hp1 | hp7)
      · rcases hq8 with (hq1 | hq7)
        · simp [hp1, hq1]
        · simp [hp1, hq7]
      · rcases hq8 with (hq1 | hq7)
        · simp [hp7, hq1]
        · simp [hp7, hq7]
-- If an odd prime p divides x^2 + 2 then p is 1 or 3 mod 8 (quadratic character of -2).
theorem qr_neg_two (x p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ x ^ 2 + 2) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨(x : ZMod p), ?_⟩
    have hc : ((x ^ 2 + 2 : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact h
    push_cast at hc
    have h1 : (x : ZMod p) ^ 2 = -2 := by
      rw [← sub_eq_zero]
      have : (x : ZMod p) ^ 2 - -2 = (x : ZMod p) ^ 2 + 2 := by ring
      rw [this]; exact hc
    rw [← pow_two]; exact h1.symm
  rwa [ZMod.exists_sq_eq_neg_two_iff hp2] at hsq

-- If an odd prime p divides x^2 - 2 (with 2 ≤ x^2) then p is 1 or 7 mod 8 (quad. char. of 2).
theorem qr_two (x p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hx2 : 2 ≤ x ^ 2)
    (h : p ∣ x ^ 2 - 2) : p % 8 = 1 ∨ p % 8 = 7 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (2 : ZMod p) := by
    refine ⟨(x : ZMod p), ?_⟩
    have hc : ((x ^ 2 - 2 : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact h
    have hcast : ((x ^ 2 - 2 : ℕ) : ZMod p) = (x : ZMod p) ^ 2 - 2 := by
      rw [Nat.cast_sub hx2, Nat.cast_pow]
      rfl
    rw [hcast] at hc
    have h1 : (x : ZMod p) ^ 2 = 2 := eq_of_sub_eq_zero hc
    rw [← pow_two]; exact h1.symm
  rwa [ZMod.exists_sq_eq_two_iff hp2] at hsq

-- The equation x^2 = y^3 + 6 has no natural solutions.
theorem eq_no_six : ∀ x y : ℕ, x ^ 2 = y ^ 3 + 6 → False := by
  intro x y hxy
  have hZ : (x : ZMod 8) ^ 2 = (y : ZMod 8) ^ 3 + 6 := by
    have := congrArg (fun n : ℕ => (n : ZMod 8)) hxy
    push_cast at this
    exact this
  have hy3 : (y : ZMod 8) = 3 := mod8_six_forces_three (x : ZMod 8) (y : ZMod 8) hZ
  have hy8 : y % 8 = 3 := by
    have hv := congrArg ZMod.val hy3
    have e1 : (y : ZMod 8).val = y % 8 := ZMod.val_natCast 8 y
    have e2 : (3 : ZMod 8).val = 3 := ZMod.val_natCast_of_lt (by decide)
    rw [e1, e2] at hv
    exact hv
  set m := y ^ 2 + 4 - 2 * y with hm_def
  have hle : 2 * y ≤ y ^ 2 + 4 := by nlinarith
  have hm7 : m % 8 = 7 := by
    have hsum : m + 2 * y = y ^ 2 + 4 := by rw [hm_def]; exact Nat.sub_add_cancel hle
    have hy2 : y ^ 2 % 8 = 1 := by rw [pow_two, Nat.mul_mod, hy8]
    have h2y : (2 * y) % 8 = 6 := by rw [Nat.mul_mod, hy8]
    have hsum8 : (m + 2 * y) % 8 = 5 := by rw [hsum, Nat.add_mod, hy2]
    have h4 : (m % 8 + (2 * y) % 8) % 8 = 5 := by rw [← Nat.add_mod, hsum8]
    rw [h2y] at h4
    have hbound : m % 8 < 8 := Nat.mod_lt m (by decide)
    omega
  have hm2 : m % 2 = 1 := by omega
  have hmpos : 0 < m := by omega
  have hfac : x ^ 2 + 2 = (y + 2) * m := by
    have h1 : x ^ 2 + 2 = y ^ 3 + 8 := by rw [hxy]
    rw [h1, hm_def]
    have hkey : (y + 2) * (y ^ 2 + 4 - 2 * y) = y ^ 3 + 8 := by
      rw [Nat.mul_sub_left_distrib]
      have e1 : (y + 2) * (y ^ 2 + 4) = y ^ 3 + 2 * y ^ 2 + 4 * y + 8 := by ring
      have e2 : (y + 2) * (2 * y) = 2 * y ^ 2 + 4 * y := by ring
      rw [e1, e2]
      have e3 : y ^ 3 + 2 * y ^ 2 + 4 * y + 8 = (y ^ 3 + 8) + (2 * y ^ 2 + 4 * y) := by ring
      rw [e3, Nat.add_sub_cancel]
    exact hkey.symm
  have hmdvd : m ∣ x ^ 2 + 2 := ⟨y + 2, by rw [Nat.mul_comm]; exact hfac⟩
  have hprime : ∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1 ∨ p % 8 = 3 := by
    intro p hp hpm
    have hpx2 : p ∣ x ^ 2 + 2 := Nat.dvd_trans hpm hmdvd
    have hp2 : p ≠ 2 := by
      intro h2
      have h2m : 2 ∣ m := by rw [← h2]; exact hpm
      have hmod0 : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2m
      omega
    exact qr_neg_two x p hp hp2 hpx2
  have hprod : m % 8 = 1 ∨ m % 8 = 3 := prod_eight_one_three m hmpos hm2 hprime
  rcases hprod with h1 | h3 <;> omega
-- The equation x^2 = y^3 + 62 has no natural solutions.
theorem eq_no_sixtwo : ∀ x y : ℕ, x ^ 2 = y ^ 3 + 62 → False := by
  intro x y hxy
  have hZ : (x : ZMod 8) ^ 2 = (y : ZMod 8) ^ 3 + 62 := by
    have := congrArg (fun n : ℕ => (n : ZMod 8)) hxy
    push_cast at this
    exact this
  have hy3 : (y : ZMod 8) = 3 := mod8_sixtwo_forces_three (x : ZMod 8) (y : ZMod 8) hZ
  have hy8 : y % 8 = 3 := by
    have hv := congrArg ZMod.val hy3
    have e1 : (y : ZMod 8).val = y % 8 := ZMod.val_natCast 8 y
    have e2 : (3 : ZMod 8).val = 3 := ZMod.val_natCast_of_lt (by decide)
    rw [e1, e2] at hv
    exact hv
  set m := y ^ 2 + 16 - 4 * y with hm_def
  have hle : 4 * y ≤ y ^ 2 + 16 := by nlinarith
  have hm5 : m % 8 = 5 := by
    have hsum : m + 4 * y = y ^ 2 + 16 := by rw [hm_def]; exact Nat.sub_add_cancel hle
    have hy2 : y ^ 2 % 8 = 1 := by rw [pow_two, Nat.mul_mod, hy8]
    have h4y : (4 * y) % 8 = 4 := by rw [Nat.mul_mod, hy8]
    have hsum8 : (m + 4 * y) % 8 = 1 := by rw [hsum, Nat.add_mod, hy2]
    have h4 : (m % 8 + (4 * y) % 8) % 8 = 1 := by rw [← Nat.add_mod, hsum8]
    rw [h4y] at h4
    have hbound : m % 8 < 8 := Nat.mod_lt m (by decide)
    omega
  have hm2 : m % 2 = 1 := by omega
  have hmpos : 0 < m := by omega
  have hfac : x ^ 2 + 2 = (y + 4) * m := by
    have h1 : x ^ 2 + 2 = y ^ 3 + 64 := by rw [hxy]
    rw [h1, hm_def]
    have hkey : (y + 4) * (y ^ 2 + 16 - 4 * y) = y ^ 3 + 64 := by
      rw [Nat.mul_sub_left_distrib]
      have e1 : (y + 4) * (y ^ 2 + 16) = y ^ 3 + 4 * y ^ 2 + 16 * y + 64 := by ring
      have e2 : (y + 4) * (4 * y) = 4 * y ^ 2 + 16 * y := by ring
      rw [e1, e2]
      have e3 : y ^ 3 + 4 * y ^ 2 + 16 * y + 64 = (y ^ 3 + 64) + (4 * y ^ 2 + 16 * y) := by ring
      rw [e3, Nat.add_sub_cancel]
    exact hkey.symm
  have hmdvd : m ∣ x ^ 2 + 2 := ⟨y + 4, by rw [Nat.mul_comm]; exact hfac⟩
  have hprime : ∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1 ∨ p % 8 = 3 := by
    intro p hp hpm
    have hpx2 : p ∣ x ^ 2 + 2 := Nat.dvd_trans hpm hmdvd
    have hp2 : p ≠ 2 := by
      intro h2
      have h2m : 2 ∣ m := by rw [← h2]; exact hpm
      have hmod0 : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2m
      omega
    exact qr_neg_two x p hp hp2 hpx2
  have hprod : m % 8 = 1 ∨ m % 8 = 3 := prod_eight_one_three m hmpos hm2 hprime
  rcases hprod with h1 | h3 <;> omega
-- The equation x^2 = y^3 + 66 has no natural solutions.
theorem eq_no_sixsix : ∀ x y : ℕ, x ^ 2 = y ^ 3 + 66 → False := by
  intro x y hxy
  have hZ : (x : ZMod 8) ^ 2 = (y : ZMod 8) ^ 3 + 66 := by
    have := congrArg (fun n : ℕ => (n : ZMod 8)) hxy
    push_cast at this
    exact this
  have hy7 : (y : ZMod 8) = 7 := mod8_sixsix_forces_seven (x : ZMod 8) (y : ZMod 8) hZ
  have hy8 : y % 8 = 7 := by
    have hv := congrArg ZMod.val hy7
    have e1 : (y : ZMod 8).val = y % 8 := ZMod.val_natCast 8 y
    have e2 : (7 : ZMod 8).val = 7 := ZMod.val_natCast_of_lt (by decide)
    rw [e1, e2] at hv
    exact hv
  set m := y ^ 2 + 16 - 4 * y with hm_def
  have hle : 4 * y ≤ y ^ 2 + 16 := by nlinarith
  have hx2 : 2 ≤ x ^ 2 := by
    rw [hxy]
    have : 0 ≤ y ^ 3 := Nat.zero_le _
    omega
  have hm5 : m % 8 = 5 := by
    have hsum : m + 4 * y = y ^ 2 + 16 := by rw [hm_def]; exact Nat.sub_add_cancel hle
    have hy2 : y ^ 2 % 8 = 1 := by rw [pow_two, Nat.mul_mod, hy8]
    have h4y : (4 * y) % 8 = 4 := by rw [Nat.mul_mod, hy8]
    have hsum8 : (m + 4 * y) % 8 = 1 := by rw [hsum, Nat.add_mod, hy2]
    have h4 : (m % 8 + (4 * y) % 8) % 8 = 1 := by rw [← Nat.add_mod, hsum8]
    rw [h4y] at h4
    have hbound : m % 8 < 8 := Nat.mod_lt m (by decide)
    omega
  have hm2 : m % 2 = 1 := by omega
  have hmpos : 0 < m := by omega
  have hfac : x ^ 2 - 2 = (y + 4) * m := by
    have h1 : x ^ 2 - 2 = y ^ 3 + 64 := by
      rw [hxy]
      omega
    rw [h1, hm_def]
    have hkey : (y + 4) * (y ^ 2 + 16 - 4 * y) = y ^ 3 + 64 := by
      rw [Nat.mul_sub_left_distrib]
      have e1 : (y + 4) * (y ^ 2 + 16) = y ^ 3 + 4 * y ^ 2 + 16 * y + 64 := by ring
      have e2 : (y + 4) * (4 * y) = 4 * y ^ 2 + 16 * y := by ring
      rw [e1, e2]
      have e3 : y ^ 3 + 4 * y ^ 2 + 16 * y + 64 = (y ^ 3 + 64) + (4 * y ^ 2 + 16 * y) := by ring
      rw [e3, Nat.add_sub_cancel]
    exact hkey.symm
  have hmdvd : m ∣ x ^ 2 - 2 := ⟨y + 4, by rw [Nat.mul_comm]; exact hfac⟩
  have hprime : ∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1 ∨ p % 8 = 7 := by
    intro p hp hpm
    have hpx2 : p ∣ x ^ 2 - 2 := Nat.dvd_trans hpm hmdvd
    have hp2 : p ≠ 2 := by
      intro h2
      have h2m : 2 ∣ m := by rw [← h2]; exact hpm
      have hmod0 : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2m
      omega
    exact qr_two x p hp hp2 hx2 hpx2
  have hprod : m % 8 = 1 ∨ m % 8 = 7 := prod_eight_one_seven m hmpos hm2 hprime
  rcases hprod with h1 | h7 <;> omega
end H1Descent

open H1Descent
theorem OMA.solution : OMA.R_oeis_a075788_R1.H1 := by
  intro x y
  exact ⟨eq_no_six x y, eq_no_sixtwo x y, eq_no_sixsix x y⟩

