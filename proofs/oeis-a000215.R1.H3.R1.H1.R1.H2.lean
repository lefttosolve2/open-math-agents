import OMAReductions.R_oeis_a000215_R1_H3_R1_H1_R1
import Mathlib

-- Step oeis-a000215.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a000215.R1.H3.R1.H1.R1
-- Credit: @Murphy-Meng
-- H2 := ∀ t : ℕ, Odd t → 1 < t → (16 * t ^ 2 + 1).Prime → ¬ (16 * t ^ 2 + 1 ∣ 2 ^ (4 * t) - 1)

theorem OMA.solution : OMA.R_oeis_a000215_R1_H3_R1_H1_R1.H2 := by
  intro t ht hgt hp hdvd
  let p : ℕ := 16 * t ^ 2 + 1
  let a : ℕ := 1 + 4 * t
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := ⟨8 * t ^ 2, by dsimp [p]; ring⟩
  have ha_odd : Odd a := ⟨2 * t, by dsimp [a]; ring⟩
  have ha4 : a % 4 = 1 := by dsimp [a]; omega
  have hmod : (p : ℤ) % (a : ℤ) = (2 : ℤ) % (a : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    exact ⟨4 * (t : ℤ) - 1, by dsimp [p, a]; push_cast; ring⟩
  have ht_mod : t % 2 = 1 := Nat.odd_iff.mp ht
  have ha_mod8 : a % 8 = 5 := by dsimp [a]; omega
  have ha_mod2 : a % 2 = 1 := by dsimp [a]; omega
  have hjac : jacobiSym (a : ℤ) p = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four ha4 hp_odd]
    rw [jacobiSym.mod_left' hmod]
    rw [jacobiSym.at_two ha_odd]
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    rw [if_neg (by omega), if_neg (by omega)]
  have hp0 : (16 : ZMod p) * (t : ZMod p) ^ 2 + 1 = 0 := by
    have h0 : (p : ZMod p) = 0 := ZMod.natCast_self p
    dsimp [p] at h0
    push_cast at h0
    exact h0
  have ha_sq : ((a : ℤ) : ZMod p) ^ 2 = (2 : ZMod p) * (4 * (t : ZMod p)) := by
    have h1 : ((a : ℤ) : ZMod p) = 1 + 4 * (t : ZMod p) := by
      dsimp [a]
      push_cast
      ring
    rw [h1]
    calc (1 + 4 * (t : ZMod p)) ^ 2
        = (16 * (t : ZMod p) ^ 2 + 1) + 2 * (4 * (t : ZMod p)) := by ring
      _ = 0 + 2 * (4 * (t : ZMod p)) := by rw [hp0]
      _ = 2 * (4 * (t : ZMod p)) := by ring
  have h4t_sq : (4 * (t : ZMod p)) ^ 2 = -1 := by
    calc (4 * (t : ZMod p)) ^ 2
        = (16 * (t : ZMod p) ^ 2 + 1) - 1 := by ring
      _ = 0 - 1 := by rw [hp0]
      _ = -1 := by ring
  have h4t_pow : (4 * (t : ZMod p)) ^ (4 * t ^ 2) = 1 := by
    rw [show 4 * t ^ 2 = 2 * (2 * t ^ 2) by ring, pow_mul, h4t_sq]
    rw [pow_mul, neg_one_sq, one_pow]
  have hpow_half : ((a : ℤ) : ZMod p) ^ (p / 2) = (2 : ZMod p) ^ (4 * t ^ 2) := by
    have hdiv : p / 2 = 2 * (4 * t ^ 2) := by
      dsimp [p]
      generalize t ^ 2 = u
      omega
    rw [hdiv, pow_mul, ha_sq, mul_pow, h4t_pow, mul_one]
  have htwo_pow : (2 : ZMod p) ^ (4 * t ^ 2) = (-1 : ZMod p) := by
    have hl : ((legendreSym p (a : ℤ) : ℤ) : ZMod p) = (2 : ZMod p) ^ (4 * t ^ 2) := by
      rw [legendreSym.eq_pow p (a : ℤ), hpow_half]
    rw [jacobiSym.legendreSym.to_jacobiSym p (a : ℤ), hjac] at hl
    rw [Int.cast_neg, Int.cast_one] at hl
    exact hl.symm
  have htwo_4t : (2 : ZMod p) ^ (4 * t) = 1 := by
    have h0 : ((2 ^ (4 * t) - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    rw [Nat.cast_sub Nat.one_le_two_pow] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  have htwo_pow1 : (2 : ZMod p) ^ (4 * t ^ 2) = 1 := by
    rw [show 4 * t ^ 2 = 4 * t * t by ring, pow_mul, htwo_4t, one_pow]
  have hcontra : (-1 : ZMod p) = (1 : ZMod p) := htwo_pow.symm.trans htwo_pow1
  have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
    calc ((2 : ℕ) : ZMod p)
        = (1 : ZMod p) - (-1 : ZMod p) := by push_cast; ring
      _ = (1 : ZMod p) - 1 := by rw [hcontra]
      _ = 0 := sub_self 1
  have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
  dsimp [p] at hle
  nlinarith
