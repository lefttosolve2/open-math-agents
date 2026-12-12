import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R4.H1.R3.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R4.H1.R3.H1.R2.H2.R1
-- Credit: @gbkr

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1.H1 := by
  intro p a d hp hp2 ha hd hmin
  have : Fact p.Prime := ⟨hp⟩
  have cast : ∀ j : ℕ, p ∣ 1 + 2 ^ j ↔ (2 : ZMod p) ^ j = -1 := by
    intro j
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  have hxd := (cast d).mp hd
  have hmin' : ∀ j < d, (2 : ZMod p) ^ j ≠ -1 := fun j hj h => hmin j hj ((cast j).mpr h)
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · have h2 : p ∣ 2 := by simpa using hd
      exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2) hp2
    · exact h
  have key : ∀ n : ℕ, ((2 : ZMod p) ^ n = 1 ∨ (2 : ZMod p) ^ n = -1) → d ∣ n := by
    intro n hn
    have hsplit : (2 : ZMod p) ^ n = (-1) ^ (n / d) * 2 ^ (n % d) := by
      rw [← hxd, ← pow_mul, ← pow_add, Nat.div_add_mod]
    have hs : (2 : ZMod p) ^ (n % d) = 1 ∨ (2 : ZMod p) ^ (n % d) = -1 := by
      rcases neg_one_pow_eq_or (ZMod p) (n / d) with h | h <;> rw [h] at hsplit <;>
        rcases hn with h' | h' <;> rw [h'] at hsplit
      · left; simpa using hsplit.symm
      · right; simpa using hsplit.symm
      · right; linear_combination hsplit
      · left; linear_combination hsplit
    have hlt : n % d < d := Nat.mod_lt _ hdpos
    rcases hs with h | h
    · by_contra hnd
      have hpos : 0 < n % d := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
      have : (2 : ZMod p) ^ (d - n % d) = -1 := by
        have : (2 : ZMod p) ^ (d - n % d) * 2 ^ (n % d) = -1 := by
          rw [← pow_add, Nat.sub_add_cancel hlt.le, hxd]
        rw [h, mul_one] at this
        exact this
      exact hmin' (d - n % d) (by omega) this
    · exact absurd h (hmin' _ hlt)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  exact Nat.dvd_gcd (key a (Or.inr ((cast a).mp ha)))
    (key (p - 1) (Or.inl (ZMod.pow_card_sub_one_eq_one h2ne)))
