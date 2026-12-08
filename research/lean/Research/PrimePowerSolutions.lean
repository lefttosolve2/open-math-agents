import Research.PrimeDivisorsOfSolutions
import Mathlib.NumberTheory.Basic

/-! # All prime-power solutions to the A327468 congruence -/

namespace A327468

theorem prime_power_iff {k p e : ℕ} (hk : 3 ≤ k) (hp : p.Prime) (he : 0 < e) :
    p ^ e ∣ k ^ (p ^ e) + k - 1 ↔
      p ∣ 2 * k - 1 ∧ p ^ e ∣ (k - 1) ^ (p - 1) - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hk1 : 1 ≤ k := by omega
  have hr : k ^ (p ^ e) + k - 1 = k ^ (p ^ e) + (k - 1) := by omega
  constructor
  · intro h
    refine ⟨?_, prime_power_bound hk (pow_pos hp.pos _) h hp he dvd_rfl⟩
    have hd := (dvd_pow_self p he.ne').trans h
    rw [hr, ← ZMod.natCast_eq_zero_iff] at hd
    rw [Nat.cast_add, Nat.cast_pow, ZMod.pow_card_pow] at hd
    rw [show 2 * k - 1 = k + (k - 1) by omega, ← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    exact hd
  · rintro ⟨hbase, hunit⟩
    have hInt : (p : ℤ) ∣ (k : ℤ) - (1 - k) := by
      have h : (p : ℤ) ∣ ((2 * k - 1 : ℕ) : ℤ) := by exact_mod_cast hbase
      convert h using 1
      omega
    have hLift := (pow_dvd_pow (p : ℤ) (Nat.le_succ e)).trans (dvd_sub_pow_of_dvd_sub hInt e)
    have hcong : ((k : ZMod (p^e)) ^ (p ^ e)) = (1 - k) ^ (p ^ e) := by
      have h := (ZMod.intCast_eq_intCast_iff_dvd_sub
        ((1 - (k : ℤ)) ^ p ^ e) ((k : ℤ) ^ p ^ e) (p^e)).2 (by simpa using hLift)
      simpa using h.symm
    have hodd : Odd p := by
      rcases hp.eq_two_or_odd with h | h
      · subst p
        omega
      · exact Nat.odd_iff.mpr h
    have heven : Even (p - 1) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t, by omega⟩
    have hpos : 1 ≤ (k - 1) ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    have hu : (((k - 1 : ℕ) : ZMod (p ^ e)) ^ (p - 1)) = 1 := by
      have hu := (ZMod.natCast_eq_zero_iff ..).2 hunit
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hu
      exact hu
    let x : ZMod (p ^ e) := 1 - k
    have hx : x ^ (p - 1) = 1 := by
      rw [show x = -((k - 1 : ℕ) : ZMod (p ^ e)) by simp [x, Nat.cast_sub hk1], heven.neg_pow]
      exact hu
    have hxp : x ^ p = x := by
      calc
        x ^ p = x ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.one_le]
        _ = x := by rw [pow_succ, hx, one_mul]
    have hall (j : ℕ) : x ^ p ^ j = x := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ p, pow_mul, ih, hxp]
    rw [hr, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, hcong, Nat.cast_sub hk1,
      Nat.cast_one]
    change x ^ p ^ e + ((k : ZMod (p ^ e)) - 1) = 0
    rw [hall]
    dsimp [x]
    ring

/-- The only positive powers of a prime in A327468 itself are 3, 5, and 25. -/
theorem base_eight {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    p ^ e ∣ 8 ^ (p ^ e) + 7 ↔ p ^ e ∈ ({3, 5, 25} : Finset ℕ) := by
  have h := prime_power_iff (k := 8) (by decide) hp he
  change (p ^ e ∣ 8 ^ (p ^ e) + 7) ↔ _ at h
  constructor
  · intro hd
    obtain ⟨h15, hpow⟩ := h.mp hd
    change p ∣ 3 * 5 at h15
    rcases hp.dvd_mul.mp h15 with h3 | h5
    · have h3' : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3
      subst p
      have hele : e < 2 := by
        by_contra! hh
        have h9 := (pow_dvd_pow 3 hh).trans hpow
        norm_num at h9
      have he1 : e = 1 := by omega
      simp [he1]
    · have h5' : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5
      subst p
      have hele : e < 3 := by
        by_contra! hh
        have h125 := (pow_dvd_pow 5 hh).trans hpow
        norm_num at h125
      interval_cases e <;> norm_num at *
  · intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hval | hval | hval <;> rw [hval] <;> decide

#print axioms base_eight
#print axioms prime_power_iff

end A327468
