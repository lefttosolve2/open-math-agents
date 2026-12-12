import OMAStatements.S_mo_364413
import Mathlib

open OMA.S_mo_364413

private lemma cast_pow_eq_one_iff (m r k : ℕ) :
    (r : ZMod m) ^ k = 1 ↔ (m : ℤ) ∣ 1 - (r : ℤ) ^ k := by
  have : (r : ZMod m) ^ k = 1 ↔ ((r ^ k : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    push_cast; rfl
  rw [this, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd]
  push_cast; rfl

theorem OMA.solution : type_of% @OMA.S_mo_364413.main := by
  intro q r _ _ _ _
  set P := (Finset.range (q + 1)).filter Nat.Prime with hP
  have hN : (primorial q : ℤ) = ∏ p ∈ P, (p : ℤ) := by
    rw [primorial]; push_cast; rfl
  have key : ∀ k, (r : ZMod (primorial q)) ^ k = 1 ↔ ∀ p ∈ P, (r : ZMod p) ^ k = 1 := by
    intro k
    rw [cast_pow_eq_one_iff]
    constructor
    · intro h p hp
      rw [cast_pow_eq_one_iff]
      refine dvd_trans ?_ h
      rw [hN]
      exact Finset.dvd_prod_of_mem _ hp
    · intro h
      rw [hN]
      apply Finset.prod_dvd_of_coprime
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes ha' hb').mpr hab)
      · intro p hp
        exact (cast_pow_eq_one_iff _ _ _).mp (h p hp)
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    apply (key _).mpr
    intro p hp
    exact orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm hp)
  · apply Finset.lcm_dvd
    intro p hp
    exact orderOf_dvd_iff_pow_eq_one.mpr ((key _).mp (pow_orderOf_eq_one _) p hp)
