import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5
import Mathlib

/-!
The endpoint one below a multiple of a power of the factorial: it exceeds the window length, every
small prime divides its successor to a high power, and a prime missing a term has valuation zero.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5.H2 := by
  intro k m hm
  have hfac : k + 2 ≤ (k + 2).factorial := Nat.self_le_factorial (k + 2)
  have hpow : (k + 2).factorial ≤ (k + 2).factorial ^ (k + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero k) _
  have hbig : k + 2 ≤ m * (k + 2).factorial ^ (k + 1) :=
    (hfac.trans hpow).trans (Nat.le_mul_of_pos_left _ hm)
  refine ⟨by omega, ?_, ?_⟩
  · intro p hp hpk
    have e : m * (k + 2).factorial ^ (k + 1) - 1 + 1 = m * (k + 2).factorial ^ (k + 1) := by omega
    rw [e]
    have hd : p ∣ (k + 2).factorial := Nat.dvd_factorial hp.pos (by omega)
    exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hd (k + 1)) m
  · intro p i _ _ _ h
    exact Nat.factorization_eq_zero_of_not_dvd h
