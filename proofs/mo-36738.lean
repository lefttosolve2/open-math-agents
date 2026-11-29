import OMAStatements.S_mo_36738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hpos : 0 < n := by omega
  have hmf : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  constructor
  · rintro (hp | ⟨a, b, ha, hb, rfl⟩)
    · left
      rw [hp.minFac_eq]
      exact Nat.div_self hpos
    · right
      rcases (Nat.Prime.dvd_mul hmf).1 (Nat.minFac_dvd (a * b)) with h | h
      · have e : (a * b).minFac = a := (Nat.prime_dvd_prime_iff_eq hmf ha).1 h
        rw [e, Nat.mul_div_cancel_left _ ha.pos]
        exact hb
      · have e : (a * b).minFac = b := (Nat.prime_dvd_prime_iff_eq hmf hb).1 h
        rw [e, Nat.mul_div_cancel _ hb.pos]
        exact ha
  · rintro (h | h)
    · left
      rw [h, mul_one] at hmul
      rw [← hmul]
      exact hmf
    · right
      exact ⟨n.minFac, n / n.minFac, hmf, h, hmul.symm⟩
