import OMAStatements.S_mo_36738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hn1 : n ≠ 1 := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  obtain ⟨q, hq⟩ := Nat.minFac_dvd n
  have hdiv : n / n.minFac = q := by
    apply Nat.div_eq_of_eq_mul_left hp.pos
    rw [mul_comm]; exact hq
  rw [hdiv]
  constructor
  · rintro (h | ⟨a, b, ha, hb, hab⟩)
    · left
      have : n.minFac = n := h.minFac_eq
      rw [this] at hq
      have : n * q = n * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    · right
      have hd : n.minFac ∣ a * b := hab ▸ Nat.minFac_dvd n
      rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
      · have e : n.minFac = a := (Nat.prime_dvd_prime_iff_eq hp ha).1 h
        have : n.minFac * q = n.minFac * b := hq.symm.trans (hab.trans (by rw [e]))
        rw [Nat.eq_of_mul_eq_mul_left hp.pos this]; exact hb
      · have e : n.minFac = b := (Nat.prime_dvd_prime_iff_eq hp hb).1 h
        have : n.minFac * q = n.minFac * a := hq.symm.trans (hab.trans (by rw [e, mul_comm]))
        rw [Nat.eq_of_mul_eq_mul_left hp.pos this]; exact ha
  · rintro (h | h)
    · left
      rw [hq, h, mul_one]; exact hp
    · right
      exact ⟨n.minFac, q, hp, h, hq⟩
