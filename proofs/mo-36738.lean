import OMAStatements.S_mo_36738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hpos : 0 < n.minFac := hp.pos
  have hdiv : n.minFac ∣ n := Nat.minFac_dvd n
  have hn' : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' hdiv).symm
  constructor
  · rintro (h | ⟨a, b, ha, hb, rfl⟩)
    · left
      rw [h.minFac_eq, Nat.div_self h.pos]
    · right
      have hm : (a * b).minFac ∣ a * b := Nat.minFac_dvd _
      rcases (Nat.Prime.dvd_mul hp).mp hm with h | h
      · have : (a * b).minFac = a := (Nat.prime_dvd_prime_iff_eq hp ha).mp h
        rw [this, Nat.mul_div_cancel_left _ ha.pos]; exact hb
      · have : (a * b).minFac = b := (Nat.prime_dvd_prime_iff_eq hp hb).mp h
        rw [this, Nat.mul_div_cancel _ hb.pos]; exact ha
  · rintro (h | h)
    · left
      rw [h, mul_one] at hn'
      rw [hn']; exact hp
    · right
      exact ⟨n.minFac, n / n.minFac, hp, h, hn'⟩
