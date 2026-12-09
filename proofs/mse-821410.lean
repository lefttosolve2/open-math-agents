import OMAStatements.S_mse_821410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_821410.main := by
  have L : ∀ q r : ℕ, q.Prime → r.Prime → q * r = 19 + q + r → q ^ 2 + r ^ 2 = 130 := by
    intro q r hq hr h
    have hq2 := hq.two_le
    have hr2 := hr.two_le
    have hqb : q ≤ 21 := by
      by_contra hc
      push_neg at hc
      nlinarith
    have hrb : r ≤ 21 := by
      by_contra hc
      push_neg at hc
      nlinarith
    interval_cases q <;> interval_cases r <;> revert hq hr h <;> norm_num
  intro p q r hp hq hr h
  have h19 : 19 ∣ p * q * r := ⟨p + q + r, h⟩
  have hp19 : (19 : ℕ).Prime := by norm_num
  rcases (Nat.Prime.dvd_mul hp19).mp h19 with h' | h'
  · rcases (Nat.Prime.dvd_mul hp19).mp h' with h'' | h''
    · have e : p = 19 := ((Nat.prime_dvd_prime_iff_eq hp19 hp).mp h'').symm
      subst e
      have := L q r hq hr (by linarith)
      linarith
    · have e : q = 19 := ((Nat.prime_dvd_prime_iff_eq hp19 hq).mp h'').symm
      subst e
      have := L p r hp hr (by linarith)
      linarith
  · have e : r = 19 := ((Nat.prime_dvd_prime_iff_eq hp19 hr).mp h').symm
    subst e
    have := L p q hp hq (by linarith)
    linarith
