import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1
import Mathlib

-- Proof of Erdos396.erdos_396.R2.H2.R1.H2.R1.H1: with n = p m + i and 2 i < p, the last
-- base-p digit of n is i < p / 2 and the higher digits of n are the digits of m.
-- Credit: @Salofe

namespace OMA.Helpers

theorem e396pe_div_succ (p m i r : ℕ) (hip : i < p) :
    (p * m + i) / p ^ (r + 1) = m / p ^ r := by
  have hp : 0 < p := by omega
  rw [pow_succ, mul_comm (p ^ r) p, ← Nat.div_div_eq_div_mul]
  congr 1
  rw [mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hip, zero_add]

theorem e396pe_digit_iff (p i n : ℕ) (hi : 2 * i < p) (hin : i ≤ n) (hd : p ∣ n - i) :
    ((∃ r : ℕ, p ≤ 2 * ((n / p ^ r) % p)) ↔
      (∃ r : ℕ, p ≤ 2 * ((((n - i) / p) / p ^ r) % p))) := by
  obtain ⟨m, hm⟩ := hd
  have hp : 0 < p := by omega
  have hn : n = p * m + i := by omega
  have hq : (n - i) / p = m := by rw [hm, Nat.mul_div_cancel_left _ hp]
  rw [hq]
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | zero =>
      exfalso
      rw [pow_zero, Nat.div_one, hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hr
      omega
    | succ r =>
      refine ⟨r, ?_⟩
      rwa [hn, e396pe_div_succ p m i r (by omega)] at hr
  · rintro ⟨r, hr⟩
    refine ⟨r + 1, ?_⟩
    rwa [hn, e396pe_div_succ p m i r (by omega)]

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1.H1 :=
  fun p i n hi hin hd => OMA.Helpers.e396pe_digit_iff p i n hi hin hd
-- Re-run after the statement or reduction merged upstream.
