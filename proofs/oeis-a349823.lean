import OMAStatements.S_oeis_a349823
import Mathlib

open OMA.S_oeis_a349823

theorem OMA.digsum (b m : ℕ) (hb : 2 ≤ b) (hm : m < b * b) :
    (Nat.digits b m).sum = m / b + m % b := by
  rcases m.eq_zero_or_pos with rfl | hpos
  · simp
  rw [Nat.digits_def' (by omega) hpos]
  rcases (m / b).eq_zero_or_pos with h | h
  · simp [h]
  rw [Nat.digits_of_lt b _ (by omega) (Nat.div_lt_of_lt_mul hm)]
  simp [add_comm]

theorem OMA.step (T s k : ℕ) (hT : 1 ≤ T) (hk : 4 * (T * T) ≤ k)
    (hkt : k + 2 = T * (2 * s + 1)) (hP : P k) : False := by
  have : 4 * T ≤ 2 * s := by nlinarith
  obtain ⟨m, hm⟩ := hP (2 * s) (by omega)
  have : m ≤ k := by omega
  rw [OMA.digsum _ m (by omega) (by nlinarith [Nat.mul_le_mul_right (2 * s + 1) this])] at hm
  have := Nat.div_add_mod m (2 * s)
  have := Nat.mod_lt m (show 2 * s > 0 by omega)
  generalize m / (2 * s) = c at *
  generalize m % (2 * s) = r at *
  rcases lt_or_ge c T with h | h
  · obtain ⟨_ | j, rfl⟩ := Nat.exists_eq_add_of_lt h <;> ring_nf at * <;> omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h; ring_nf at *; omega

theorem OMA.key (e : ℕ) : ∀ k, P k → 4 ^ e ≤ k → 2 ^ e ∣ k + 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    intro k hP hk
    obtain ⟨t, ht⟩ := ih k hP (le_trans (Nat.pow_le_pow_right (by norm_num) e.le_succ) hk)
    rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨s, by rw [ht, pow_succ]; ring⟩
    · exact (OMA.step (2 ^ e) s k Nat.one_le_two_pow (by rw [pow_succ, show 4 = 2 * 2 by rfl, mul_pow] at hk; linarith) ht hP).elim

theorem OMA.solution : type_of% @OMA.S_oeis_a349823.main := by
  intro hinf e
  refine ⟨4 ^ e + 1, fun n hn => ?_⟩
  have h (j) (hj : 4 ^ e ≤ j) := Int.natCast_dvd_natCast.2 (OMA.key e _ (Nat.nth_mem_of_infinite hinf j) (hj.trans (Nat.nth_strictMono hinf).le_apply))
  have := dvd_sub (h (n + 1 - 1) (by omega)) (h (n - 1) (by omega))
  push_cast at this
  simpa [a, A] using this
