import OMAReductions.R_oeis_a185104_R1

open OMA.S_oeis_a185104

def OMA.aux_pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, k, m =>
    if k = 0 then 1 % m
    else if k % 2 = 0 then OMA.aux_pm f a (k / 2) m * OMA.aux_pm f a (k / 2) m % m
    else OMA.aux_pm f a (k / 2) m * OMA.aux_pm f a (k / 2) m % m * a % m

theorem OMA.aux_pm_eq (a m : ℕ) : ∀ (f k : ℕ), k < 2 ^ f → OMA.aux_pm f a k m = a ^ k % m := by
  intro f
  induction f with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    rw [this]; simp [OMA.aux_pm]
  | succ f ih =>
    intro k hk
    show (if k = 0 then 1 % m
      else if k % 2 = 0 then OMA.aux_pm f a (k / 2) m * OMA.aux_pm f a (k / 2) m % m
      else OMA.aux_pm f a (k / 2) m * OMA.aux_pm f a (k / 2) m % m * a % m) = _
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [if_pos h0, h0]; simp
    · rw [if_neg (by omega)]
      have hk2 : k / 2 < 2 ^ f := by
        rw [pow_succ] at hk; omega
      rw [ih (k / 2) hk2]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [if_pos h]
        have e : k = k / 2 + k / 2 := by omega
        conv_rhs => rw [e, pow_add, Nat.mul_mod]
      · rw [if_neg (by omega)]
        have e : k = k / 2 + k / 2 + 1 := by omega
        conv_rhs => rw [e, pow_succ, pow_add, Nat.mul_mod, Nat.mul_mod (a ^ (k / 2))]
        simp [Nat.mul_mod, Nat.mod_mod]

theorem OMA.aux_zpow_one_iff (p a k : ℕ) (hp : 1 < p) :
    ((a : ZMod p) ^ k = 1) ↔ a ^ k % p = 1 := by
  have h1 : ((a : ZMod p) ^ k = 1) ↔ (((a ^ k : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p)) := by
    push_cast; rfl
  rw [h1, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

set_option maxRecDepth 100000 in
open OMA.S_oeis_a185104 in
theorem OMA.aux_r19 : (repunit 19).Prime := by
  have hv : repunit 19 = 1111111111111111111 := by norm_num [repunit]
  rw [hv]
  have hfac : 1111111111111111111 - 1 = 2 * 3 ^ 2 * 5 * 7 * 11 * 13 * 19 * 37 * 52579 * 333667 := by
    norm_num
  have hpw : ∀ k : ℕ, k < 2 ^ 64 →
      (((3 : ℕ) : ZMod 1111111111111111111) ^ k = 1 ↔ OMA.aux_pm 64 3 k 1111111111111111111 = 1) := by
    intro k hk
    rw [OMA.aux_zpow_one_iff _ _ _ (by norm_num), OMA.aux_pm_eq 3 _ 64 k hk]
  apply lucas_primality 1111111111111111111 ((3 : ℕ) : ZMod 1111111111111111111)
  · exact (hpw _ (by norm_num)).mpr (by decide)
  · intro q hq hdvd
    rw [hfac] at hdvd
    have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 19 ∨ q = 37 ∨ q = 52579 ∨
        q = 333667 := by
      have p52579 : Nat.Prime 52579 := by norm_num
      have p333667 : Nat.Prime 333667 := by norm_num
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
          · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
            · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
              · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
                · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
                  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
                    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
                      · left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
                      · right; left
                        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
                    · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
                  · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
                · right; right; right; right; left
                  exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
              · right; right; right; right; right; left
                exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
            · right; right; right; right; right; right; left
              exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
          · right; right; right; right; right; right; right; left
            exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
        · right; right; right; right; right; right; right; right; left
          exact (Nat.prime_dvd_prime_iff_eq hq p52579).mp h
      · right; right; right; right; right; right; right; right; right
        exact (Nat.prime_dvd_prime_iff_eq hq p333667).mp h
    intro hone
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd ((hpw _ (by norm_num)).mp hone) (by decide)

theorem OMA.solution : OMA.R_oeis_a185104_R1.H1 := OMA.aux_r19
