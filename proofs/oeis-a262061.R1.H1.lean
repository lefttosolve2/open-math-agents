import OMAReductions.R_oeis_a262061_R1
import Mathlib

/-! The weak form of Firoozbakht's inequality for `1 ≤ n ≤ 50`. The integer inequality
`p_(n+1) ^ n < p_n ^ (n+1)` on the table of the first 51 primes gives
`log p_(n+1) / log p_n < 1 + 1/n`, and `(1 + 1/n) ^ n < e` because `1 + x < exp x` for `x ≠ 0`. -/

-- Adapted from proofs/Firoozbakht.firoozbakht_conjecture.R1.H1.lean of this repository (Doğa Özden, @dogaozden).

namespace OMA.Step_oeis_a262061_R1_H1

/-- The first 51 primes. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

/-- Each table entry is prime and is preceded by exactly its index many primes. -/
theorem table : ∀ i < 51, Nat.Prime (L.getD i 0) ∧ Nat.count Nat.Prime (L.getD i 0) = i := by
  decide +kernel

/-- The integer form of Firoozbakht's inequality on the table. -/
theorem ineq : ∀ n < 50, (L.getD (n + 1) 0) ^ (n + 1) < (L.getD n 0) ^ (n + 2) := by
  decide +kernel

theorem nth_eq (i : ℕ) (hi : i < 51) : Nat.nth Nat.Prime i = L.getD i 0 := by
  obtain ⟨h1, h2⟩ := table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

/-- `(log a / log b) ^ n < e` from `a ^ n < b ^ (n + 1)`. -/
theorem weak (a b n : ℕ) (ha : 1 ≤ a) (hb : 2 ≤ b) (hn : 0 < n) (h : a ^ n < b ^ (n + 1)) :
    (Real.log (a : ℝ) / Real.log (b : ℝ)) ^ n < Real.exp 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne : (n : ℝ) ≠ 0 := hn'.ne'
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hlb : 0 < Real.log (b : ℝ) := Real.log_pos hb'
  have hla : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg ha'
  have hcast : (a : ℝ) ^ n < (b : ℝ) ^ (n + 1) := by exact_mod_cast h
  have hlog : (n : ℝ) * Real.log (a : ℝ) < ((n : ℝ) + 1) * Real.log (b : ℝ) := by
    have := Real.log_lt_log (pow_pos (by linarith) n) hcast
    rwa [Real.log_pow, Real.log_pow, Nat.cast_add_one] at this
  have hinv : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hne
  have hratio : Real.log (a : ℝ) / Real.log (b : ℝ) < 1 / (n : ℝ) + 1 := by
    rw [div_lt_iff₀ hlb]
    refine lt_of_mul_lt_mul_left ?_ hn'.le
    calc (n : ℝ) * Real.log (a : ℝ) < ((n : ℝ) + 1) * Real.log (b : ℝ) := hlog
      _ = (n : ℝ) * ((1 / (n : ℝ) + 1) * Real.log (b : ℝ)) := by
          linear_combination (-Real.log (b : ℝ)) * hinv
  have hexp : 1 / (n : ℝ) + 1 < Real.exp (1 / (n : ℝ)) :=
    Real.add_one_lt_exp (one_div_pos.mpr hn').ne'
  calc (Real.log (a : ℝ) / Real.log (b : ℝ)) ^ n < (1 / (n : ℝ) + 1) ^ n :=
        pow_lt_pow_left₀ hratio (div_nonneg hla hlb.le) hn.ne'
    _ < Real.exp (1 / (n : ℝ)) ^ n := pow_lt_pow_left₀ hexp (by positivity) hn.ne'
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, hinv]

theorem weak_le (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 50) :
    (Real.log (OMA.S_oeis_a262061.prime (n + 1)) / Real.log (OMA.S_oeis_a262061.prime n)) ^ n <
      Real.exp 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hnext : OMA.S_oeis_a262061.prime (k + 1 + 1) = L.getD (k + 1) 0 := by
    rw [OMA.S_oeis_a262061.prime, Nat.add_sub_cancel, nth_eq (k + 1) (by omega)]
  have hthis : OMA.S_oeis_a262061.prime (k + 1) = L.getD k 0 := by
    rw [OMA.S_oeis_a262061.prime, Nat.add_sub_cancel, nth_eq k (by omega)]
  rw [hnext, hthis]
  exact weak (L.getD (k + 1) 0) (L.getD k 0) (k + 1) (table (k + 1) (by omega)).1.pos
    (table k (by omega)).1.two_le (by omega) (ineq k (by omega))

end OMA.Step_oeis_a262061_R1_H1

theorem OMA.solution : OMA.R_oeis_a262061_R1.H1 :=
  OMA.Step_oeis_a262061_R1_H1.weak_le
