import OMAStatements.S_oeis_a319197

/-!
# A319197: 2^n divides Fibonacci(2^(n-2)*3*m)

We prove that for all `n ≥ 3` and `m : ℕ`, `2 ^ n ∣ Nat.fib (2 ^ (n - 2) * 3 * m)`.
By `Nat.fib_dvd`, it suffices to prove the `m = 1` case, which follows by induction
on `n ≥ 3` using the Fibonacci doubling identity `F(2k) = F(k) * (2 * F(k - 1) + F(k))`.
-/

namespace OMA.P_oeis_a319197

private lemma fib_two_mul_succ (j : ℕ) :
    Nat.fib (2 * (j + 1)) = Nat.fib (j + 1) * (2 * Nat.fib j + Nat.fib (j + 1)) := by
  have h1 : 2 * (j + 1) = j + (j + 1) + 1 := by omega
  rw [h1, Nat.fib_add, Nat.fib_add_two]
  ring

private lemma pow_two_dvd_fib_base (n : ℕ) (hn : 3 ≤ n) :
    2 ^ n ∣ Nat.fib (2 ^ (n - 2) * 3) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hk : 0 < 2 ^ (n - 2) * 3 := by positivity
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Nat.succ_eq_add_one] at hj
    have hidx : 2 ^ (n + 1 - 2) * 3 = 2 * (j + 1) := by
      have hsub : n + 1 - 2 = (n - 2) + 1 := by omega
      rw [hsub, pow_succ', mul_assoc, hj]
    rw [hidx, fib_two_mul_succ, ← hj]
    have h2 : 2 ∣ Nat.fib (2 ^ (n - 2) * 3) :=
      dvd_trans (dvd_pow_self 2 (by omega)) ih
    have heven : 2 ∣ 2 * Nat.fib j + Nat.fib (2 ^ (n - 2) * 3) :=
      dvd_add (dvd_mul_right 2 _) h2
    simpa [pow_succ] using mul_dvd_mul ih heven

end OMA.P_oeis_a319197

theorem OMA.solution : type_of% @OMA.S_oeis_a319197.main := by
  intro n m hn
  exact dvd_trans (OMA.P_oeis_a319197.pow_two_dvd_fib_base n hn) (Nat.fib_dvd _ _ (dvd_mul_right _ m))
