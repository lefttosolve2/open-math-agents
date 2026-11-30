import OMAReductions.R_OeisA238568_conjecture_3_R2
import Mathlib

/-!
For each n from 7 to 100 a value of k is tabulated. The prime count is recomputed by a running
count with trial division, and the kernel checks the primality of n ^ 2 + pi(k n) - 1 by trial
division.
-/

namespace A238568Bounded

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

private def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

private theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
  simp only [sieve, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.mp hp).2 k lo this


private def pcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => pcount n + (if sieve n then 1 else 0)

private theorem pcount_eq (n : ℕ) : pcount n = Nat.count Nat.Prime n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pcount, Nat.count_succ, ih]
    by_cases h : n.Prime
    · rw [if_pos h, if_pos ((sieve_spec n).mpr h)]
    · have hs : sieve n = false := by
        rcases hb : sieve n with _ | _
        · rfl
        · exact absurd ((sieve_spec n).mp hb) h
      rw [if_neg h, hs]
      rfl

private theorem pi_eq (m : ℕ) : Nat.primeCounting m = pcount (m + 1) := by
  rw [pcount_eq]
  rfl

/-- The value of `k` used for `n = 7, ..., 100` (the first seven entries are unused). -/
private def ws : List ℕ := [
  0, 0, 0, 0, 0, 0, 0, 5, 1, 3, 1, 3, 6, 10, 4, 4, 5, 4, 5, 12, 4, 4, 1, 3, 4, 6, 12, 16, 7, 3, 4,
  1, 11, 16, 3, 7, 9, 7, 7, 6, 2, 1, 15, 2, 1, 6, 1, 12, 13, 8, 13, 7, 4, 14, 11, 8, 8, 24, 4, 8,
  6, 9, 15, 11, 24, 17, 1, 1, 5, 2, 2, 3, 7, 17, 16, 2, 23, 9, 8, 2, 1, 9, 2, 1, 3, 1, 5, 1, 18, 9,
  1, 18, 3, 3, 14, 11, 1, 1, 19, 20, 3]

private theorem table : ∀ n : ℕ, n < 101 → 6 < n →
    0 < ws.getD n 0 ∧ ws.getD n 0 < n ∧
      sieve (n ^ 2 + pcount (ws.getD n 0 * n + 1) - 1) = true := by
  decide +kernel

end A238568Bounded

theorem OMA.solution : OMA.R_OeisA238568_conjecture_3_R2.H1 := by
  intro n lo hi
  obtain ⟨h1, h2, h3⟩ := A238568Bounded.table n (by omega) lo
  refine ⟨A238568Bounded.ws.getD n 0, h1, h2, ?_⟩
  rw [A238568Bounded.pi_eq]
  exact (A238568Bounded.sieve_spec _).mp h3
