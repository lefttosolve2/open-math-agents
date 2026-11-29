import OMAReductions.R_oeis_a398551_R1
import Mathlib

/-!
A finite check over `p ≤ 628`: no `p` has both `p` and `628 - p` isolated primes. Primality is
decided by trial division up to the square root and the range is checked by kernel evaluation.
-/

namespace IsolatedCheck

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

private def iso (p : ℕ) : Bool := sieve p && !sieve (p - 2) && !sieve (p + 2)

private theorem iso_spec (p : ℕ) :
    iso p = true ↔ (p.Prime ∧ ¬ (p - 2).Prime ∧ ¬ (p + 2).Prime) := by
  simp only [iso, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, sieve_spec]
  tauto

private theorem none : ∀ p ∈ Finset.range 629, (iso p && iso (628 - p)) = false := by
  decide +kernel

end IsolatedCheck

open IsolatedCheck OMA.S_oeis_a398551 in
theorem OMA.solution : OMA.R_oeis_a398551_R1.H1 := by
  rintro ⟨p, q, hp, hq, hsum⟩
  have hq' : q = 628 - p := by omega
  subst hq'
  have h := none p (Finset.mem_range.mpr (by omega))
  have h1 : iso p = true := (iso_spec p).mpr hp
  have h2 : iso (628 - p) = true := (iso_spec _).mpr hq
  rw [h1, h2] at h
  exact absurd h (by decide)
