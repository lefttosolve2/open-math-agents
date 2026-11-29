import OMAReductions.R_oeis_a039654_R1
import Mathlib

/-!
For each 2 ≤ n ≤ 100 the orbit of n under x ↦ σ(x) - 1 reaches a prime within 5 steps; the
number of steps is tabulated and the kernel checks primality of the endpoint by trial division.
-/

namespace A039654Bounded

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


private def g (x : ℕ) : ℕ := (∑ d ∈ x.divisors, d) - 1

private theorem f_eq : OMA.S_oeis_a039654.f = g := by
  funext x
  simp only [OMA.S_oeis_a039654.f, g, ArithmeticFunction.sigma_one_apply]

/-- The number of steps needed for `n = 2, ..., 100`. -/
private def steps : List ℕ :=
  [0, 0, 2, 0, 1, 0, 2, 5, 1, 0, 4, 0, 1, 1, 2, 0, 2, 0, 1, 1, 2, 0, 1, 2, 1, 3, 2, 0, 1, 0, 5, 1, 1,
    1, 2, 0, 1, 2, 1, 0, 4, 0, 1, 5, 1, 0, 2, 4, 2, 1, 1, 0, 3, 1, 3, 1, 1, 0, 1, 0, 4, 1, 2, 1, 2,
    0, 3, 4, 2, 0, 2, 0, 1, 2, 1, 4, 1, 0, 2, 2, 3, 0, 1, 1, 1, 3, 1, 0, 1, 2, 1, 1, 2, 3, 1, 0, 3,
    2, 2]

set_option maxRecDepth 100000 in
private theorem table : ∀ n : ℕ, n < 101 → 2 ≤ n →
    sieve (g^[steps.getD (n - 2) 0] n) = true := by
  decide +kernel

theorem bounded : OMA.R_oeis_a039654_R1.H1 := by
  intro n h2 h100
  refine ⟨steps.getD (n - 2) 0, ?_⟩
  rw [f_eq]
  exact (sieve_spec _).mp (table n (by omega) h2)

end A039654Bounded

theorem OMA.solution : OMA.R_oeis_a039654_R1.H1 := A039654Bounded.bounded
