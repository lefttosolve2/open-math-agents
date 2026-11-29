import OMAReductions.R_oeis_a292364_R1
import Mathlib

/-!
For each listed n the full prime factorisation of 2 ^ n - 1 is given, with all factors below
n ^ 2. For every other 2 ≤ n ≤ 60 a divisor w > 1 of 2 ^ n - 1 with no divisor in [2, n ^ 2)
is given, so the least prime factor of w is a prime factor of 2 ^ n - 1 that is at least n ^ 2.
-/

namespace A292364Bounded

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


private def mem : List ℕ :=
  [2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 24, 28, 30, 36, 48, 60]

/-- For members: the prime factorisation of `2 ^ n - 1`. -/
private def facs : List (List ℕ) :=
  [[], [], [3], [7], [3, 5], [], [3, 3, 7], [], [3, 5, 17], [7, 73], [3, 11, 31], [23, 89], [3,
    3, 5, 7, 13], [], [3, 43, 127], [7, 31, 151], [], [], [3, 3, 3, 7, 19, 73], [], [3, 5, 5,
    11, 31, 41], [7, 7, 127, 337], [], [], [3, 3, 5, 7, 13, 17, 241], [], [], [], [3, 5, 29, 43,
    113, 127], [], [3, 3, 7, 11, 31, 151, 331], [], [], [], [], [], [3, 3, 3, 5, 7, 13, 19, 37,
    73, 109], [], [], [], [], [], [], [], [], [], [], [], [3, 3, 5, 7, 13, 17, 97, 241, 257,
    673], [], [], [], [], [], [], [], [], [], [], [], [3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151,
    331, 1321]]

/-- For non-members: a divisor of `2 ^ n - 1`, larger than 1, with no divisor in `[2, n ^ 2)`. -/
private def wit : List ℕ :=
  [0, 0, 0, 0, 0, 31, 0, 127, 0, 0, 0, 0, 0, 8191, 0, 0, 257, 131071, 0, 524287, 0, 0, 683,
    178481, 0, 1801, 2731, 262657, 0, 1103, 0, 2147483647, 65537, 599479, 43691, 122921, 0,
    616318177, 174763, 8191, 61681, 13367, 5419, 9719, 2113, 23311, 178481, 2351, 0,
    4432676798593, 4051, 11119, 2731, 6361, 87211, 3191, 15790321, 32377, 3033169, 179951, 0]

set_option maxRecDepth 1000000 in
private theorem table : ∀ n : ℕ, n < 61 → 2 ≤ n →
    if n ∈ mem then
      (facs.getD n []).prod = 2 ^ n - 1 ∧ ∀ q ∈ facs.getD n [], sieve q = true ∧ q < n ^ 2
    else 1 < wit.getD n 0 ∧ (2 ^ n - 1) % wit.getD n 0 = 0 ∧
      trial (wit.getD n 0) 2 (n ^ 2 - 2) = true := by
  decide +kernel

private theorem small_of_prod (L : List ℕ) (N B : ℕ) (hprod : L.prod = N)
    (hL : ∀ q ∈ L, sieve q = true ∧ q < B) (p : ℕ) (hp : p.Prime) (hdvd : p ∣ N) : p < B := by
  rw [← hprod] at hdvd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hp.prime).mp hdvd
  have hqp : q.Prime := (sieve_spec q).mp (hL q hq).1
  rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]
  exact (hL q hq).2

theorem bounded : OMA.R_oeis_a292364_R1.H1 := by
  intro n hn
  have hset : n ∈ ({2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 24, 28, 30, 36, 48, 60} :
      Finset ℕ) ↔ n ∈ mem := by
    simp [mem]
  rw [hset]
  by_cases h2 : 2 ≤ n
  · have ht := table n (by omega) h2
    by_cases hm : n ∈ mem
    · rw [if_pos hm] at ht
      exact ⟨fun _ => hm, fun _ => ⟨h2, small_of_prod _ _ _ ht.1 ht.2⟩⟩
    · rw [if_neg hm] at ht
      obtain ⟨h1, h3, h4⟩ := ht
      refine ⟨fun hin => ?_, fun h => absurd h hm⟩
      have hpr : (wit.getD n 0).minFac.Prime := Nat.minFac_prime (by omega)
      have hd : (wit.getD n 0).minFac ∣ wit.getD n 0 := Nat.minFac_dvd _
      have hlt := hin.2 _ hpr (hd.trans (Nat.dvd_of_mod_eq_zero h3))
      have hsq : 4 ≤ n ^ 2 := by nlinarith
      exact ((trial_spec _ _ _).mp h4 _ hpr.two_le (by omega) hd).elim
  · refine ⟨fun hin => absurd hin.1 h2, fun hm => ?_⟩
    exfalso
    have hn2 : n < 2 := by omega
    interval_cases n <;> simp [mem] at hm

end A292364Bounded

theorem OMA.solution : OMA.R_oeis_a292364_R1.H1 := A292364Bounded.bounded
