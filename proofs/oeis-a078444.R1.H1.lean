import OMAReductions.R_oeis_a078444_R1
import Mathlib

/-!
The first 52 primes are listed and matched against a trial-division walk through the integers.
For consecutive primes p < q of index at most 51 the kernel checks the exact integer inequality
(p + q) ^ 2 + 4 < 4 p q + 4 (p + q), which is the squared form of the real statement.
-/

namespace A078444Bounded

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


private def walk : ℕ → ℕ → List ℕ → Bool
  | 0, _, l => l.isEmpty
  | fuel + 1, n, l =>
    if sieve n then
      match l with
      | [] => true
      | p :: t => p == n && walk fuel (n + 1) t
    else walk fuel (n + 1) l

private theorem walk_spec (fuel n : ℕ) (l : List ℕ) (h : walk fuel n l = true) (j : ℕ)
    (hj : j < l.length) : Nat.nth Nat.Prime (Nat.count Nat.Prime n + j) = l.getD j 0 := by
  induction fuel generalizing n l j with
  | zero =>
    simp only [walk, List.isEmpty_iff] at h
    subst h
    simp at hj
  | succ fuel ih =>
    unfold walk at h
    by_cases hs : sieve n = true
    · rw [if_pos hs] at h
      have hp : n.Prime := (sieve_spec n).mp hs
      cases l with
      | nil => simp at hj
      | cons p t =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, ht⟩ := h
        cases j with
        | zero => simpa using Nat.nth_count hp
        | succ i =>
          have := ih (p + 1) t ht i (by simpa using hj)
          rw [Nat.count_succ, if_pos hp] at this
          rw [show Nat.count Nat.Prime p + (i + 1) = Nat.count Nat.Prime p + 1 + i by omega, this]
          simp
    · rw [if_neg hs] at h
      have hp : ¬ n.Prime := fun hp => hs ((sieve_spec n).mpr hp)
      have := ih (n + 1) l h j hj
      rwa [Nat.count_succ, if_neg hp, Nat.add_zero] at this

private def plist : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
  103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239]

private theorem plist_len : plist.length = 52 := by decide +kernel

private theorem plist_walk : walk 240 0 plist = true := by decide +kernel

private theorem nthp (j : ℕ) (hj : j < 52) : Nat.nth Nat.Prime j = plist.getD j 0 := by
  have := walk_spec _ 0 plist plist_walk j (by rw [plist_len]; exact hj)
  rwa [Nat.count_zero, Nat.zero_add] at this

private theorem int_fact : ∀ n : ℕ, n < 51 →
    2 ≤ plist.getD n 0 ∧ 2 ≤ plist.getD (n + 1) 0 ∧
      (plist.getD n 0 + plist.getD (n + 1) 0) ^ 2 + 4 <
        4 * plist.getD n 0 * plist.getD (n + 1) 0 + 4 * (plist.getD n 0 + plist.getD (n + 1) 0) := by
  decide +kernel

private theorem real_fact (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : (p + q) ^ 2 + 4 < 4 * p * q + 4 * (p + q)) :
    Real.sqrt ((p : ℝ) * (q : ℝ)) > ((p : ℝ) + (q : ℝ)) / 2 - 1 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h' : ((p : ℝ) + q) ^ 2 + 4 < 4 * p * q + 4 * (p + q) := by exact_mod_cast h
  rw [gt_iff_lt, Real.lt_sqrt (by linarith)]
  nlinarith

end A078444Bounded

theorem OMA.solution : OMA.R_oeis_a078444_R1.H1 := by
  intro n lo hi
  obtain ⟨h1, h2, h3⟩ := A078444Bounded.int_fact n (by omega)
  rw [A078444Bounded.nthp n (by omega), A078444Bounded.nthp (n + 1) (by omega)]
  exact A078444Bounded.real_fact _ _ h1 h2 h3
