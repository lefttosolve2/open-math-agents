import OMAReductions.R_oeis_a069360_R1
import Mathlib

namespace A069Kit

def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

theorem trial_spec (n d len : ℕ) :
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

def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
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

end A069Kit

namespace A069360Bounded
open A069Kit

def ps : List ℕ :=
  [0, 2, 3, 5, 3, 3, 5, 5, 3, 5, 3, 3, 5, 5, 3, 7, 3, 7, 5, 3, 7, 5, 5, 3, 7, 3, 3, 5, 3, 3, 7,
    11, 19, 5, 5, 3, 5, 11, 3, 5, 3, 7, 5, 5, 3, 7, 3, 7, 11, 3, 3, 5, 11, 13, 5, 23, 13, 5, 3,
    3, 7, 3, 7, 11, 5, 3, 7, 5, 3, 5, 3, 3, 5, 11, 3, 7, 11, 31, 5, 3, 3, 7, 11, 19, 5, 3, 7,
    11, 3, 3, 7, 5, 19, 5, 3, 7, 5, 5, 3, 7, 3]

set_option maxRecDepth 100000 in
theorem table : ∀ n : ℕ, n < 101 → 1 ≤ n →
    (sieve (ps.getD n 0) && sieve (4 * n - ps.getD n 0) &&
      decide (ps.getD n 0 ≤ 4 * n - ps.getD n 0 ∧ ps.getD n 0 ≤ 4 * n)) = true := by
  decide +kernel

theorem core (n : ℕ) (h1 : 1 ≤ n) (h100 : n ≤ 100) :
    0 < (((Finset.range (4 * n + 1)).product (Finset.range (4 * n + 1))).filter
      (fun pq : ℕ × ℕ => pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≤ pq.2 ∧ pq.1 + pq.2 = 4 * n)).card := by
  have h := table n (by omega) h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, sieve_spec] at h
  obtain ⟨⟨hp, hq⟩, hle, hle2⟩ := h
  apply Finset.card_pos.mpr
  refine ⟨(ps.getD n 0, 4 * n - ps.getD n 0), ?_⟩
  rw [Finset.mem_filter]
  refine ⟨?_, hp, hq, hle, by omega⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

end A069360Bounded

theorem OMA.solution : OMA.R_oeis_a069360_R1.H1 :=
  fun n h1 h100 => A069360Bounded.core n h1 h100
