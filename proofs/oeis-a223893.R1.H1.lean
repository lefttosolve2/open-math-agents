import OMAReductions.R_oeis_a223893_R1
import Mathlib

/-!
For each n from 7 to 200 a duplicate-free list of at most three primes with sum n is tabulated;
the kernel checks length, primality by trial division, distinctness and the sum.
-/

namespace A223893Bounded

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


private def good (n : ℕ) (l : List ℕ) : Bool :=
  decide (l.length ≤ 3) && l.all sieve && decide l.Nodup && (l.sum == n)

private theorem good_spec (n : ℕ) (l : List ℕ) (h : good n l = true) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hall⟩, hnd⟩, hsum⟩ := h
  refine ⟨l.toFinset, le_trans (List.toFinset_card_le l) hlen, ?_, ?_⟩
  · intro p hp
    exact (sieve_spec p).mp (hall p (List.mem_toFinset.mp hp))
  · rw [List.sum_toFinset _ hnd]
    simpa using hsum

private def chk : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | n, l :: t => good n l && chk (n + 1) t

private theorem chk_spec (n : ℕ) (L : List (List ℕ)) (h : chk n L = true) (i : ℕ)
    (hi : i < L.length) : good (n + i) (L.getD i []) = true := by
  induction L generalizing n i with
  | nil => simp at hi
  | cons a t ih =>
    simp only [chk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (n + 1) h.2 j (by simpa using hi)
      rw [show n + 1 + j = n + (j + 1) by omega] at this
      simpa using this

private def tbl : List (List ℕ) := [
  [7], [3, 5], [2, 7], [3, 7], [11], [5, 7], [13], [3, 11], [2, 13], [3, 13], [17], [5, 13], [19],
  [3, 17], [2, 19], [3, 19], [23], [5, 19], [2, 23], [3, 23], [3, 5, 19], [5, 23], [29], [7, 23],
  [31], [3, 29], [2, 31], [3, 31], [3, 13, 19], [5, 31], [37], [7, 31], [2, 37], [3, 37], [41],
  [5, 37], [43], [3, 41], [2, 43], [3, 43], [47], [5, 43], [2, 47], [3, 47], [3, 5, 43], [5, 47],
  [53], [7, 47], [2, 53], [3, 53], [3, 7, 47], [5, 53], [59], [7, 53], [61], [3, 59], [2, 61],
  [3, 61], [3, 19, 43], [5, 61], [67], [7, 61], [2, 67], [3, 67], [71], [5, 67], [73], [3, 71],
  [2, 73], [3, 73], [3, 7, 67], [5, 73], [79], [7, 73], [2, 79], [3, 79], [83], [5, 79], [2, 83],
  [3, 83], [3, 5, 79], [5, 83], [89], [7, 83], [2, 89], [3, 89], [3, 7, 83], [5, 89], [3, 13, 79],
  [7, 89], [97], [19, 79], [2, 97], [3, 97], [101], [5, 97], [103], [3, 101], [2, 103], [3, 103],
  [107], [5, 103], [109], [3, 107], [2, 109], [3, 109], [113], [5, 109], [2, 113], [3, 113],
  [3, 5, 109], [5, 113], [3, 7, 109], [7, 113], [3, 5, 113], [13, 109], [3, 7, 113], [11, 113],
  [3, 13, 109], [13, 113], [127], [19, 109], [2, 127], [3, 127], [131], [5, 127], [2, 131],
  [3, 131], [3, 5, 127], [5, 131], [137], [7, 131], [139], [3, 137], [2, 139], [3, 139],
  [3, 13, 127], [5, 139], [3, 5, 137], [7, 139], [3, 5, 139], [11, 137], [149], [11, 139], [151],
  [3, 149], [2, 151], [3, 151], [3, 13, 139], [5, 151], [157], [7, 151], [2, 157], [3, 157],
  [3, 7, 151], [5, 157], [163], [7, 157], [2, 163], [3, 163], [167], [5, 163], [2, 167], [3, 167],
  [3, 5, 163], [5, 167], [173], [7, 167], [2, 173], [3, 173], [3, 7, 167], [5, 173], [179],
  [7, 173], [181], [3, 179], [2, 181], [3, 181], [3, 19, 163], [5, 181], [3, 5, 179], [7, 181],
  [3, 5, 181], [11, 179], [191], [11, 181], [193], [3, 191], [2, 193], [3, 193], [197], [5, 193],
  [199], [3, 197]]

private theorem tbl_len : tbl.length = 194 := by decide +kernel

private theorem tbl_ok : chk 7 tbl = true := by decide +kernel

end A223893Bounded

theorem OMA.solution : OMA.R_oeis_a223893_R1.H1 := by
  intro n hi lo
  have key := A223893Bounded.chk_spec 7 A223893Bounded.tbl A223893Bounded.tbl_ok (n - 7)
    (by rw [A223893Bounded.tbl_len]; omega)
  rw [show 7 + (n - 7) = n by omega] at key
  exact A223893Bounded.good_spec n _ key
