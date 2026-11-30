import OMAReductions.R_oeis_a113604_R1
import Mathlib

/-!
The digit sum is replaced by a structurally recursive version, so the map becomes computable in
the kernel. For every n up to 200 that is not a multiple of 3 a number of iterations is tabulated
after which the orbit hits a prime, certified by trial division.
-/

namespace A113604Bounded

open OMA.S_oeis_a113604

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


/-- Decimal digit sum with fuel. -/
private def ds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, k => k % 10 + ds t (k / 10)

private theorem ds_eq : ∀ t k : ℕ, k ≤ t → (Nat.digits 10 k).sum = ds t k
  | 0, k, h => by
    obtain rfl : k = 0 := by omega
    simp [ds]
  | t + 1, k, h => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have := ds_eq t 0 (Nat.zero_le _)
      simpa [ds] using this
    · rw [Nat.digits_def' (by norm_num) hk, List.sum_cons, ds, ds_eq t (k / 10) (by omega)]

private def g (k : ℕ) : ℕ := k + ds k k

private theorem f_eq : f = g := by
  funext k
  rw [f, g, ds_eq k k le_rfl]

private def good (n k : ℕ) : Bool := decide (n % 3 = 0) || sieve (g^[k] n)

private def chk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: t => good n k && chk (n + 1) t

private theorem chk_spec (n : ℕ) (l : List ℕ) (h : chk n l = true) (i : ℕ)
    (hi : i < l.length) : ∃ k : ℕ, good (n + i) k = true := by
  induction l generalizing n i with
  | nil => simp at hi
  | cons a t ih =>
    simp only [chk, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨a, h.1⟩
    | succ j =>
      have := ih (n + 1) h.2 j (by simpa using hi)
      rwa [show n + 1 + j = n + (j + 1) by omega] at this

private def tbl : List ℕ := [0, 1, 0, 0, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 3, 0, 0, 2, 2, 0, 7, 0, 0, 0, 1, 0, 1, 1, 0, 0, 6, 0, 3, 0, 0, 0, 2, 0, 2, 0, 0, 5, 4, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 0, 4, 0, 6, 2, 0, 0, 3, 0, 3, 0, 0, 0, 5, 0, 1, 2, 0, 0, 3, 0, 2, 0, 0, 4, 2, 0, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0, 3, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 3, 0, 0, 2, 2, 0, 2, 4, 0, 7, 1, 0, 1, 6, 0, 0, 1, 0, 3, 0, 0, 5, 2, 0, 2, 0, 0, 0, 4, 0, 1, 1, 0, 3, 1, 0, 4, 0, 0, 0, 2, 0, 7, 2, 0, 0, 3, 0, 1, 3, 0, 0, 6, 0, 1, 0, 0, 2, 5, 0, 2, 0, 0, 5, 14, 0, 4, 0, 0, 0, 1, 0, 1, 1, 0, 4, 4, 0, 13, 0, 0, 0, 3, 0, 3, 0, 0, 0, 12]

private theorem tbl_len : tbl.length = 201 := by decide +kernel

private theorem tbl_ok : chk 0 tbl = true := by decide +kernel

end A113604Bounded

open A113604Bounded OMA.S_oeis_a113604 in
theorem OMA.solution : OMA.R_oeis_a113604_R1.H1 := by
  intro n hi lo hv
  obtain ⟨k, hg⟩ := chk_spec 0 tbl tbl_ok n (by rw [tbl_len]; omega)
  rw [Nat.zero_add] at hg
  simp only [good, Bool.or_eq_true, decide_eq_true_eq, sieve_spec] at hg
  rcases hg with h | h
  · exact Nat.dvd_of_mod_eq_zero h
  · exact absurd (f_eq ▸ h) (hv k)
