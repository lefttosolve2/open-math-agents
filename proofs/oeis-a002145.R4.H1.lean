import OMAReductions.R_oeis_a002145_R4
import Mathlib

/-!
For each e from 66 to 2398 in steps of 4 a prime r with r and e - r both prime and congruent to
1 modulo 4 is tabulated; the kernel checks the primalities by trial division and the residues.
-/

namespace A002145Bounded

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


private def chk : ℕ → List ℕ → Bool
  | _, [] => true
  | e, r :: t =>
    sieve r && sieve (e - r) && decide (r ≤ e) && decide (r % 4 = 1) && decide ((e - r) % 4 = 1) &&
      chk (e + 4) t

private theorem chk_spec (e : ℕ) (l : List ℕ) (h : chk e l = true) (i : ℕ) (hi : i < l.length) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r % 4 = 1 ∧ s % 4 = 1 ∧ e + 4 * i = r + s := by
  induction l generalizing e i with
  | nil => simp at hi
  | cons r t ih =>
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hr, hs⟩, hle⟩, h1⟩, h2⟩, ht⟩ := h
    cases i with
    | zero => exact ⟨r, e - r, (sieve_spec r).mp hr, (sieve_spec _).mp hs, h1, h2, by omega⟩
    | succ j =>
      have := ih (e + 4) ht j (by simpa using hi)
      rwa [show e + 4 + 4 * j = e + 4 * (j + 1) by omega] at this

private def tbl : List ℕ := [
  5, 17, 13, 5, 29, 13, 17, 5, 37, 5, 5, 13, 5, 5, 13, 13, 17, 37, 29, 5, 37, 13, 5, 61, 5, 17, 13,
  17, 5, 73, 5, 17, 13, 5, 5, 13, 13, 17, 37, 29, 29, 37, 5, 5, 13, 5, 17, 13, 17, 5, 37, 13, 5,
  37, 5, 5, 13, 13, 5, 61, 13, 17, 37, 5, 5, 13, 13, 17, 61, 5, 29, 13, 5, 5, 13, 13, 17, 37, 5,
  29, 13, 17, 5, 61, 5, 5, 13, 5, 17, 13, 5, 29, 13, 5, 41, 13, 17, 5, 37, 5, 5, 13, 13, 17, 61,
  29, 29, 37, 37, 41, 73, 53, 5, 61, 13, 5, 73, 13, 17, 109, 5, 29, 13, 17, 5, 109, 13, 5, 37, 5,
  17, 13, 17, 5, 61, 5, 17, 13, 5, 5, 13, 13, 17, 37, 29, 5, 37, 13, 5, 61, 5, 17, 13, 5, 5, 13,
  13, 17, 37, 29, 5, 37, 5, 17, 13, 17, 29, 61, 5, 41, 13, 17, 53, 97, 5, 5, 13, 5, 5, 13, 13, 17,
  37, 29, 5, 37, 13, 5, 61, 13, 5, 61, 5, 17, 13, 17, 29, 97, 5, 5, 13, 13, 17, 109, 5, 5, 13, 13,
  17, 73, 29, 29, 37, 37, 41, 73, 53, 5, 61, 5, 5, 13, 13, 5, 109, 13, 17, 37, 37, 5, 109, 13, 17,
  61, 5, 29, 13, 5, 5, 13, 5, 17, 13, 5, 29, 13, 17, 5, 37, 13, 5, 37, 5, 17, 13, 17, 29, 61, 5, 5,
  13, 13, 5, 97, 5, 17, 13, 5, 29, 13, 17, 41, 37, 5, 53, 13, 17, 113, 61, 29, 5, 37, 13, 5, 73, 5,
  17, 13, 5, 5, 13, 13, 5, 37, 5, 17, 13, 5, 29, 13, 17, 41, 37, 29, 5, 37, 13, 5, 61, 5, 5, 13,
  13, 17, 73, 5, 29, 13, 17, 41, 97, 29, 53, 37, 41, 5, 73, 13, 5, 61, 5, 17, 13, 17, 29, 109, 29,
  5, 37, 13, 17, 109, 5, 5, 13, 13, 17, 73, 5, 29, 13, 17, 41, 97, 29, 5, 37, 5, 5, 13, 13, 17, 61,
  29, 29, 37, 37, 41, 109, 53, 53, 61, 5, 5, 13, 13, 17, 193, 29, 29, 37, 37, 41, 109, 5, 5, 13, 5,
  5, 13, 5, 17, 13, 17, 5, 37, 13, 17, 37, 5, 29, 13, 5, 41, 13, 17, 53, 37, 5, 5, 13, 13, 5, 61,
  13, 5, 37, 13, 5, 73, 5, 17, 13, 5, 29, 13, 17, 41, 37, 5, 53, 13, 5, 89, 13, 5, 89, 13, 17, 89,
  37, 29, 101, 37, 41, 113, 61, 53, 137, 61, 5, 137, 13, 5, 5, 13, 13, 5, 37, 13, 5, 37, 13, 5, 61,
  13, 17, 61, 5, 29, 13, 17, 5, 97, 13, 17, 37, 41, 5, 109, 13, 17, 61, 5, 5, 13, 13, 17, 157, 5,
  29, 13, 5, 41, 13, 17, 53, 37, 5, 89, 13, 17, 5, 61, 13, 5, 37, 5, 17, 13, 17, 29, 61, 5, 41, 13,
  17, 5, 109, 5, 5, 13, 13, 5, 73, 5, 17, 13, 17, 29, 73, 29, 41, 37, 41, 53, 73, 53, 5, 61, 5, 17,
  13, 17, 5, 109, 13, 17, 37, 41, 29, 109, 5, 5, 13, 5, 17, 13, 5, 5, 13, 13, 5, 37, 13, 17, 37,
  37, 5, 61, 5, 17, 13, 17, 5, 73, 13, 17, 37, 5, 5, 13, 5, 5]

private theorem tbl_len : tbl.length = 584 := by decide +kernel

private theorem tbl_ok : chk 66 tbl = true := by decide +kernel

end A002145Bounded

theorem OMA.solution : OMA.R_oeis_a002145_R4.H1 := by
  intro e lo hi hmod
  obtain ⟨r, s, hr, hs, h1, h2, hsum⟩ := A002145Bounded.chk_spec 66 A002145Bounded.tbl
    A002145Bounded.tbl_ok ((e - 66) / 4) (by rw [A002145Bounded.tbl_len]; omega)
  have he : e = r + s := by omega
  exact ⟨r, Finset.mem_range.mpr (by omega), s, Finset.mem_range.mpr (by omega), hr, hs, h1, h2, he⟩
