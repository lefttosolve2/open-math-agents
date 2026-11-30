import OMAReductions.R_oeis_a027697_R2
import Mathlib

/-!
The binary weight is replaced by a structurally recursive digit sum and primality by trial
division, which turns both predicates into Boolean functions. Each tabulated entry is then
identified through the count of earlier members, and the thirty comparisons are numeric.
-/

namespace A027697Bounded

open OMA.S_oeis_a027697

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

/-- Binary digit sum with fuel. -/
private def pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, k => k % 2 + pc f (k / 2)

private theorem s2_step (k : ℕ) (hk : 0 < k) : s2 k = k % 2 + s2 (k / 2) := by
  unfold s2
  rw [Nat.digits_def' (by norm_num) hk, List.filter_cons]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · simp [h]
  · simp [h]; omega

private theorem s2_eq : ∀ f k : ℕ, k ≤ f → s2 k = pc f k
  | 0, k, h => by
    obtain rfl : k = 0 := by omega
    simp [s2, pc]
  | f + 1, k, h => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have := s2_eq f 0 (Nat.zero_le _)
      simpa [pc] using this
    · rw [s2_step k hk, pc, s2_eq f (k / 2) (by omega)]

private def qo (p : ℕ) : Bool := sieve p && decide (pc p p % 2 = 1)

private def qe (p : ℕ) : Bool := sieve p && decide (pc p p % 2 = 0)

private theorem odd_pred : (fun p : ℕ => p.Prime ∧ Odd (s2 p)) = fun p => qo p = true := by
  funext p
  simp only [qo, Bool.and_eq_true, decide_eq_true_eq, sieve_spec, Nat.odd_iff,
    s2_eq p p le_rfl]

private theorem even_pred : (fun p : ℕ => p.Prime ∧ Even (s2 p)) = fun p => qe p = true := by
  funext p
  simp only [qe, Bool.and_eq_true, decide_eq_true_eq, sieve_spec, Nat.even_iff,
    s2_eq p p le_rfl]

end A027697Bounded

open A027697Bounded OMA.S_oeis_a027697 in
theorem OMA.solution : OMA.R_oeis_a027697_R2.H1 := by
  intro n hn h1 h2
  have ho : ∀ m v : ℕ, qo v = true → Nat.count (fun p => qo p = true) v = m - 1 →
      odious m = v := by
    intro m v hv hc
    unfold odious
    rw [odd_pred, ← hc]
    exact Nat.nth_count hv
  have he : ∀ m v : ℕ, qe v = true → Nat.count (fun p => qe p = true) v = m - 1 →
      evil m = v := by
    intro m v hv hc
    unfold evil
    rw [even_pred, ← hc]
    exact Nat.nth_count hv
  rcases (by omega : n = 1 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ho 1 2 (by decide +kernel) (by decide +kernel),
      he 1 3 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 3 11 (by decide +kernel) (by decide +kernel),
      he 3 17 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 4 13 (by decide +kernel) (by decide +kernel),
      he 4 23 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 5 19 (by decide +kernel) (by decide +kernel),
      he 5 29 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 6 31 (by decide +kernel) (by decide +kernel),
      he 6 43 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 7 37 (by decide +kernel) (by decide +kernel),
      he 7 53 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 8 41 (by decide +kernel) (by decide +kernel),
      he 8 71 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 9 47 (by decide +kernel) (by decide +kernel),
      he 9 83 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 10 59 (by decide +kernel) (by decide +kernel),
      he 10 89 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 11 61 (by decide +kernel) (by decide +kernel),
      he 11 101 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 12 67 (by decide +kernel) (by decide +kernel),
      he 12 113 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 13 73 (by decide +kernel) (by decide +kernel),
      he 13 139 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 14 79 (by decide +kernel) (by decide +kernel),
      he 14 149 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 15 97 (by decide +kernel) (by decide +kernel),
      he 15 163 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 16 103 (by decide +kernel) (by decide +kernel),
      he 16 197 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 17 107 (by decide +kernel) (by decide +kernel),
      he 17 257 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 18 109 (by decide +kernel) (by decide +kernel),
      he 18 263 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 19 127 (by decide +kernel) (by decide +kernel),
      he 19 269 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 20 131 (by decide +kernel) (by decide +kernel),
      he 20 277 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 21 137 (by decide +kernel) (by decide +kernel),
      he 21 281 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 22 151 (by decide +kernel) (by decide +kernel),
      he 22 293 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 23 157 (by decide +kernel) (by decide +kernel),
      he 23 311 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 24 167 (by decide +kernel) (by decide +kernel),
      he 24 317 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 25 173 (by decide +kernel) (by decide +kernel),
      he 25 337 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 26 179 (by decide +kernel) (by decide +kernel),
      he 26 347 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 27 181 (by decide +kernel) (by decide +kernel),
      he 27 349 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 28 191 (by decide +kernel) (by decide +kernel),
      he 28 353 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 29 193 (by decide +kernel) (by decide +kernel),
      he 29 359 (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [ho 30 199 (by decide +kernel) (by decide +kernel),
      he 30 373 (by decide +kernel) (by decide +kernel)]
    norm_num
