import OMAReductions.R_OeisA238585_conjecture_4_R2
import Mathlib

/-!
# OeisA238585.conjecture_4.R2.H1: the range 4 ≤ n ≤ 100

The first 100 primes are listed and identified with `Nat.nth Nat.Prime` (trial-division `ptest`,
no prime strictly between consecutive entries, prime counting by induction; pattern of
prefiled/oeis-a036261.R1.H1.lean). A witness table gives for each `n` a prime `p < n` with
`prime(p) + prime(n) + 1` prime, all checked by `decide +kernel`.
-/

namespace OMA.A238585H1

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

def cr (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => cr a d + if ptest (a+d) then 1 else 0

lemma count_eq (a d : ℕ) : Nat.count Nat.Prime (a+d) = Nat.count Nat.Prime a + cr a d := by
  induction d with
  | zero => simp [cr]
  | succ d ih =>
    rw [← add_assoc, Nat.count_succ, ih, cr, add_assoc]
    congr 2
    by_cases h : Nat.Prime (a+d)
    · simp [h, (ptest_iff _).mpr h]
    · have : ptest (a+d) = false := by
        cases e : ptest (a+d)
        · rfl
        · exact absurd ((ptest_iff _).mp e) h
      simp [h, this]


def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chain : ∀ k, k < 99 → ptest (P.getD k 0) = true ∧ P.getD k 0 < P.getD (k + 1) 0 ∧
    cr (P.getD k 0 + 1) (P.getD (k + 1) 0 - P.getD k 0 - 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma last : ptest (P.getD 99 0) = true ∧ P.getD 0 0 = 2 ∧ cr 0 2 = 0 := by decide +kernel

lemma cnt : ∀ k, k < 100 → Nat.count Nat.Prime (P.getD k 0) = k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [last.2.1]
    have := count_eq 0 2
    rw [zero_add, Nat.count_zero, zero_add, last.2.2] at this
    exact this
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := chain k (by omega)
    have hp := (ptest_iff _).mp h1
    have e : P.getD (k + 1) 0 = (P.getD k 0 + 1) + (P.getD (k + 1) 0 - P.getD k 0 - 1) := by omega
    rw [e, count_eq, h3, add_zero, Nat.count_succ, ih (by omega), if_pos hp]

lemma isP (k : ℕ) (hk : k < 100) : (P.getD k 0).Prime := by
  rcases Nat.lt_or_ge k 99 with h | h
  · exact (ptest_iff _).mp (chain k h).1
  · rw [show k = 99 by omega]
    exact (ptest_iff _).mp last.1

lemma nthP (k : ℕ) (hk : k < 100) : Nat.nth Nat.Prime k = P.getD k 0 := by
  have h3 := Nat.nth_count (isP k hk)
  rwa [cnt k hk] at h3

def W : List ℕ := [0, 0, 0, 0, 2, 3, 2, 3, 2, 3, 5, 3, 2, 3, 2, 3, 3, 5, 3, 2, 5, 3, 2, 3, 5, 2, 3, 2, 3, 2, 7, 2, 3, 5, 5, 7, 3, 3, 2, 3, 3, 5, 5, 3, 2, 11, 5, 5, 2, 3, 2, 3, 5, 13, 3, 3, 3, 5, 3, 2, 5, 23, 7, 2, 3, 2, 11, 3, 5, 3, 2, 3, 13, 3, 3, 2, 3, 5, 2, 7, 5, 5, 5, 5, 3, 2, 3, 5, 2, 3, 2, 5, 5, 2, 5, 2, 3, 5, 13, 7, 3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma wit : ∀ n, n < 101 → 4 ≤ n → (decide (W.getD n 0 < n) && decide (1 ≤ W.getD n 0) &&
    ptest (W.getD n 0) && ptest (P.getD (W.getD n 0 - 1) 0 + P.getD (n - 1) 0 + 1)) = true := by
  decide +kernel

end OMA.A238585H1

open OMA.A238585H1 in
theorem OMA.solution : OMA.R_OeisA238585_conjecture_4_R2.H1 := by
  intro n hn4 hn
  have h := wit n (by omega) hn4
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlt, h1⟩, hp⟩, hq⟩ := h
  refine ⟨W.getD n 0, hlt, (ptest_iff _).mp hp, ?_⟩
  rw [nthP _ (by omega), nthP _ (by omega)]
  exact (ptest_iff _).mp hq
