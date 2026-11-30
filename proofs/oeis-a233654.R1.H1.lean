import OMAReductions.R_oeis_a233654_R1
import Mathlib

/-!
The divisor sums of a few small k are evaluated by the kernel. For each n from 2 to 300 a prime p
below 2 n and one of these k are tabulated with 2 n - p equal to the divisor sum of k; primality
is certified by trial division.
-/

namespace A233654Bounded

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


/-- Pairs `(k, s)` with `s` the divisor sum of `k`. -/
private def T : List (ℕ × ℕ) := [(1, 1), (2, 3), (4, 7), (8, 15), (9, 13), (16, 31), (18, 39), (32, 63), (49, 57), (50, 93), (64, 127), (72, 195), (289, 307)]

private theorem T_spec : ∀ x ∈ T, 0 < x.1 ∧ ∑ d ∈ x.1.divisors, d = x.2 := by
  decide +kernel

private def good (n : ℕ) (w : ℕ × ℕ) : Bool :=
  sieve w.1 && decide (w.1 < 2 * n) && decide ((w.2, 2 * n - w.1) ∈ T)

private def chk : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, w :: t => good n w && chk (n + 1) t

private theorem chk_spec (n : ℕ) (l : List (ℕ × ℕ)) (h : chk n l = true) (i : ℕ)
    (hi : i < l.length) : ∃ w : ℕ × ℕ, good (n + i) w = true := by
  induction l generalizing n i with
  | nil => simp at hi
  | cons a t ih =>
    simp only [chk, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨a, h.1⟩
    | succ j =>
      have := ih (n + 1) h.2 j (by simpa using hi)
      rwa [show n + 1 + j = n + (j + 1) by omega] at this

private def tbl : List (ℕ × ℕ) := [
  (3, 1), (5, 1), (7, 1), (7, 2), (11, 1), (13, 1), (13, 2), (17, 1), (19, 1), (19, 2), (23, 1),
  (23, 2), (13, 8), (29, 1), (31, 1), (31, 2), (29, 4), (37, 1), (37, 2), (41, 1), (43, 1),
  (43, 2), (47, 1), (47, 2), (37, 8), (53, 1), (53, 2), (43, 8), (59, 1), (61, 1), (61, 2),
  (59, 4), (67, 1), (67, 2), (71, 1), (73, 1), (73, 2), (71, 4), (79, 1), (79, 2), (83, 1),
  (83, 2), (73, 8), (89, 1), (89, 2), (79, 8), (89, 4), (97, 1), (97, 2), (101, 1), (103, 1),
  (103, 2), (107, 1), (109, 1), (109, 2), (113, 1), (113, 2), (103, 8), (113, 4), (107, 8),
  (109, 8), (113, 9), (127, 1), (127, 2), (131, 1), (131, 2), (97, 18), (137, 1), (139, 1),
  (139, 2), (137, 4), (139, 4), (109, 18), (149, 1), (151, 1), (151, 2), (149, 4), (157, 1),
  (157, 2), (149, 9), (163, 1), (163, 2), (167, 1), (167, 2), (157, 8), (173, 1), (173, 2),
  (163, 8), (179, 1), (181, 1), (181, 2), (179, 4), (181, 4), (151, 18), (191, 1), (193, 1),
  (193, 2), (197, 1), (199, 1), (199, 2), (197, 4), (199, 4), (193, 8), (197, 9), (211, 1),
  (211, 2), (89, 64), (211, 4), (181, 18), (191, 16), (223, 1), (223, 2), (227, 1), (229, 1),
  (229, 2), (233, 1), (233, 2), (223, 8), (239, 1), (241, 1), (241, 2), (239, 4), (241, 4),
  (211, 18), (251, 1), (251, 2), (241, 8), (257, 1), (257, 2), (223, 18), (263, 1), (263, 2),
  (229, 18), (269, 1), (271, 1), (271, 2), (269, 4), (277, 1), (277, 2), (281, 1), (283, 1),
  (283, 2), (281, 4), (283, 4), (277, 8), (293, 1), (293, 2), (283, 8), (293, 4), (271, 16),
  (241, 32), (293, 9), (307, 1), (307, 2), (311, 1), (313, 1), (313, 2), (317, 1), (317, 2),
  (307, 8), (317, 4), (311, 8), (313, 8), (317, 9), (331, 1), (331, 2), (29, 289), (337, 1),
  (337, 2), (311, 16), (337, 4), (331, 8), (347, 1), (349, 1), (349, 2), (353, 1), (353, 2),
  (163, 72), (359, 1), (359, 2), (349, 8), (359, 4), (367, 1), (367, 2), (359, 9), (373, 1),
  (373, 2), (347, 16), (379, 1), (379, 2), (383, 1), (383, 2), (373, 8), (389, 1), (389, 2),
  (379, 8), (389, 4), (397, 1), (397, 2), (401, 1), (401, 2), (367, 18), (401, 4), (409, 1),
  (409, 2), (401, 9), (409, 4), (379, 18), (419, 1), (421, 1), (421, 2), (419, 4), (421, 4),
  (367, 32), (431, 1), (433, 1), (433, 2), (431, 4), (439, 1), (439, 2), (443, 1), (443, 2),
  (433, 8), (449, 1), (449, 2), (439, 8), (449, 4), (457, 1), (457, 2), (461, 1), (463, 1),
  (463, 2), (467, 1), (467, 2), (457, 8), (467, 4), (461, 8), (463, 8), (479, 1), (479, 2),
  (421, 32), (479, 4), (487, 1), (487, 2), (491, 1), (491, 2), (457, 18), (491, 4), (499, 1),
  (499, 2), (503, 1), (503, 2), (313, 72), (509, 1), (509, 2), (499, 8), (509, 4), (503, 8),
  (457, 32), (521, 1), (523, 1), (523, 2), (521, 4), (523, 4), (439, 50), (521, 9), (521, 8),
  (523, 8), (509, 16), (541, 1), (541, 2), (419, 64), (547, 1), (547, 2), (521, 16), (547, 4),
  (541, 8), (557, 1), (557, 2), (547, 8), (563, 1), (563, 2), (373, 72), (569, 1), (571, 1),
  (571, 2), (569, 4), (577, 1), (577, 2), (569, 9), (577, 4), (571, 8), (587, 1), (587, 2),
  (577, 8), (593, 1), (593, 2), (541, 49), (599, 1)]

private theorem tbl_len : tbl.length = 299 := by decide +kernel

private theorem tbl_ok : chk 2 tbl = true := by decide +kernel

end A233654Bounded

open A233654Bounded in
theorem OMA.solution : OMA.R_oeis_a233654_R1.H1 := by
  intro n hn lo
  obtain ⟨w, hg⟩ := chk_spec 2 tbl tbl_ok (n - 2) (by rw [tbl_len]; omega)
  rw [show 2 + (n - 2) = n by omega] at hg
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨hp, hlt⟩, hm⟩ := hg
  obtain ⟨hk, hs⟩ := T_spec _ hm
  exact ⟨w.1, (sieve_spec _).mp hp, hlt, w.2, hk, hs.symm⟩
