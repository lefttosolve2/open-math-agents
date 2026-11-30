import OMAReductions.R_oeis_a334194_R1
import Mathlib

/-!
For each n from 3 to 250 the neighbouring primes are tabulated, and the kernel checks by trial
division that they are prime, that no prime lies strictly between them and n, and the product
inequality. The hypotheses force p and q to be exactly these neighbours.
-/

namespace A334194Bounded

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


private def good (n : ℕ) (w : ℕ × ℕ) : Bool :=
  sieve w.1 && decide (w.1 < n) && ((List.range n).all fun m => !(decide (w.1 < m) && sieve m)) &&
    sieve w.2 && decide (n < w.2) &&
    ((List.range w.2).all fun m => !(decide (n < m) && sieve m)) &&
    (decide (n = 7) || decide (n = 23) || decide ((n - w.1) * (w.2 - n) < n))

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
  (2, 5), (3, 5), (3, 7), (5, 7), (5, 11), (7, 11), (7, 11), (7, 11), (7, 13), (11, 13), (11, 17),
  (13, 17), (13, 17), (13, 17), (13, 19), (17, 19), (17, 23), (19, 23), (19, 23), (19, 23),
  (19, 29), (23, 29), (23, 29), (23, 29), (23, 29), (23, 29), (23, 31), (29, 31), (29, 37),
  (31, 37), (31, 37), (31, 37), (31, 37), (31, 37), (31, 41), (37, 41), (37, 41), (37, 41),
  (37, 43), (41, 43), (41, 47), (43, 47), (43, 47), (43, 47), (43, 53), (47, 53), (47, 53),
  (47, 53), (47, 53), (47, 53), (47, 59), (53, 59), (53, 59), (53, 59), (53, 59), (53, 59),
  (53, 61), (59, 61), (59, 67), (61, 67), (61, 67), (61, 67), (61, 67), (61, 67), (61, 71),
  (67, 71), (67, 71), (67, 71), (67, 73), (71, 73), (71, 79), (73, 79), (73, 79), (73, 79),
  (73, 79), (73, 79), (73, 83), (79, 83), (79, 83), (79, 83), (79, 89), (83, 89), (83, 89),
  (83, 89), (83, 89), (83, 89), (83, 97), (89, 97), (89, 97), (89, 97), (89, 97), (89, 97),
  (89, 97), (89, 97), (89, 101), (97, 101), (97, 101), (97, 101), (97, 103), (101, 103),
  (101, 107), (103, 107), (103, 107), (103, 107), (103, 109), (107, 109), (107, 113), (109, 113),
  (109, 113), (109, 113), (109, 127), (113, 127), (113, 127), (113, 127), (113, 127), (113, 127),
  (113, 127), (113, 127), (113, 127), (113, 127), (113, 127), (113, 127), (113, 127), (113, 127),
  (113, 131), (127, 131), (127, 131), (127, 131), (127, 137), (131, 137), (131, 137), (131, 137),
  (131, 137), (131, 137), (131, 139), (137, 139), (137, 149), (139, 149), (139, 149), (139, 149),
  (139, 149), (139, 149), (139, 149), (139, 149), (139, 149), (139, 149), (139, 151), (149, 151),
  (149, 157), (151, 157), (151, 157), (151, 157), (151, 157), (151, 157), (151, 163), (157, 163),
  (157, 163), (157, 163), (157, 163), (157, 163), (157, 167), (163, 167), (163, 167), (163, 167),
  (163, 173), (167, 173), (167, 173), (167, 173), (167, 173), (167, 173), (167, 179), (173, 179),
  (173, 179), (173, 179), (173, 179), (173, 179), (173, 181), (179, 181), (179, 191), (181, 191),
  (181, 191), (181, 191), (181, 191), (181, 191), (181, 191), (181, 191), (181, 191), (181, 191),
  (181, 193), (191, 193), (191, 197), (193, 197), (193, 197), (193, 197), (193, 199), (197, 199),
  (197, 211), (199, 211), (199, 211), (199, 211), (199, 211), (199, 211), (199, 211), (199, 211),
  (199, 211), (199, 211), (199, 211), (199, 211), (199, 223), (211, 223), (211, 223), (211, 223),
  (211, 223), (211, 223), (211, 223), (211, 223), (211, 223), (211, 223), (211, 223), (211, 223),
  (211, 227), (223, 227), (223, 227), (223, 227), (223, 229), (227, 229), (227, 233), (229, 233),
  (229, 233), (229, 233), (229, 239), (233, 239), (233, 239), (233, 239), (233, 239), (233, 239),
  (233, 241), (239, 241), (239, 251), (241, 251), (241, 251), (241, 251), (241, 251), (241, 251),
  (241, 251), (241, 251), (241, 251), (241, 251)]

private theorem tbl_len : tbl.length = 248 := by decide +kernel

private theorem tbl_ok : chk 3 tbl = true := by decide +kernel

end A334194Bounded

open A334194Bounded in
theorem OMA.solution : OMA.R_oeis_a334194_R1.H1 := by
  intro n hi lo h7 h23 p q hp hq hpn hnq hgapp hgapq
  obtain ⟨w, hg⟩ := chk_spec 3 tbl tbl_ok (n - 3) (by rw [tbl_len]; omega)
  rw [show 3 + (n - 3) = n by omega] at hg
  simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hg
  obtain ⟨⟨⟨⟨⟨⟨hp0, hp0n⟩, hlow⟩, hq0⟩, hnq0⟩, hhigh⟩, hfin⟩ := hg
  have hpe : p = w.1 := by
    rcases Nat.lt_trichotomy p w.1 with h | h | h
    · exact absurd ((sieve_spec _).mp hp0) (hgapp w.1 h hp0n)
    · exact h
    · rcases hlow p hpn with h' | h'
      · exact absurd h h'
      · rw [(sieve_spec p).mpr hp] at h'
        exact Bool.noConfusion h'
  have hqe : q = w.2 := by
    rcases Nat.lt_trichotomy q w.2 with h | h | h
    · rcases hhigh q h with h' | h'
      · exact absurd hnq h'
      · rw [(sieve_spec q).mpr hq] at h'
        exact Bool.noConfusion h'
    · exact h
    · exact absurd ((sieve_spec _).mp hq0) (hgapq w.2 hnq0 h)
  subst hpe hqe
  rcases hfin with (h | h) | h
  · exact absurd h h7
  · exact absurd h h23
  · exact h
