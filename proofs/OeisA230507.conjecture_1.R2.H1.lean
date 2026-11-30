import OMAReductions.R_OeisA230507_conjecture_1_R2
import Mathlib

/-!
A short list of numbers m with 2 m + 1 and 2 m ^ 3 + 1 both prime is certified by trial
division. For each n from 3 to 200 a pair (x, y) is tabulated with x ≤ y ≤ n - x - y and all
three parts in that list, so the corresponding summand of the count equals 1.
-/

namespace A230507Bounded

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


/-- Numbers `m` with `2 m + 1` and `2 m ^ 3 + 1` both prime. -/
private def G : List ℕ := [1, 2, 5, 6, 9, 11, 20, 21, 26, 29, 30, 35, 44, 86, 95, 96, 99, 111, 120, 134]

private theorem G_ok : G.all (fun m => sieve (2 * m + 1) && sieve (2 * m ^ 3 + 1)) = true := by
  decide +kernel

private theorem G_spec (m : ℕ) (h : m ∈ G) : (2 * m + 1).Prime ∧ (2 * m ^ 3 + 1).Prime := by
  have := List.all_eq_true.mp G_ok m h
  simp only [Bool.and_eq_true] at this
  exact ⟨(sieve_spec _).mp this.1, (sieve_spec _).mp this.2⟩

private def good (n x y : ℕ) : Bool :=
  decide (1 ≤ x) && decide (x ≤ n / 3) && decide (x ≤ y) && decide (y ≤ (n - x) / 2) &&
    decide (x ∈ G) && decide (y ∈ G) && decide (n - x - y ∈ G)

private def chk : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (x, y) :: t => good n x y && chk (n + 1) t

private theorem chk_spec (n : ℕ) (l : List (ℕ × ℕ)) (h : chk n l = true) (i : ℕ)
    (hi : i < l.length) : ∃ x y : ℕ, good (n + i) x y = true := by
  induction l generalizing n i with
  | nil => simp at hi
  | cons a t ih =>
    obtain ⟨x, y⟩ := a
    simp only [chk, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, y, h.1⟩
    | succ j =>
      have := ih (n + 1) h.2 j (by simpa using hi)
      rwa [show n + 1 + j = n + (j + 1) by omega] at this

private def tbl : List (ℕ × ℕ) := [
  (1, 1), (1, 1), (1, 2), (2, 2), (1, 1), (1, 2), (2, 2), (2, 2), (1, 5), (2, 5), (1, 6), (2, 6),
  (5, 5), (5, 5), (5, 6), (6, 6), (1, 9), (2, 9), (6, 6), (2, 9), (5, 9), (6, 9), (5, 9), (6, 9),
  (9, 9), (6, 11), (9, 9), (1, 9), (9, 11), (1, 11), (11, 11), (5, 9), (6, 9), (5, 11), (6, 11),
  (9, 9), (9, 9), (9, 11), (1, 20), (2, 20), (1, 21), (2, 21), (5, 20), (6, 20), (5, 21), (6, 21),
  (9, 20), (9, 20), (11, 20), (11, 20), (11, 21), (2, 26), (9, 20), (9, 21), (5, 26), (6, 26),
  (1, 29), (20, 20), (20, 20), (20, 21), (21, 21), (6, 29), (5, 30), (20, 20), (20, 21), (21, 21),
  (11, 29), (20, 21), (21, 21), (20, 26), (21, 26), (9, 30), (20, 26), (21, 26), (21, 26),
  (26, 26), (21, 29), (20, 30), (26, 26), (26, 26), (9, 30), (26, 29), (26, 29), (26, 30),
  (29, 29), (29, 29), (29, 30), (30, 30), (21, 35), (1, 5), (29, 29), (29, 30), (30, 30), (26, 35),
  (9, 44), (1, 11), (29, 35), (30, 35), (6, 9), (29, 29), (29, 30), (30, 30), (35, 35), (9, 11),
  (1, 20), (20, 44), (21, 44), (6, 9), (5, 20), (5, 21), (1, 26), (26, 44), (9, 20), (1, 29),
  (29, 44), (30, 44), (2, 21), (5, 29), (5, 30), (1, 35), (35, 44), (9, 29), (9, 30), (5, 35),
  (6, 35), (21, 21), (5, 29), (9, 35), (1, 44), (44, 44), (21, 26), (9, 30), (5, 44), (6, 44),
  (21, 30), (26, 26), (9, 44), (1, 44), (11, 44), (21, 35), (21, 26), (29, 29), (29, 30), (30, 30),
  (26, 35), (9, 44), (9, 44), (20, 44), (21, 44), (21, 35), (29, 29), (29, 30), (30, 30), (26, 44),
  (26, 35), (29, 30), (29, 44), (30, 44), (21, 44), (21, 30), (20, 44), (21, 44), (35, 44),
  (26, 44), (21, 35), (29, 44), (30, 44), (30, 44), (30, 30), (29, 44), (1, 86), (2, 86), (35, 44),
  (21, 44), (5, 86), (6, 86), (29, 30), (30, 30), (9, 86), (1, 86), (11, 86), (2, 86), (30, 44),
  (5, 86), (6, 86), (6, 86), (11, 44), (9, 86), (1, 95), (20, 86), (21, 86), (2, 96), (5, 95),
  (6, 95), (5, 96), (26, 86), (9, 95), (9, 95)]

private theorem tbl_len : tbl.length = 198 := by decide +kernel

private theorem tbl_ok : chk 3 tbl = true := by decide +kernel

end A230507Bounded

theorem OMA.solution : OMA.R_OeisA230507_conjecture_1_R2.H1 := by
  intro n lo hi
  obtain ⟨x, y, hg⟩ := A230507Bounded.chk_spec 3 A230507Bounded.tbl A230507Bounded.tbl_ok (n - 3)
    (by rw [A230507Bounded.tbl_len]; omega)
  rw [show 3 + (n - 3) = n by omega] at hg
  simp only [A230507Bounded.good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hx⟩, hy⟩, hz⟩ := hg
  obtain ⟨px1, px2⟩ := A230507Bounded.G_spec x hx
  obtain ⟨py1, py2⟩ := A230507Bounded.G_spec y hy
  obtain ⟨pz1, pz2⟩ := A230507Bounded.G_spec _ hz
  unfold OeisA230507.a
  apply Finset.sum_pos'
  · intro i _
    exact Nat.zero_le _
  · refine ⟨x, Finset.mem_Icc.mpr ⟨h1, h2⟩, ?_⟩
    apply Finset.sum_pos'
    · intro i _
      exact Nat.zero_le _
    · refine ⟨y, Finset.mem_Icc.mpr ⟨h3, h4⟩, ?_⟩
      dsimp only
      rw [if_pos ⟨px1, px2, py1, py2, pz1, pz2⟩]
      exact Nat.one_pos
