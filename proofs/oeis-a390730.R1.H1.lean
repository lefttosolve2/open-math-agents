import OMAReductions.R_oeis_a390730_R1
import Mathlib

/-!
The even numbers 2, 4, 6, 8, 12, 16, 18, 20, 24 and 28 are practical; the kernel checks this by
searching the subsets of their divisors. For each admissible n up to 200 four halves of these
numbers (or zero) are tabulated whose squares sum to n.
-/

namespace A390730Bounded

open OMA.S_oeis_a390730

private def SV : List ℕ := [1, 2, 3, 4, 6, 8, 9, 10, 12, 14]

set_option maxRecDepth 100000 in
private theorem SV_practical :
    ∀ m ∈ SV, 0 < 2 * m ∧ ∀ t : ℕ, t ≤ 2 * m → ∃ s ⊆ (2 * m).divisors, ∑ i ∈ s, i = t := by
  decide +kernel

private theorem mem_S (m : ℕ) (h : m = 0 ∨ m ∈ SV) : m ∈ S := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (SV_practical m h)

private def good (n : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  !(decide (n % 4 = 0) || decide (n % 4 = 1) || decide (n % 6 = 2) || decide (n % 6 = 4)) ||
    (decide (w.1 = 0 ∨ w.1 ∈ SV) && decide (w.2.1 = 0 ∨ w.2.1 ∈ SV) &&
      decide (w.2.2.1 = 0 ∨ w.2.2.1 ∈ SV) && decide (w.2.2.2 = 0 ∨ w.2.2.2 ∈ SV) &&
      decide (n = w.1 ^ 2 + w.2.1 ^ 2 + w.2.2.1 ^ 2 + w.2.2.2 ^ 2))

private def chk : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, w :: t => good n w && chk (n + 1) t

private theorem chk_spec (n : ℕ) (l : List (ℕ × ℕ × ℕ × ℕ)) (h : chk n l = true) (i : ℕ)
    (hi : i < l.length) : ∃ w : ℕ × ℕ × ℕ × ℕ, good (n + i) w = true := by
  induction l generalizing n i with
  | nil => simp at hi
  | cons a t ih =>
    simp only [chk, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨a, h.1⟩
    | succ j =>
      have := ih (n + 1) h.2 j (by simpa using hi)
      rwa [show n + 1 + j = n + (j + 1) by omega] at this

private def tbl : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 1), (0, 0, 0, 0), (0, 0, 0, 2), (0, 0, 1, 2), (0, 0, 0, 0),
  (0, 0, 0, 0), (0, 0, 2, 2), (0, 0, 0, 3), (0, 0, 1, 3), (0, 0, 0, 0), (0, 2, 2, 2), (0, 0, 2, 3),
  (0, 1, 2, 3), (0, 0, 0, 0), (0, 0, 0, 4), (0, 0, 1, 4), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 2, 4),
  (0, 1, 2, 4), (0, 2, 3, 3), (0, 0, 0, 0), (0, 2, 2, 4), (0, 0, 3, 4), (0, 1, 3, 4), (0, 0, 0, 0),
  (1, 3, 3, 3), (0, 2, 3, 4), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 4, 4), (0, 1, 4, 4), (0, 3, 3, 4),
  (0, 0, 0, 0), (0, 0, 0, 6), (0, 0, 1, 6), (0, 1, 1, 6), (0, 0, 0, 0), (0, 0, 2, 6), (0, 1, 2, 6),
  (0, 0, 0, 0), (0, 0, 0, 0), (0, 2, 2, 6), (0, 0, 3, 6), (0, 1, 3, 6), (0, 0, 0, 0), (0, 4, 4, 4),
  (0, 2, 3, 6), (1, 2, 3, 6), (0, 0, 0, 0), (0, 0, 4, 6), (0, 1, 4, 6), (0, 0, 0, 0), (0, 0, 0, 0),
  (0, 2, 4, 6), (1, 2, 4, 6), (2, 3, 3, 6), (0, 0, 0, 0), (2, 2, 4, 6), (0, 3, 4, 6), (1, 3, 4, 6),
  (0, 0, 0, 0), (0, 0, 0, 8), (0, 0, 1, 8), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 2, 8), (0, 1, 2, 8),
  (1, 1, 2, 8), (0, 0, 0, 0), (0, 0, 6, 6), (0, 0, 3, 8), (0, 1, 3, 8), (0, 0, 0, 0), (0, 2, 6, 6),
  (0, 2, 3, 8), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 4, 8), (0, 0, 0, 9), (0, 0, 1, 9), (0, 0, 0, 0),
  (0, 2, 4, 8), (0, 0, 2, 9), (0, 1, 2, 9), (0, 0, 0, 0), (0, 4, 6, 6), (0, 2, 2, 9), (0, 0, 0, 0),
  (0, 0, 0, 0), (1, 1, 3, 9), (2, 2, 2, 9), (0, 2, 3, 9), (0, 0, 0, 0), (0, 4, 4, 8), (0, 0, 4, 9),
  (0, 1, 4, 9), (0, 0, 0, 0), (0, 0, 0, 10), (0, 0, 1, 10), (0, 0, 0, 0), (0, 0, 0, 0),
  (0, 0, 2, 10), (0, 1, 2, 10), (0, 3, 4, 9), (0, 0, 0, 0), (0, 2, 2, 10), (0, 0, 3, 10),
  (0, 1, 3, 10), (0, 0, 0, 0), (2, 2, 2, 10), (0, 2, 3, 10), (0, 0, 0, 0), (0, 0, 0, 0),
  (0, 0, 4, 10), (0, 0, 6, 9), (0, 1, 6, 9), (0, 0, 0, 0), (0, 2, 4, 10), (0, 2, 6, 9),
  (1, 2, 6, 9), (0, 0, 0, 0), (2, 2, 4, 10), (0, 3, 4, 10), (0, 0, 0, 0), (0, 0, 0, 0),
  (0, 0, 8, 8), (0, 1, 8, 8), (1, 1, 8, 8), (0, 0, 0, 0), (0, 2, 8, 8), (0, 4, 6, 9), (1, 4, 6, 9),
  (0, 0, 0, 0), (0, 0, 6, 10), (0, 1, 6, 10), (0, 0, 0, 0), (0, 0, 0, 0), (0, 2, 6, 10),
  (1, 2, 6, 10), (3, 4, 6, 9), (0, 0, 0, 0), (0, 0, 0, 12), (0, 0, 1, 12), (0, 1, 1, 12),
  (0, 0, 0, 0), (0, 0, 2, 12), (0, 1, 2, 12), (0, 0, 0, 0), (0, 0, 0, 0), (0, 2, 2, 12),
  (0, 0, 3, 12), (0, 1, 3, 12), (0, 0, 0, 0), (2, 2, 2, 12), (0, 2, 3, 12), (1, 2, 3, 12),
  (0, 0, 0, 0), (0, 0, 4, 12), (0, 1, 4, 12), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 8, 10),
  (0, 1, 8, 10), (0, 2, 9, 9), (0, 0, 0, 0), (0, 2, 8, 10), (0, 3, 4, 12), (1, 3, 4, 12),
  (0, 0, 0, 0), (0, 6, 6, 10), (0, 3, 8, 10), (0, 0, 0, 0), (0, 0, 0, 0), (0, 4, 4, 12),
  (1, 4, 4, 12), (0, 4, 9, 9), (0, 0, 0, 0), (0, 0, 6, 12), (0, 0, 9, 10), (0, 1, 9, 10),
  (0, 0, 0, 0), (0, 2, 6, 12), (0, 2, 9, 10), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 6, 12),
  (0, 3, 6, 12), (0, 3, 9, 10), (0, 0, 0, 0), (0, 8, 8, 8), (1, 8, 8, 8), (2, 3, 9, 10),
  (0, 0, 0, 0), (0, 0, 0, 14), (0, 0, 1, 14), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 2, 14)]

private theorem tbl_len : tbl.length = 201 := by decide +kernel

private theorem tbl_ok : chk 0 tbl = true := by decide +kernel

end A390730Bounded

open A390730Bounded OMA.S_oeis_a390730 in
theorem OMA.solution : OMA.R_oeis_a390730_R1.H1 := by
  intro n hn hc
  obtain ⟨w, hg⟩ := chk_spec 0 tbl tbl_ok n (by rw [tbl_len]; omega)
  rw [Nat.zero_add] at hg
  simp only [good, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    Bool.or_eq_false_iff, decide_eq_false_iff_not] at hg
  rcases hg with h | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, he⟩
  · omega
  · exact ⟨w.1, mem_S _ h1, w.2.1, mem_S _ h2, w.2.2.1, mem_S _ h3, w.2.2.2, mem_S _ h4, he⟩
