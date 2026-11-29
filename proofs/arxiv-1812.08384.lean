import OMAStatements.S_arxiv_1812_08384
import Mathlib

/-!
# arXiv 1812.08384, (3.64) and (2.40)

* Part 1 (natural-number floor division). `∑_{i ≤ 2k} ⌊(i+2)/2⌋ = (k+1)²` by induction on `k`, since
  the two new terms are `k+1` and `k+2`. For `n = 2k` this gives `4((k+1)² - k) = (2k+1)² + 3`; for
  `n = 2k+1` the sum is `(k+1)² + (k+1)` and `4((k+1)² + (k+1) - (k+1)) = (2k+2)²`.
* Part 2. Direct algebra (`ring`, and `field_simp` for the identity with `4t` in the denominator).
-/

namespace OMA.P1812

open OMA.S_arxiv_1812_08384

lemma sum_even (k : ℕ) : ∑ i ∈ Finset.range (2 * k + 1), (i + 2) / 2 = (k + 1) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, show (2 * k + 1 + 2) / 2 = k + 1 by omega,
      show (2 * k + 1 + 1 + 2) / 2 = k + 2 by omega]
    ring

lemma part1 (n : ℕ) :
    4 * ((∑ i ∈ Finset.range (n + 1), (i + 2) / 2) - (n + 1) / 2) =
      (n + 1) ^ 2 + if n % 2 = 0 then 3 else 0 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [sum_even, show (2 * k + 1) / 2 = k by omega, if_pos (by omega)]
    have e : (k + 1) ^ 2 = k ^ 2 + k + 1 + k := by ring
    rw [show (k + 1) ^ 2 - k = k ^ 2 + k + 1 by omega]
    ring
  · rw [Finset.sum_range_succ, sum_even, show (2 * k + 1 + 2) / 2 = k + 1 by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, if_neg (by omega),
      show (k + 1) ^ 2 + (k + 1) - (k + 1) = (k + 1) ^ 2 by omega]
    ring

lemma part2 (t : ℚ) (r s : ℤ) (ht : t ≠ 0) :
    j t (-r) s = j t r s - (r : ℚ) ∧
      h t (-r) s = h t r s + (r : ℚ) * (s : ℚ) ∧
      j t (-r) (-s) = -j t r s - 1 ∧
      h t (-r) (-s) = h t r s := by
  simp only [j, h, Int.cast_neg]
  refine ⟨by ring, ?_, by ring, by ring⟩
  field_simp
  ring

end OMA.P1812

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_08384.main :=
  ⟨fun n _ => OMA.P1812.part1 n, fun t r s ht => OMA.P1812.part2 t r s ht⟩
