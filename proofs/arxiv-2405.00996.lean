import OMAStatements.S_arxiv_2405_00996
import Mathlib

/-!
For 2 (i + 1) ≤ k the coefficient of index i + 1 equals C(k, i + 1) - C(k, i), and the
coefficient of index 0 equals 1 = C(k, 0). So the partial sums telescope: the sum up to
index n ≤ k / 2 is C(k, n). With n = k / 2 and k - k / 2 = (k + 1) / 2 this is the claim.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00996.main := by
  intro k
  have term : ∀ i, 2 * (i + 1) ≤ k →
      OMA.S_arxiv_2405_00996.satakeCoeff k (i + 1) =
        ((k.choose (i + 1) : ℕ) : ℚ) - ((k.choose i : ℕ) : ℚ) := by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * (i + 1) + m := ⟨k - 2 * (i + 1), by omega⟩
    unfold OMA.S_arxiv_2405_00996.satakeCoeff
    rw [Nat.cast_choose ℚ (by omega : i + 1 ≤ 2 * (i + 1) + m),
      Nat.cast_choose ℚ (by omega : i ≤ 2 * (i + 1) + m),
      show 2 * (i + 1) + m - (i + 1) = i + m + 1 by omega,
      show 2 * (i + 1) + m - 2 * (i + 1) = m by omega,
      show 2 * (i + 1) + m - i = (i + m + 1) + 1 by omega,
      Nat.factorial_succ (i + m + 1), Nat.factorial_succ i]
    push_cast
    field_simp
    ring
  have hs : ∀ n, n ≤ k / 2 →
      ∑ j ∈ Finset.range (n + 1), OMA.S_arxiv_2405_00996.satakeCoeff k j =
        ((k.choose n : ℕ) : ℚ) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Finset.sum_range_one]
      unfold OMA.S_arxiv_2405_00996.satakeCoeff
      rw [Nat.mul_zero, Nat.sub_zero, Nat.factorial_succ, Nat.factorial_zero,
        Nat.choose_zero_right]
      push_cast
      rw [div_eq_iff (by positivity)]
      ring
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega), term n (by omega)]
      ring
  rw [hs (k / 2) le_rfl, Nat.cast_choose ℚ (Nat.div_le_self k 2),
    show k - k / 2 = (k + 1) / 2 by omega]
  ring
