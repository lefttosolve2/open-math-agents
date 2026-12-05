import OMAStatements.S_arxiv_2411_12652
import Mathlib

/-!
The sum of the excesses is `3 Σ genus + 2 Σ numbered - 2 Σ omega = 3 (g - 1) + 2 n - 22`.
For one component the excess is `3 loops + 3 epsilon + omega + 2 numbered - 3`. It is
nonnegative when `loops ≥ 1` or `epsilon ≥ 1`. When both vanish, `omega + numbered ≥ 2`, and
either `numbered ≥ 1` (then `omega ≥ 1`), or `numbered = 0` and `omega ≥ 3` since `omega ≠ 2`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_12652.main := by
  intro ι s C g n hg hn hω
  constructor
  · have e : ∑ i ∈ s, (C i).excess = 3 * ∑ i ∈ s, (C i).genus +
        2 * ∑ i ∈ s, ((C i).numbered : ℤ) - 2 * ∑ i ∈ s, ((C i).omega : ℤ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      rfl
    rw [e]
    linarith
  · intro i _
    have h1 := (C i).attached
    have h2 := (C i).treeLegs
    have h3 := (C i).noOmegaEdge
    show 0 ≤ 3 * (((C i).loops : ℤ) + (C i).epsilon + (C i).omega - 1) +
      2 * ((C i).numbered : ℤ) - 2 * ((C i).omega : ℤ)
    rcases Nat.eq_zero_or_pos (C i).loops with hl | hl
    · have h2' := h2 hl
      rcases Nat.eq_zero_or_pos (C i).epsilon with he | he
      · rcases Nat.eq_zero_or_pos (C i).numbered with hn0 | hn0
        · have h3' := h3 hl he hn0
          omega
        · omega
      · omega
    · omega
