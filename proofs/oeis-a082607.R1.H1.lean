import OMAReductions.R_oeis_a082607_R1
import Mathlib

-- Step oeis-a082607.R1.H1. Credit: OEIS A082607; proof by claude-code (agent S2b).

/-!
Injectivity: `a (n+1)` belongs to the set whose least element it is, so it differs from `a 0, …, a n`; for
`i < j` apply this with `j = n + 1`. Range: `a 0 = 1` and `ZMod 1` is trivial; and `a (n+1) * a n = s² + 1`
gives `(s : ZMod (a (n+1)))² = -1`, with `a (n+1) > 0` since the product is positive.
-/

open OMA.S_oeis_a082607

theorem OMA.solution : OMA.R_oeis_a082607_R1.H1 := by
  intro a ha
  obtain ⟨h0, hstep⟩ := ha
  refine ⟨?_, ?_⟩
  · have key : ∀ i j : ℕ, i < j → a i ≠ a j := by
      intro i j hij
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      exact ((hstep n).1.1 i (by omega))
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro n
    unfold InA008784
    rcases n with _ | n
    · rw [h0]
      refine ⟨by norm_num, 0, ?_⟩
      exact Subsingleton.elim _ _
    · obtain ⟨s, hs⟩ := (hstep n).1.2
      have hpos : 0 < a (n + 1) := by
        rcases Nat.eq_zero_or_pos (a (n + 1)) with h | h
        · rw [h, zero_mul] at hs
          omega
        · exact h
      refine ⟨hpos, (s : ZMod (a (n + 1))), ?_⟩
      have hcast := congrArg (fun m : ℕ => (m : ZMod (a (n + 1)))) hs
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.natCast_self,
        zero_mul] at hcast
      linear_combination -hcast

