import OMAReductions.R_oeis_a402276_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a402276_R1.H2 := by
  intro k d p hprime hstep
  let i := Nat.count Nat.Prime (p 0)
  have hfirst : Nat.nth Nat.Prime i = p 0 := Nat.nth_count (hprime 0 (Nat.zero_le k))
  have nthMono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨i, hfirst, ?_⟩
  intro j hj
  by_contra! hgap
  -- The chain advances by at least one prime at each step, but cannot cross this gap.
  have hbounds : ∀ l ≤ k, Nat.nth Nat.Prime (i + l) ≤ p l ∧
      p l ≤ Nat.nth Nat.Prime (i + j) := by
    intro l
    induction l with
    | zero =>
      intro _
      rw [Nat.add_zero, ← hfirst]
      exact ⟨le_rfl, nthMono.monotone (Nat.le_add_right i j)⟩
    | succ l ih =>
      intro hl
      obtain ⟨hlower, hupper⟩ := ih (Nat.le_of_succ_le hl)
      obtain ⟨hadvance, hsize⟩ := hstep l (Nat.lt_of_succ_le hl)
      have hnext := hprime (l + 1) hl
      constructor
      · by_contra! hlt
        exact (not_lt_of_ge (Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) hlt hnext))
          (hlower.trans_lt hadvance)
      · exact Nat.le_nth_of_lt_nth_succ
          ((hsize.trans (Nat.add_le_add_right hupper d)).trans_lt hgap) hnext
  obtain ⟨hlower, hupper⟩ := hbounds (j + 1) (Nat.succ_le_of_lt hj)
  exact (not_le_of_gt (nthMono (Nat.lt_succ_self (i + j)))) (hlower.trans hupper)
