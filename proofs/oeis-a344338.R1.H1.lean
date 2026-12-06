import OMAReductions.R_oeis_a344338_R1
import Mathlib

-- Step oeis-a344338.R1.H1

open OMA.S_oeis_a344338

/-!
With the same length `l >= 2` and `n >= 1`, the sum `a^n + ... + (a+l-1)^n` is strictly increasing in
the start `a` (term by term), so two representations of the same number with the same length start at
the same place.
-/

namespace A344338H1

theorem key (n l : ℕ) (hn : 1 ≤ n) (hl : 2 ≤ l) (b c : ℕ) (hbc : b < c) :
    ∑ i ∈ Finset.range l, (b + i) ^ n < ∑ i ∈ Finset.range l, (c + i) ^ n := by
  apply Finset.sum_lt_sum_of_nonempty
  · exact Finset.nonempty_range_iff.mpr (by omega)
  · intro i _
    exact Nat.pow_lt_pow_left (by omega) (by omega)

theorem h1 : ∀ (n N a l a' l' : ℕ), 1 ≤ n → IsRep n N a l → IsRep n N a' l' → l = l' → a = a' := by
  intro n N a l a' l' hn h h' hl
  subst hl
  obtain ⟨_, hl2, hN⟩ := h
  obtain ⟨_, _, hN'⟩ := h'
  rcases lt_trichotomy a a' with h | h | h
  · have := key n l hn hl2 a a' h
    rw [← hN, ← hN'] at this
    exact absurd this (lt_irrefl _)
  · exact h
  · have := key n l hn hl2 a' a h
    rw [← hN, ← hN'] at this
    exact absurd this (lt_irrefl _)

end A344338H1

theorem OMA.solution : OMA.R_oeis_a344338_R1.H1 := A344338H1.h1
