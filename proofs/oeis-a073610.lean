import OMAStatements.S_oeis_a073610
import Mathlib

/-!
# A073610 at odd arguments: `a(2k+1) = 2` if `2k - 1` is prime, else `0`

`a(n)` counts the `p < n` with `p` and `n - p` both prime. Let `n = 2k + 1` be odd.

1. If `p` and `n - p` are both prime, they have opposite parity (their sum is odd), so one of them is
   the even prime `2`: `p = 2` or `p = n - 2 = 2k - 1`.
2. Conversely `p = 2` and `p = 2k - 1` qualify exactly when `2k - 1` is prime, and they are different
   (since `2k - 1` is odd).
3. Hence the counted set is `{2, 2k - 1}` (two elements) if `2k - 1` is prime and empty otherwise.
-/

open OMA.S_oeis_a073610 in
theorem OMA.solution : type_of% @OMA.S_oeis_a073610.main := by
  intro k
  unfold a
  -- step 1: every counted p is 2 or 2k - 1
  have hsub : ∀ p, (p < 2 * k + 1 ∧ p.Prime ∧ (2 * k + 1 - p).Prime) → p = 2 ∨ p = 2 * k - 1 := by
    rintro p ⟨hp, h1, h2⟩
    rcases h1.eq_two_or_odd' with h | h
    · exact Or.inl h
    · rcases h2.eq_two_or_odd' with h' | h'
      · right; omega
      · exfalso; obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h'; omega
  split_ifs with hq
  · -- steps 2–3: the set is exactly {2, 2k - 1}
    have hk : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · interval_cases k <;> norm_num at hq
      · exact h
    have hset : (Finset.range (2 * k + 1)).filter (fun p => p.Prime ∧ (2 * k + 1 - p).Prime) =
        {2, 2 * k - 1} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, h1, h2⟩; exact hsub p ⟨hp, h1, h2⟩
      · rintro (rfl | rfl)
        · exact ⟨by omega, Nat.prime_two, by rw [show 2 * k + 1 - 2 = 2 * k - 1 by omega]; exact hq⟩
        · exact ⟨by omega, hq, by rw [show 2 * k + 1 - (2 * k - 1) = 2 by omega]; exact Nat.prime_two⟩
    rw [hset, Finset.card_pair (by omega)]
  · -- if 2k - 1 is not prime, nothing is counted
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨h1, h2⟩
    rcases hsub p ⟨Finset.mem_range.mp hp, h1, h2⟩ with rfl | rfl
    · exact hq (by rwa [show 2 * k + 1 - 2 = 2 * k - 1 by omega] at h2)
    · exact hq h1
