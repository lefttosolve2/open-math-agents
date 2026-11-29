import OMAStatements.S_oeis_a222030
import Mathlib

/-!
Proof that the quarter-square claim of OEIS A222030 is equivalent to Oppermann's conjecture.

With n = t + 1, the quarter-squares satisfy qs (2t+1) = t(t+1), qs (2t+2) = (t+1)^2 and
qs (2t+3) = (t+1)(t+2). So the pairs of consecutive quarter-squares from m = 3 on are
exactly Oppermann's intervals (n(n-1), n^2) (m odd) and (n^2, n(n+1)) (m even), n >= 2.
-/

namespace OMA.A222030Proof

open OMA.S_oeis_a222030

theorem qs_odd (t : ℕ) : qs (2 * t + 1) = t * (t + 1) := by
  unfold qs
  have h : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
  rw [h]; generalize t * (t + 1) = X; omega

theorem qs_even (t : ℕ) : qs (2 * t + 2) = (t + 1) ^ 2 := by
  unfold qs
  have h : (2 * t + 2) ^ 2 = 4 * (t + 1) ^ 2 := by ring
  rw [h]; generalize (t + 1) ^ 2 = X; omega

end OMA.A222030Proof

open OMA.A222030Proof OMA.S_oeis_a222030 in
theorem OMA.solution : type_of% @OMA.S_oeis_a222030.main := by
  constructor
  · intro h n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    have h1 := h (2 * t + 1) (by omega)
    have h2 := h (2 * t + 2) (by omega)
    rw [qs_odd, show 2 * t + 1 + 1 = 2 * t + 2 by ring, qs_even] at h1
    rw [qs_even, show 2 * t + 2 + 1 = 2 * (t + 1) + 1 by ring, qs_odd] at h2
    simp only [Nat.add_sub_cancel]
    refine ⟨?_, ?_⟩
    · obtain ⟨p, hp, a, b⟩ := h1
      exact ⟨p, hp, by rw [mul_comm]; exact a, b⟩
    · obtain ⟨p, hp, a, b⟩ := h2
      exact ⟨p, hp, a, b⟩
  · intro h m hm
    rcases Nat.even_or_odd m with ⟨s, hs⟩ | ⟨s, hs⟩
    · -- m = 2t + 2, interval (n^2, n(n+1)) with n = t + 1
      obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      have hm' : m = 2 * t + 2 := by omega
      subst hm'
      obtain ⟨_, p, hp, a, b⟩ := h (t + 1) (by omega)
      refine ⟨p, hp, ?_, ?_⟩
      · rw [qs_even]; exact a
      · rw [show 2 * t + 2 + 1 = 2 * (t + 1) + 1 by ring, qs_odd]; exact b
    · -- m = 2t + 1 with t = s, interval (n(n-1), n^2) with n = s + 1
      subst hs
      obtain ⟨⟨p, hp, a, b⟩, _⟩ := h (s + 1) (by omega)
      refine ⟨p, hp, ?_, ?_⟩
      · rw [qs_odd]; simp only [Nat.add_sub_cancel] at a; rw [mul_comm]; exact a
      · rw [show 2 * s + 1 + 1 = 2 * s + 2 by ring, qs_even]; exact b
