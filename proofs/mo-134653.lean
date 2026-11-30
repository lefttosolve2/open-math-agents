import OMAStatements.S_mo_134653
import Mathlib

-- Induct on `k ≥ 1` with the pair `u (2k) = u k ^ 2 - u (k-1) ^ 2` and
-- `u (2k+1) = u k * (u (k+1) - u (k-1))` (the Chebyshev addition formula for `m = n`).

theorem OMA.solution : type_of% @OMA.S_mo_134653.main := by
  intro R _ x u h0 h1 hr
  have key : ∀ j : ℕ, u (2 * (j + 1)) = u (j + 1) ^ 2 - u j ^ 2 ∧
      u (2 * (j + 1) + 1) = u (j + 1) * (u (j + 2) - u j) := by
    intro j
    induction j with
    | zero =>
      have e2 := hr 0
      have e3 := hr 1
      simp only [zero_add] at e2 e3 ⊢
      rw [h0, h1] at e2
      rw [h1] at e3
      refine ⟨?_, ?_⟩
      · rw [show 2 * 1 = 0 + 2 from rfl, e2, h0, h1]; ring
      · rw [show 2 * 1 + 1 = 1 + 2 from rfl, e3, e2, h1, h0]; ring
    | succ j ih =>
      obtain ⟨A, B⟩ := ih
      have r1 := hr j
      have r2 := hr (j + 1)
      have s1 := hr (2 * (j + 1))
      have s2 := hr (2 * (j + 1) + 1)
      have q1 : j + 1 + 1 = j + 2 := rfl
      have q2 : j + 1 + 2 = j + 3 := rfl
      rw [q2, q1] at r2
      rw [show 2 * (j + 1) + 2 = 2 * (j + 1 + 1) by ring] at s1
      rw [show 2 * (j + 1) + 1 + 1 = 2 * (j + 1 + 1) by ring,
        show 2 * (j + 1) + 1 + 2 = 2 * (j + 1 + 1) + 1 by ring] at s2
      have hA : u (2 * (j + 1 + 1)) = u (j + 1 + 1) ^ 2 - u (j + 1) ^ 2 := by
        rw [s1, A, B]
        linear_combination (-(u (j + 2) - u j)) * r1
      refine ⟨hA, ?_⟩
      rw [s2, hA, B, q2, q1]
      linear_combination (-(u (j + 2))) * r2 + u (j + 1) * r1
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [(key j).1, Nat.add_sub_cancel]
