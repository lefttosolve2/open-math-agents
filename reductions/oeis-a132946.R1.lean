import OMAStatements.S_oeis_a132946
import Mathlib

namespace OMA.R_oeis_a132946_R1

open OMA.S_oeis_a132946

/-- A132948 is injective on positive indices. -/
def H1 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → A132948 m = A132948 n → m = n

/-- A132948(16) = 13 (prime(16) = 53). -/
def H2 : Prop := A132948 16 = 13

/-- The trajectory of 13 never reaches 16. -/
def H3 : Prop := ∀ n : ℕ, traj n ≠ 16

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a132946.main := by
  intro h1 h2 h3
  rintro ⟨p, hp, h⟩
  have h0 := h 0
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [zero_add] at h0
  change A132948 (traj q) = 13 at h0
  rcases Nat.eq_zero_or_pos (traj q) with hz | hz
  · rw [hz] at h0
    have e : A132948 1 = A132948 16 := by rw [h2]; exact h0
    exact absurd (h1 1 16 one_pos (by norm_num) e) (by norm_num)
  · exact h3 q (h1 _ _ hz (by norm_num) (h0.trans h2.symm))

end OMA.R_oeis_a132946_R1
