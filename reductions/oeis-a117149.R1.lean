import OMAStatements.S_oeis_a117149
import Mathlib

namespace OMA.R_oeis_a117149_R1

open OMA.S_oeis_a117149

/-- The value 4 appears in A094077 only at index 5. -/
def H1 : Prop := ∀ m : ℕ, A094077 m = 4 → m = 5

/-- The trajectory of 4 never visits 5. -/
def H2 : Prop := ∀ n : ℕ, traj n ≠ 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117149.main := by
  intro h1 h2 ⟨p, hp, hper⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h := hper 0
  rw [zero_add] at h
  have h4 : A094077 (traj q) = 4 := by
    have : traj (q + 1) = A094077 (traj q) := rfl
    rw [← this, h]; rfl
  exact h2 q (h1 _ h4)

end OMA.R_oeis_a117149_R1
