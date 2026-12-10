import OMAStatements.S_oeis_a192638
import Mathlib

namespace OMA.R_oeis_a192638_R1

def H1 : Prop :=
  ∃ n : ℕ, 1000 ≤ n ∧ ((4 * n + 3).Prime ∧ (16 * n + 15).Prime)

def H2 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → ∃ n : ℕ, M < n ∧ ((4 * n + 3).Prime ∧ (16 * n + 15).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192638.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro a
  by_cases ha : a < 1000
  · obtain ⟨n, hge, hp⟩ := h1
    exact ⟨n, hp, by omega⟩
  · obtain ⟨n, hgt, hp⟩ := h2 a (by omega)
    exact ⟨n, hp, hgt⟩

end OMA.R_oeis_a192638_R1
