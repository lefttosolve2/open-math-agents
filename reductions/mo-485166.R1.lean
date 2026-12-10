import OMAStatements.S_mo_485166
import Mathlib

namespace OMA.R_mo_485166_R1

def H1 : Prop :=
  ∃ n : ℕ, 100000 ≤ n ∧ (Even n ∧ (∃ k : ℕ, n = k ^ 3) ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q)

def H2 : Prop :=
  ∀ M : ℕ, 100000 ≤ M → ∃ n : ℕ, M < n ∧ (Even n ∧ (∃ k : ℕ, n = k ^ 3) ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q)

theorem main : H1 → H2 → type_of% @OMA.S_mo_485166.main := by
  intro h1 h2
  change Set.Infinite _
  rw [Set.infinite_iff_exists_gt]
  intro a
  by_cases ha : a < 100000
  · obtain ⟨n, hge, hp⟩ := h1
    exact ⟨n, hp, by omega⟩
  · obtain ⟨n, hgt, hp⟩ := h2 a (by omega)
    exact ⟨n, hp, hgt⟩

end OMA.R_mo_485166_R1
