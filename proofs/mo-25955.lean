import OMAStatements.S_mo_25955
open Nat
open Finset

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_25955.main := by
  intro n m a b h hab
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun i => (x i : ℚ), fun j => ?_⟩
    simp only [← Int.cast_sum, hx j]
  · rintro ⟨x, hx⟩
    let p (t : ℕ) : ℚ := ∑ i ∈ range t, x i
    let q (t : ℕ) : ℤ := ⌊p t⌋
    refine ⟨fun i => q (i + 1) - q i, fun j => ?_⟩
    have hj : (a j).1 ≤ (b j).1 + 1 := le_succ_of_le (hab j)
    have hp : p ((b j).1 + 1) = p (a j).1 + (h j : ℚ) := by
      rw [← hx j]
      exact (sum_range_add_sum_Ico x hj).symm
    have hq : q ((b j).1 + 1) = q (a j).1 + h j := by
      dsimp only [q]
      rw [hp, Int.floor_add_intCast]
    rw [sum_Ico_eq_sub _ hj, sum_range_sub, sum_range_sub, hq]
    abel
