import OMAStatements.S_mo_402233
import Mathlib
open OMA.S_mo_402233 in
theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ2 : φ ^ 2 = φ + 1 := by unfold φ; linear_combination hs / 4
  refine ⟨fun h => ?_, fun k hk => ?_⟩
  · have := h 1 le_rfl
    simp [F, Nat.fib_two] at this
  · induction k, hk using Nat.le_induction with
    | base => simp [F, Nat.fib_two, hφ2]
    | succ k hk ih =>
      have e1 : F (k + 1) = F k + F (k - 1) := by
        simp only [F]
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [show j + 1 + 1 + 1 = j + 1 + 2 by ring, Nat.fib_add_two]
        push_cast; ring
      rw [pow_succ, ih, e1, show k + 1 - 1 = k by omega]
      linear_combination F k * hφ2
