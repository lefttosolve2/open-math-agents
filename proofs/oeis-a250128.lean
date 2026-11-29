import OMAStatements.S_oeis_a250128
import Mathlib

open OMA.S_oeis_a250128

theorem OMA.solution : type_of% @OMA.S_oeis_a250128.main := by
  have aS : ∀ m, a (m + 2) = firstRow (m + 2) + 3 * weightedRows (history m) := fun m => rfl
  have hW : ∀ m, weightedRows (history (m + 1)) = a (m + 1) + 3 * geometricSum (history m) :=
    fun m => rfl
  have hG : ∀ m, geometricSum (history (m + 1)) = a (m + 1) + 2 * geometricSum (history m) :=
    fun m => rfl
  have K : ∀ m, 3 * geometricSum (history m) = 2 * weightedRows (history m) + a m := by
    intro m
    cases m with
    | zero => rfl
    | succ k => rw [hG, hW]; omega
  intro n
  have e1 : a (n + 3) = firstRow (n + 3) + 3 * weightedRows (history (n + 1)) := aS (n + 1)
  have e2 : a (n + 2) = firstRow (n + 2) + 3 * weightedRows (history n) := aS n
  have hF : firstRow (n + 3) = 2 * firstRow (n + 2) := rfl
  have h1 := hW n
  have h2 := K n
  omega
