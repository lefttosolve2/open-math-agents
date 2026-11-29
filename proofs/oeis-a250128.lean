import OMAStatements.S_oeis_a250128
import Mathlib

open OMA.S_oeis_a250128

theorem OMA.a250128_h (n : ℕ) :
    history (n + 1) = (firstRow (n + 1) + 3 * weightedRows (history n).tail) :: history n := rfl

theorem OMA.a250128_a (n : ℕ) : a (n + 2) = firstRow (n + 2) + 3 * weightedRows (history n) := by
  show (history (n + 2)).headD 0 = _
  rw [OMA.a250128_h (n + 1), OMA.a250128_h n]
  rfl

theorem OMA.a250128_w (n : ℕ) :
    weightedRows (history (n + 1)) = a (n + 1) + 3 * geometricSum (history n) := by
  show _ = (history (n + 1)).headD 0 + _
  rw [OMA.a250128_h n]
  rfl

theorem OMA.a250128_g (n : ℕ) :
    geometricSum (history (n + 1)) = a (n + 1) + 2 * geometricSum (history n) := by
  show _ = (history (n + 1)).headD 0 + _
  rw [OMA.a250128_h n]
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a250128.main := by
  intro n
  cases n with
  | zero => decide
  | succ m =>
    show a (m + 4) = 2 * a (m + 3) + 3 * a (m + 2) + 3 * a (m + 1)
    have e4 : a (m + 4) = firstRow (m + 4) + 3 * weightedRows (history (m + 2)) :=
      OMA.a250128_a (m + 2)
    have e3 : a (m + 3) = firstRow (m + 3) + 3 * weightedRows (history (m + 1)) :=
      OMA.a250128_a (m + 1)
    have w2 : weightedRows (history (m + 2)) = a (m + 2) + 3 * geometricSum (history (m + 1)) :=
      OMA.a250128_w (m + 1)
    have w1 : weightedRows (history (m + 1)) = a (m + 1) + 3 * geometricSum (history m) :=
      OMA.a250128_w m
    have g1 : geometricSum (history (m + 1)) = a (m + 1) + 2 * geometricSum (history m) :=
      OMA.a250128_g m
    have f : firstRow (m + 4) = 2 * firstRow (m + 3) := rfl
    omega
