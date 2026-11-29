import OMAStatements.S_mo_431641
import Mathlib

open OMA.S_mo_431641

theorem OMA.solution : type_of% @OMA.S_mo_431641.main := by
  have hrec (B) : solves (value B) := by
    intro n k
    simp [value, walks, List.map_map, Function.comp_def, extend, add_assoc]
  constructor
  · intro A hA n
    induction n with
    | zero => intro k; simp [value, walks]
    | succ n hn =>
      intro k
      induction k with
      | zero => simp [value, walks]
      | succ k hk => rw [hA, hrec, ← hn, ← hn, ← hk]
  · intro a b c
    let B := fun n k : ℕ => if n = 0 then (if k = 0 then a else c) else b
    let C := fun n k : ℕ => B n k + if n = 2 ∧ k = 0 then 1 else 0
    refine ⟨value B, value C, hrec B, hrec C, ?_, ?_, ?_⟩
    · simp [initial, value, walks, B]
    · simp [initial, value, walks, C, B]
    · simp [value, walks, extend, C, B]
      <;> omega
