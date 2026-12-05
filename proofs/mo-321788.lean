import OMAStatements.S_mo_321788
import Mathlib

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_321788.main := by
  let d : ℕ →+ ℕ × ℕ :=
    { toFun := fun n => (n, n)
      map_zero' := by simp
      map_add' := by intro a b; simp [Nat.add_assoc] }
  let e : ℕ →+ Unit :=
    { toFun := fun _ => ()
      map_zero' := by rfl
      map_add' := by intro a b; rfl }
  refine ⟨d, e, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rfl
  · intro n
    simp [d]
  · intro n
    simp [d, e]
  · intro n
    simp [d, e]
  · rintro ⟨S, hS⟩
    have h := (hS 1).1
    simp [d] at h
