import OMAStatements.S_mse_1168255
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1168255.main := by
  intro f
  refine ⟨{ carrier := {p | ∀ x, f (x + p) = f x}, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩
  · intro a b ha hb
    have ha' : ∀ x, f (x + a) = f x := ha
    have hb' : ∀ x, f (x + b) = f x := hb
    show ∀ x, f (x + (a + b)) = f x
    intro x
    rw [← add_assoc, hb', ha']
  · show ∀ x, f (x + 0) = f x
    intro x
    rw [add_zero]
  · intro a ha
    have ha' : ∀ y, f (y + a) = f y := ha
    show ∀ x, f (x + -a) = f x
    intro x
    have h1 := ha' (x + -a)
    rw [neg_add_cancel_right] at h1
    exact h1.symm
