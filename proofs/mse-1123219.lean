import OMAStatements.S_mse_1123219
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1123219.main := by
  intro G _ f h
  have hff : ∀ y, f (f y) = f 1 * y := by
    intro y
    have e := h 1 y
    rwa [one_mul] at e
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := hff a
    rw [hab, hff b] at h1
    exact (mul_left_cancel h1).symm
  have h1 : f 1 = 1 := by
    have e := h 1 1
    rw [one_mul, mul_one] at e
    exact hinj e
  have hff' : ∀ y, f (f y) = y := by
    intro y
    rw [hff, h1, one_mul]
  refine ⟨⟨hinj, fun y => ⟨f y, hff' y⟩⟩, fun x y => ?_⟩
  calc f (x * y) = f (x * f (f y)) := by rw [hff' y]
    _ = f x * f y := h x (f y)
