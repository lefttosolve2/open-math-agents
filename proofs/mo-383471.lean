import OMAStatements.S_mo_383471
import Mathlib

-- Credit: @menelikbaye-digitalmethod

theorem OMA.solution : type_of% @OMA.S_mo_383471.main := by
  intro M _ s a
  let f : ℕ → M := fun n => s^[n] a
  refine ⟨FreeMonoid.lift f, ⟨rfl, fun n => Function.iterate_succ_apply' s n a⟩, ?_⟩
  rintro h ⟨zero, succ⟩
  apply FreeMonoid.hom_eq
  intro n
  change h (FreeMonoid.of n) = s^[n] a
  induction n with
  | zero => exact zero
  | succ n ih => rw [succ, ih, Function.iterate_succ_apply']
