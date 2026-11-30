import OMAStatements.S_mo_371030
import Mathlib

-- Case analysis on `ℕ∞`; `∞ = S z + a` with `z = ∞`.

open OMA.S_mo_371030 in
theorem OMA.solution : type_of% @OMA.S_mo_371030.main := by
  refine ⟨⟨fun x => ?_, fun x y h => ?_, fun x => ?_, fun x => add_zero x,
    fun x y => ?_, fun x => mul_zero x, fun x y => ?_⟩, fun a => ⟨⊤, ?_⟩⟩
  · unfold S; simp
  · unfold S at h
    exact (ENat.add_left_injective_of_ne_top ENat.one_ne_top) h
  · induction x using ENat.recTopCoe with
    | top => exact Or.inr ⟨⊤, by simp [S]⟩
    | coe n =>
      cases n with
      | zero => exact Or.inl rfl
      | succ n => exact Or.inr ⟨n, by simp [S]⟩
  · unfold S; ring
  · unfold S; ring
  · unfold S; simp
