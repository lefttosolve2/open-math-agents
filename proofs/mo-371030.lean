import OMAStatements.S_mo_371030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371030.main := by
  refine ⟨⟨fun x => ?_, fun x y h => ?_, fun x => ?_, fun x => ?_, fun x y => ?_, fun x => ?_,
    fun x y => ?_⟩, fun a => ⟨⊤, ?_⟩⟩
  · simp [OMA.S_mo_371030.S]
  · simp only [OMA.S_mo_371030.S] at h
    exact (ENat.add_left_injective_of_ne_top (by simp)) h
  · induction x using ENat.recTopCoe with
    | top => exact Or.inr ⟨⊤, by simp [OMA.S_mo_371030.S]⟩
    | coe n =>
      cases n with
      | zero => exact Or.inl rfl
      | succ n => exact Or.inr ⟨n, by simp [OMA.S_mo_371030.S]⟩
  · simp
  · simp only [OMA.S_mo_371030.S]; ring
  · simp
  · simp only [OMA.S_mo_371030.S]; ring
  · simp [OMA.S_mo_371030.S]
