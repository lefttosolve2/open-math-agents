import OMAStatements.S_mo_487358
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487358.main := by
  refine ⟨⟨Sum.inl ()⟩, ⟨fun x => rfl, rfl⟩, ?_⟩
  rintro ⟨s, hs⟩
  cases s with
  | inl u => simp [OMA.S_mo_487358.l, OMA.S_mo_487358.r] at hs
  | inr x => exact x.elim
