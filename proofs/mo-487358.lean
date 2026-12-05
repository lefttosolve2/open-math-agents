import OMAStatements.S_mo_487358
import Mathlib

open OMA

 theorem OMA.solution : type_of% @OMA.S_mo_487358.main := by
  refine ⟨⟨Sum.inl ()⟩, ?_, ?_⟩
  · let h : ∀ x : Empty, OMA.S_mo_487358.l (OMA.S_mo_487358.t x) = OMA.S_mo_487358.r (OMA.S_mo_487358.t x) :=
      fun x => by rfl
    refine ⟨h, ?_⟩
    exact Subsingleton.elim _ _
  · rintro ⟨s, hs⟩
    cases s with
    | inl u =>
        simp [OMA.S_mo_487358.l, OMA.S_mo_487358.r] at hs
    | inr x =>
        exact x.elim
