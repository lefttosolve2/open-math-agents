import OMAStatements.S_mo_487358
import Mathlib

/-!
`T` contains `Sum.inl ()`. The family of proofs indexed by the empty type exists and equals the
family of reflexivity proofs, since both sides compute to `true` and proofs of a proposition are
equal. No `s` satisfies `l s = r s`: on the left summand `l` is `false` while `r` is `true`, and
the right summand is empty.
-/

open OMA.S_mo_487358 in
theorem OMA.solution : type_of% @OMA.S_mo_487358.main := by
  refine ⟨⟨Sum.inl ()⟩, ⟨fun x => rfl, rfl⟩, ?_⟩
  rintro ⟨s, hs⟩
  rcases s with u | e
  · exact Bool.false_ne_true hs
  · exact e.elim
