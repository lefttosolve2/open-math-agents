import OMAStatements.S_mo_245405
import Mathlib

/-!
First part: for the list `[true, false]` the second property gives the single list
`[true, false]`, while the first property requires the permutation `[false, true]` to be a
member. Second part: the three monad laws of multisets.
-/

theorem OMA.solution : type_of% @OMA.S_mo_245405.main := by
  constructor
  · rintro ⟨join, h1, h2⟩
    have h := (h1 [true, false] [false, true]).mpr (List.Perm.swap true false [])
    rw [h2] at h
    simp at h
  · intro α β γ s a f g
    exact ⟨by simp, (Multiset.bind_singleton (s := s) (fun x => x)).trans (Multiset.map_id' s),
      Multiset.bind_assoc⟩
