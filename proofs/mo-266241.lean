import OMAStatements.S_mo_266241
import Mathlib

/-!
Key lemma, by induction on the list of groups with the state generalized: a state t is reachable
from s iff some valid choice list leads from s to t. Both parts of the statement follow by
unfolding the filter and the images.
-/

open OMA.S_mo_266241 in
theorem OMA.solution : type_of% @OMA.S_mo_266241.main := by
  intro V _ U groups _
  have key : ∀ (skip : Bool) (groups : List (Finset (Finset V))) (s t : Finset V × ℕ),
      t ∈ reachable skip groups s ↔ ∃ cs, valid skip groups cs ∧ applyChoices s cs = t := by
    intro skip groups
    induction groups with
    | nil =>
      intro s t
      constructor
      · intro h
        rw [reachable, Finset.mem_singleton] at h
        exact ⟨[], by rw [valid]; trivial, h.symm⟩
      · rintro ⟨cs, hv, hc⟩
        cases cs with
        | nil =>
          rw [reachable, Finset.mem_singleton]
          exact hc.symm
        | cons b bs => exact hv.elim
    | cons A rest ih =>
      intro s t
      have hmem : t ∈ reachable skip (A :: rest) s ↔
          (∃ B ∈ A, t ∈ reachable skip rest (s.1 ∪ B, s.2 + 1)) ∨
            (skip = true ∧ t ∈ reachable skip rest s) := by
        cases skip <;> simp [reachable]
      rw [hmem]
      constructor
      · rintro (⟨B, hB, ht⟩ | ⟨hs, ht⟩)
        · obtain ⟨bs, hv, hc⟩ := (ih _ _).1 ht
          exact ⟨some B :: bs, by rw [valid]; exact ⟨hB, hv⟩, hc⟩
        · obtain ⟨bs, hv, hc⟩ := (ih _ _).1 ht
          exact ⟨none :: bs, by rw [valid]; exact ⟨hs, hv⟩, hc⟩
      · rintro ⟨cs, hv, hc⟩
        cases cs with
        | nil => exact hv.elim
        | cons b bs =>
          cases b with
          | none =>
            obtain ⟨hb, hv⟩ : skip = true ∧ valid skip rest bs := hv
            exact Or.inr ⟨hb, (ih _ _).2 ⟨bs, hv, hc⟩⟩
          | some B =>
            obtain ⟨hb, hv⟩ : B ∈ A ∧ valid skip rest bs := hv
            exact Or.inl ⟨B, hb, (ih _ _).2 ⟨bs, hv, hc⟩⟩
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rw [Finset.mem_image, ← key]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [Finset.mem_filter] at hp
      obtain ⟨hp, rfl⟩ := hp
      exact hp
    · intro h
      exact ⟨(U, n), Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨cs, hv, hc⟩ := (key _ _ _ _).1 hp
      exact ⟨cs, hv, by rw [hc]⟩
    · rintro ⟨cs, hv, rfl⟩
      exact ⟨_, (key _ _ _ _).2 ⟨cs, hv, rfl⟩, rfl⟩
