import OMAStatements.S_mo_266241

open OMA.S_mo_266241

private theorem mem_reachable {V : Type} [DecidableEq V] (skip : Bool)
    (groups : List (Finset (Finset V))) (s t : Finset V × ℕ) :
    t ∈ reachable skip groups s ↔ ∃ cs, valid skip groups cs ∧ applyChoices s cs = t := by
  induction groups generalizing s with
  | nil =>
    simp [reachable]
    exact ⟨fun h => ⟨[], trivial, h.symm⟩, by
      rintro ⟨cs, hc, he⟩
      cases cs with
      | nil => exact he.symm
      | cons => exact False.elim hc⟩
  | cons A rest ih =>
    constructor
    · intro h
      have hcases : (∃ B ∈ A, t ∈ reachable skip rest (s.1 ∪ B, s.2 + 1)) ∨
          (skip = true ∧ t ∈ reachable skip rest s) := by
        cases skip <;> simpa [reachable, Finset.mem_biUnion] using h
      rcases hcases with ⟨B, hB, ht⟩ | ⟨hskip, ht⟩
      · obtain ⟨cs, hv, he⟩ := (ih _).1 ht
        exact ⟨some B :: cs, ⟨hB, hv⟩, he⟩
      · obtain ⟨cs, hv, he⟩ := (ih _).1 ht
        exact ⟨none :: cs, ⟨hskip, hv⟩, he⟩
    · rintro ⟨cs, hv, he⟩
      cases cs with
      | nil => exact False.elim hv
      | cons choice cs =>
        cases choice with
        | none =>
          rcases (show skip = true ∧ valid skip rest cs from hv) with ⟨rfl, hv⟩
          exact Finset.mem_union_right _ ((ih _).2 ⟨cs, hv, he⟩)
        | some B =>
          rcases (show B ∈ A ∧ valid skip rest cs from hv) with ⟨hB, hv⟩
          have ht : t ∈ A.biUnion (fun B => reachable skip rest (s.1 ∪ B, s.2 + 1)) :=
            Finset.mem_biUnion.mpr ⟨B, hB, (ih _).2 ⟨cs, hv, he⟩⟩
          cases skip
          · exact ht
          · exact Finset.mem_union_left _ ht

theorem OMA.solution : type_of% @OMA.S_mo_266241.main := by
  intro V _ U groups _ coverCosts sizes
  constructor
  · intro n
    simp only [coverCosts, Finset.mem_image, Finset.mem_filter, mem_reachable]
    constructor
    · rintro ⟨⟨covered, cost⟩, ⟨⟨cs, hv, he⟩, rfl⟩, rfl⟩
      exact ⟨cs, hv, he⟩
    · rintro ⟨cs, hv, he⟩
      exact ⟨(U, n), ⟨⟨cs, hv, he⟩, rfl⟩, rfl⟩
  · intro n
    simp only [sizes, Finset.mem_image, mem_reachable]
    constructor
    · rintro ⟨s, ⟨cs, hv, rfl⟩, he⟩
      exact ⟨cs, hv, he⟩
    · rintro ⟨cs, hv, he⟩
      exact ⟨applyChoices (∅, 0) cs, ⟨cs, hv, rfl⟩, he⟩
