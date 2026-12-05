import OMAStatements.S_mo_266241

namespace OMA.X_mo_266241

open OMA.S_mo_266241 Finset

private theorem mem_states {V : Type} [DecidableEq V] (skip : Bool)
    (groups : List (Finset (Finset V))) (s t : Finset V × ℕ) :
    t ∈ reachable skip groups s ↔ ∃ cs, valid skip groups cs ∧ applyChoices s cs = t := by
  induction groups generalizing s with
  | nil =>
    constructor
    · intro h
      exact ⟨[],trivial,(mem_singleton.1 h).symm⟩
    · rintro ⟨cs,hv,he⟩
      cases cs with
      | nil => exact mem_singleton.2 he.symm
      | cons _ _ => exact hv.elim
  | cons A tail ih =>
    have forward_take (ht : t ∈ A.biUnion (fun B => reachable skip tail (s.1 ∪ B,s.2+1))) :
        ∃ cs, valid skip (A :: tail) cs ∧ applyChoices s cs = t := by
      obtain ⟨B,hB,hB'⟩ := mem_biUnion.1 ht
      obtain ⟨cs,hc,he⟩ := (ih (s.1 ∪ B,s.2+1)).1 hB'
      exact ⟨some B :: cs,⟨hB,hc⟩,he⟩
    constructor
    · intro ht
      cases skip with
      | false => exact forward_take ht
      | true =>
        simp only [reachable,if_true,mem_union] at ht
        rcases ht with ht|ht
        · exact forward_take ht
        · obtain ⟨cs,hc,he⟩ := (ih s).1 ht
          exact ⟨none :: cs,⟨rfl,hc⟩,he⟩
    · rintro ⟨cs,hc,he⟩
      cases cs with
      | nil => exact hc.elim
      | cons b cs =>
        cases b with
        | none =>
          obtain ⟨hs,hvalid⟩ : skip = true ∧ valid skip tail cs := hc
          subst skip
          exact mem_union_right _ ((ih s).2 ⟨cs,hvalid,he⟩)
        | some B =>
          obtain ⟨hB,hvalid⟩ : B ∈ A ∧ valid skip tail cs := hc
          have ht : t ∈ A.biUnion (fun B => reachable skip tail (s.1 ∪ B,s.2+1)) :=
            mem_biUnion.2 ⟨B,hB,(ih _).2 ⟨cs,hvalid,he⟩⟩
          cases skip
          · exact ht
          · exact mem_union_left _ ht

theorem result : type_of% @OMA.S_mo_266241.main := by
  intro V _ U groups _
  dsimp only
  constructor
  · intro n
    constructor
    · intro hn
      obtain ⟨⟨T,c⟩,ht,hc⟩ := mem_image.1 hn
      obtain ⟨hr,hT⟩ := mem_filter.1 ht
      obtain ⟨cs,hs,he⟩ := (mem_states true groups _ _).1 hr
      exact ⟨cs,hs,he.trans (Prod.ext hT hc)⟩
    · rintro ⟨cs,hc,he⟩
      exact mem_image.2 ⟨(U,n),mem_filter.2 ⟨(mem_states true groups _ _).2 ⟨cs,hc,he⟩,rfl⟩,rfl⟩
  · intro n
    constructor
    · intro hn
      obtain ⟨p,hp,hn'⟩ := mem_image.1 hn
      obtain ⟨cs,hc,he⟩ := (mem_states false groups _ _).1 hp
      exact ⟨cs,hc,he ▸ hn'⟩
    · rintro ⟨cs,hc,he⟩
      exact mem_image.2 ⟨_,(mem_states false groups _ _).2 ⟨cs,hc,rfl⟩,he⟩

end OMA.X_mo_266241

theorem OMA.solution : type_of% @OMA.S_mo_266241.main := OMA.X_mo_266241.result
