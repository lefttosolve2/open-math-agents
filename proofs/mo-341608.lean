import OMAStatements.S_mo_341608

open OMA.S_mo_341608

namespace OMA.P_mo_341608
end OMA.P_mo_341608

theorem OMA.solution : type_of% @OMA.S_mo_341608.main := by
  intro V edge A B hAB sink choices hval hHall
  classical
  have hH : ∀ s : Finset A, s.card ≤ (s.biUnion choices).card := by
    intro s
    convert hHall s
  obtain ⟨f, hinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).1 hH
  have key : ∀ a, (∃ m, f a = .inl m ∧ validRoute edge A B a (sink a) (some m)) ∨
      (f a = .inr a ∧ validRoute edge A B a (sink a) none) := by
    intro a
    have h := hval a (f a) (hf a)
    rcases hfa : f a with m | a'
    · rw [hfa] at h
      exact Or.inl ⟨m, rfl, h⟩
    · rw [hfa] at h
      obtain ⟨rfl, h⟩ := h
      exact Or.inr ⟨rfl, h⟩
  let mid : A → Option V := fun a => match f a with | .inl m => some m | .inr _ => none
  have hmid : ∀ a v, mid a = some v → f a = .inl v ∧ v ∉ A ∧ v ∉ B := by
    intro a v hv
    rcases key a with ⟨m, hm, hr⟩ | ⟨hm, hr⟩
    · have : mid a = some m := by simp only [mid, hm]
      rw [this] at hv
      cases hv
      exact ⟨hm, hr.1, hr.2.1⟩
    · have : mid a = none := by simp only [mid, hm]
      rw [this] at hv
      cases hv
  refine ⟨mid, ?_, ?_⟩
  · intro a
    rcases key a with ⟨m, hm, hv⟩ | ⟨hm, hv⟩
    · have : mid a = some m := by simp only [mid, hm]
      rw [this]; exact hv
    · have : mid a = none := by simp only [mid, hm]
      rw [this]; exact hv
  · intro a b hab
    have hab' : (a : V) ≠ (b : V) := fun h => hab (Subtype.ext h)
    have hs : ((sink a : B) : V) ≠ ((sink b : B) : V) :=
      fun h => hab (sink.injective (Subtype.ext h))
    have hAB' : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy h =>
      Set.disjoint_left.1 hAB hx (h ▸ hy)
    have h1 := hAB' a a.2 (sink b) (sink b).2
    have h2 := hAB' b b.2 (sink a) (sink a).2
    rw [Set.disjoint_left]
    intro x hx hx'
    have hx : (x = (a : V) ∨ x = ((sink a : B) : V)) ∨ mid a = some x := hx
    have hx' : (x = (b : V) ∨ x = ((sink b : B) : V)) ∨ mid b = some x := hx'
    rcases hx with (h | h) | h <;> rcases hx' with (h' | h') | h'
    · exact hab' (h.symm.trans h')
    · exact h1 (h.symm.trans h')
    · exact (hmid b x h').2.1 (by rw [h]; exact a.2)
    · exact h2 (h'.symm.trans h)
    · exact hs (h.symm.trans h')
    · exact (hmid b x h').2.2 (by rw [h]; exact (sink a).2)
    · exact (hmid a x h).2.1 (by rw [h']; exact b.2)
    · exact (hmid a x h).2.2 (by rw [h']; exact (sink b).2)
    · exact hab (hinj ((hmid a x h).1.trans (hmid b x h').1.symm))
