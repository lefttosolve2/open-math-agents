import OMAStatements.S_mo_119255

namespace OMA.P119255

theorem not_hopf {G H : Type} [Group G] [Group H] (hne : IsEmpty (G ≃* H)) (f : G →* H)
    (hf : Function.Surjective f) (g : H →* G) (hg : Function.Surjective g) :
    ¬ ∀ φ : G →* G, Function.Surjective φ → Function.Injective φ := by
  intro h
  have hinj := h (g.comp f) (hg.comp hf)
  have hfi : Function.Injective f := by
    intro a b hab
    apply hinj
    simp [hab]
  exact hne.false (MulEquiv.ofBijective f ⟨hfi, hf⟩)

theorem not_cohopf {G H : Type} [Group G] [Group H] (hne : IsEmpty (G ≃* H)) (i : G →* H)
    (hi : Function.Injective i) (j : H →* G) (hj : Function.Injective j) :
    ¬ ∀ φ : H →* H, Function.Injective φ → Function.Surjective φ := by
  intro h
  have hs := h (i.comp j) (hi.comp hj)
  have his : Function.Surjective i := by
    intro y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨j x, hx⟩
  exact hne.false (MulEquiv.ofBijective i ⟨hi, his⟩)

end OMA.P119255

open OMA.P119255 in
theorem OMA.solution : type_of% @OMA.S_mo_119255.main := by
  intro G H _ _ hne ⟨f, hf⟩ ⟨g, hg⟩ ⟨i, hi⟩ ⟨j, hj⟩
  have hne' : IsEmpty (H ≃* G) := ⟨fun e => hne.false e.symm⟩
  exact ⟨not_hopf hne f hf g hg, not_cohopf hne' j hj i hi, not_hopf hne' g hg f hf,
    not_cohopf hne i hi j hj⟩
