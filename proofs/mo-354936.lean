import OMAStatements.S_mo_354936

open OMA.S_mo_354936

namespace OMA.P_mo_354936

lemma mem_choices {p q n m : ℕ} (A : Finset ℤ) (u : Fin n → ZMod p) (v : Fin m → ZMod q)
    (i : Fin n ⊕ Fin m) (x : A) : x ∈ choices A u v i ↔ compatible u v i x.val := by
  unfold choices
  simp

end OMA.P_mo_354936

theorem OMA.solution : type_of% @OMA.S_mo_354936.main := by
  intro p q n m _ _ _ A hA P Q vanish
  constructor
  · rintro ⟨d, h1, h2⟩
    refine ⟨fun i => ((d (.inl i)).val : ZMod p), fun i => ((d (.inr i)).val : ZMod q), h1, h2, ?_⟩
    refine (Finset.all_card_le_biUnion_card_iff_exists_injective _).2 ⟨d, d.injective, ?_⟩
    intro i
    rw [OMA.P_mo_354936.mem_choices]
    cases i <;> simp [compatible]
  · rintro ⟨u, v, h1, h2, hall⟩
    obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
    have hcard : Fintype.card (Fin n ⊕ Fin m) = Fintype.card A := by
      simp [hA]
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩
    refine ⟨Equiv.ofBijective f hbij, ?_, ?_⟩
    · have : (fun i => (((Equiv.ofBijective f hbij) (.inl i)).val : ZMod p)) = u := by
        funext i
        have := hmem (.inl i)
        rw [OMA.P_mo_354936.mem_choices] at this
        simpa [compatible] using this
      rw [this]; exact h1
    · have : (fun i => (((Equiv.ofBijective f hbij) (.inr i)).val : ZMod q)) = v := by
        funext i
        have := hmem (.inr i)
        rw [OMA.P_mo_354936.mem_choices] at this
        simpa [compatible] using this
      rw [this]; exact h2
