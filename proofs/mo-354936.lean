import OMAStatements.S_mo_354936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354936.main := by
  intro p q n m _ _ _ A hA P Q vanish
  have hmem : ∀ (u : Fin n → ZMod p) (v : Fin m → ZMod q) (i : Fin n ⊕ Fin m) (x : A),
      x ∈ OMA.S_mo_354936.choices A u v i ↔ OMA.S_mo_354936.compatible u v i x.val := by
    intro u v i x
    simp [OMA.S_mo_354936.choices]
  constructor
  · rintro ⟨d, h1, h2⟩
    refine ⟨fun i => ((d (.inl i)).val : ZMod p), fun j => ((d (.inr j)).val : ZMod q),
      h1, h2, ?_⟩
    refine (Finset.all_card_le_biUnion_card_iff_exists_injective _).mpr ⟨d, d.injective, ?_⟩
    intro i
    rw [hmem]
    cases i <;> simp [OMA.S_mo_354936.compatible]
  · rintro ⟨u, v, h1, h2, hH⟩
    obtain ⟨f, hf, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hH
    have hbij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hf, by simp [hA]⟩
    have hu : (fun i => (((Equiv.ofBijective f hbij) (.inl i)).val : ZMod p)) = u := by
      funext i
      have := (hmem u v _ _).mp (hfm (.inl i))
      simpa [OMA.S_mo_354936.compatible] using this
    have hv : (fun i => (((Equiv.ofBijective f hbij) (.inr i)).val : ZMod q)) = v := by
      funext i
      have := (hmem u v _ _).mp (hfm (.inr i))
      simpa [OMA.S_mo_354936.compatible] using this
    refine ⟨Equiv.ofBijective f hbij, ?_, ?_⟩
    · rw [hu]; exact h1
    · rw [hv]; exact h2
