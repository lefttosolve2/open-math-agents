import OMAStatements.S_mo_354936
namespace OMA.X_mo_354936
open OMA.S_mo_354936

theorem mem_choices {p q n m : ℕ} (A : Finset ℤ) (u : Fin n → ZMod p) (v : Fin m → ZMod q)
    (i : Fin n ⊕ Fin m) (x : A) : x ∈ choices A u v i ↔ compatible u v i x.val := by
  classical
  unfold choices
  simp

end OMA.X_mo_354936

open OMA.X_mo_354936 in
theorem OMA.solution : type_of% @OMA.S_mo_354936.main := by
  classical
  intro p q n m _ _ _ A hA P Q vanish
  constructor
  · rintro ⟨d, hP, hQ⟩
    refine ⟨fun j => ((d (.inl j)).val : ZMod p), fun j => ((d (.inr j)).val : ZMod q), hP, hQ, ?_⟩
    intro S
    calc S.card = (S.image d).card := (Finset.card_image_of_injective _ d.injective).symm
      _ ≤ _ := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_biUnion]
        refine ⟨i, hi, ?_⟩
        rw [mem_choices]
        rcases i with j | j <;> rfl
  · rintro ⟨u, v, hP, hQ, hall⟩
    obtain ⟨f, hf, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hall
    have hbij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hf, ?_⟩
      simp [hA]
    refine ⟨Equiv.ofBijective f hbij, ?_, ?_⟩
    · have : (fun i => (((Equiv.ofBijective f hbij) (.inl i)).val : ZMod p)) = u := by
        funext i
        have := (mem_choices A u v _ _).mp (hfm (.inl i))
        exact this
      rw [this]; exact hP
    · have : (fun i => (((Equiv.ofBijective f hbij) (.inr i)).val : ZMod q)) = v := by
        funext i
        have := (mem_choices A u v _ _).mp (hfm (.inr i))
        exact this
      rw [this]; exact hQ
