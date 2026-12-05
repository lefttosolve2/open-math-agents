import OMAStatements.S_mo_354936

open Finset OMA.S_mo_354936

theorem OMA.solution : type_of% @OMA.S_mo_354936.main := by
  intro p q n m _ _ _ A hA P Q vanish
  classical
  constructor
  · rintro ⟨d, hP, hQ⟩
    let u : Fin n → ZMod p := fun i => (d (.inl i)).val
    let v : Fin m → ZMod q := fun i => (d (.inr i)).val
    refine ⟨u, v, hP, hQ, (all_card_le_biUnion_card_iff_existsInjective' _).2 ?_⟩
    refine ⟨d, d.injective, ?_⟩
    intro i
    rw [choices, mem_filter]
    exact ⟨mem_univ _, by cases i <;> rfl⟩
  · rintro ⟨u, v, hP, hQ, hHall⟩
    obtain ⟨d, hd, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).1 hHall
    have bij : Function.Bijective d := (Fintype.bijective_iff_injective_and_card d).2
      ⟨hd, by simp [hA]⟩
    refine ⟨Equiv.ofBijective d bij, ?_, ?_⟩
    · have e : (fun i : Fin n => ((d (.inl i)).val : ZMod p)) = u := by
        funext i
        exact (mem_filter.1 (hmem (.inl i))).2
      simpa [e] using hP
    · have e : (fun i : Fin m => ((d (.inr i)).val : ZMod q)) = v := by
        funext i
        exact (mem_filter.1 (hmem (.inr i))).2
      simpa [e] using hQ
