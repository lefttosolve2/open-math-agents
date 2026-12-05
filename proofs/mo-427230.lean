import OMAStatements.S_mo_427230

open CategoryTheory Limits

universe v u

lemma OMA.S_mo_427230.aux_self (C : Type u) [Category.{v} C] [HasColimit (𝟭 C)] :
    colimit.ι (𝟭 C) (colimit (𝟭 C)) = 𝟙 (colimit (𝟭 C)) := by
  apply colimit.hom_ext
  intro X
  have h := colimit.w (𝟭 C) (colimit.ι (𝟭 C) X)
  simp only [Functor.id_map] at h
  rw [h, Category.comp_id]
  rfl

lemma OMA.S_mo_427230.aux_term (C : Type u) [Category.{v} C] [HasColimit (𝟭 C)] :
    Nonempty (IsTerminal (colimit (𝟭 C))) := by
  refine ⟨IsTerminal.ofUniqueHom (fun X => colimit.ι (𝟭 C) X) ?_⟩
  intro X g
  have h := colimit.w (𝟭 C) g
  simp only [Functor.id_map] at h
  rw [← h, OMA.S_mo_427230.aux_self]
  exact (Category.comp_id g).symm

theorem OMA.solution : type_of% @OMA.S_mo_427230.main := by
  intro C _
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨t⟩ := OMA.S_mo_427230.aux_term C
    exact t.hasTerminal
  · exact ⟨⟨⟨_, colimitOfDiagramTerminal terminalIsTerminal (𝟭 C)⟩⟩⟩
  · intro _
    exact OMA.S_mo_427230.aux_term C
