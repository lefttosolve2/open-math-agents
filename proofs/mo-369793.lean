import OMAStatements.S_mo_369793

namespace OMA.P_mo_369793

open OMA.S_mo_369793

theorem solution : type_of% @OMA.S_mo_369793.main := by
  intro X Y f g s
  rcases s with ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
  simp only [step, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hf, hg⟩, rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, hf, hg⟩
  · rintro ⟨⟨rfl, rfl⟩, hf, hg⟩
    exact ⟨⟨hf, hg⟩, rfl, rfl⟩


end OMA.P_mo_369793

theorem OMA.solution : type_of% @OMA.S_mo_369793.main :=
  OMA.P_mo_369793.solution
