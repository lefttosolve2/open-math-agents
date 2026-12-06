import OMAStatements.S_mo_95575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_95575.main := by
  intro S _
  refine ⟨fun h X Y Z _ ⟨y, hy⟩ _ => ?_, fun ⟨s⟩ => ⟨{s}, ∅, {s}, ?_⟩⟩
  · ext w
    simp only [OMA.S_mo_95575.setMul, Set.mem_image2]
    constructor
    · rintro ⟨_, ⟨x, hx, y', hy', rfl⟩, z, hz, rfl⟩
      exact ⟨x, hx, z, hz, (h x y' z).symm⟩
    · rintro ⟨x, hx, z, hz, rfl⟩
      exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, z, hz, h x y z⟩
  · simp [OMA.S_mo_95575.setMul]
