import OMAStatements.S_mo_95575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_95575.main := by
  intro S _
  refine ⟨?_, ?_⟩
  · intro h X Y Z _ hY _
    obtain ⟨y, hy⟩ := hY
    ext w
    simp only [OMA.S_mo_95575.setMul, Set.mem_image2]
    constructor
    · rintro ⟨_, ⟨x, hx, y', hy', rfl⟩, z, hz, rfl⟩
      exact ⟨x, hx, z, hz, (h x y' z).symm⟩
    · rintro ⟨x, hx, z, hz, rfl⟩
      exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, z, hz, h x y z⟩
  · rintro ⟨a⟩
    refine ⟨{a}, ∅, {a}, ?_⟩
    intro hc
    have : a * a ∈ OMA.S_mo_95575.setMul ({a} : Set S) {a} :=
      ⟨a, rfl, a, rfl, rfl⟩
    rw [← hc] at this
    obtain ⟨_, ⟨_, _, _, hy, _⟩, _⟩ := this
    exact hy

