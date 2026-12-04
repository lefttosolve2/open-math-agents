import OMAStatements.S_mo_95575
import Mathlib

open OMA.S_mo_95575

theorem OMA.solution : type_of% @OMA.S_mo_95575.main := by
  intro S _
  constructor
  · intro h X Y Z _ hY _
    ext w
    constructor
    · rintro ⟨u, hu, z, hz, rfl⟩
      rcases hu with ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, hx, z, hz, (h x y z).symm⟩
    · rintro ⟨x, hx, z, hz, rfl⟩
      obtain ⟨y, hy⟩ := hY
      exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, z, hz, h x y z⟩
  · rintro ⟨s⟩
    refine ⟨{s}, ∅, {s}, ?_⟩
    intro heq
    have hm : s * s ∈ setMul ({s} : Set S) {s} := ⟨s, by simp, s, by simp, rfl⟩
    rw [← heq] at hm
    rcases hm with ⟨u, ⟨x, hx, y, hy, rfl⟩, z, hz, _⟩
    exact hy
