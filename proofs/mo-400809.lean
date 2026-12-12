import OMAStatements.S_mo_400809
import Mathlib

open OMA.S_mo_400809 in
theorem OMA.solution : type_of% @OMA.S_mo_400809.main := by
  intro t h0 h1
  have hE : A \ B t = Set.Ioc t 1 ×ˢ Set.Icc 0 1 := by
    ext ⟨x, y⟩; simp only [A, B, Set.mem_diff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hx0, hx1⟩, hy⟩, hn⟩; exact ⟨⟨lt_of_not_ge (fun h => hn ⟨⟨hx0, h⟩, hy⟩), hx1⟩, hy⟩
    · rintro ⟨⟨hx0, hx1⟩, hy⟩; exact ⟨⟨⟨by linarith, hx1⟩, hy⟩, fun h => by linarith [h.1.2]⟩
  have hF : ∀ x y, (x = t ∨ x = 1) → 0 ≤ y → y ≤ 1 → (x, y) ∈ frontier (A \ B t) := by
    intro x y hx hy0 hy1
    rw [hE, frontier_prod_eq, frontier_Ioc h1, closure_Icc]
    right; exact ⟨by rcases hx with rfl | rfl <;> simp, ⟨hy0, hy1⟩⟩
  refine ⟨t, 0, 1 - t, by linarith, hF _ _ (Or.inl rfl) le_rfl (by linarith),
    hF _ _ (Or.inr (by ring)) le_rfl (by linarith), hF _ _ (Or.inl rfl) (by linarith) (by linarith),
    hF _ _ (Or.inr (by ring)) (by linarith) (by linarith), ?_⟩
  rintro ⟨⟨_, h⟩, _⟩; linarith
