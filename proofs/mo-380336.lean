import OMAStatements.S_mo_380336
import Mathlib.Tactic

-- Problem: K_{3,3} is 2-colourable but not 2-list-colourable (MathOverflow 380336)
-- Credit: @yhay81
-- Colour the sides 0 and 1. For the lists: the three left colours, one from each of {1,2},
-- {1,3}, {2,3}, always cover one of these 2-sets, and the right vertex with that list is stuck.

open OMA.S_mo_380336 in
theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)) ?_⟩
    rintro (u | u) (v | v) h <;> simp_all
  · rintro (i | i) <;> fin_cases i <;> rfl
  · rintro ⟨c, hc, hadj⟩
    have m : ∀ v, c v ∈ L v := hc
    have a0 := m (Sum.inl 0); have a1 := m (Sum.inl 1); have a2 := m (Sum.inl 2)
    have b0 := m (Sum.inr 0); have b1 := m (Sum.inr 1); have b2 := m (Sum.inr 2)
    simp [L] at a0 a1 a2 b0 b1 b2
    have n : ∀ i j : Fin 3, c (Sum.inl i) ≠ c (Sum.inr j) := fun i j =>
      hadj _ _ (by simp)
    have n00 := n 0 0; have n01 := n 0 1; have n02 := n 0 2
    have n10 := n 1 0; have n11 := n 1 1; have n12 := n 1 2
    have n20 := n 2 0; have n21 := n 2 1; have n22 := n 2 2
    rcases a0 with h0 | h0 <;> rcases a1 with h1 | h1 <;> rcases a2 with h2 | h2 <;>
      rcases b0 with g0 | g0 <;> rcases b1 with g1 | g1 <;> rcases b2 with g2 | g2 <;> omega
