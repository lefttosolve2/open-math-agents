import OMAStatements.S_mo_175832
import Mathlib

namespace OMA.P_mo_175832
open OMA.S_mo_175832

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem classify (A : Finset ℕ) (hc : A.card = 3) (hr : ∀ a ∈ A, 0 < a ∧ a ≤ 11) (hB : IsB3 A) :
    A = {1, 7, 11} ∨ A = {1, 8, 11} ∨ A = {3, 10, 11} ∨ A = {4, 10, 11} := by
  have hA : A ∈ (Finset.Icc 1 11).powersetCard 3 := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun a ha => ?_, hc⟩
    have := hr a ha
    rw [Finset.mem_Icc]; omega
  rw [show (Finset.Icc 1 11).powersetCard 3 = ({{1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 2, 6}, {1, 2, 7}, {1, 2, 8}, {1, 2, 9}, {1, 2, 10}, {1, 2, 11}, {1, 3, 4}, {1, 3, 5}, {1, 3, 6}, {1, 3, 7}, {1, 3, 8}, {1, 3, 9}, {1, 3, 10}, {1, 3, 11}, {1, 4, 5}, {1, 4, 6}, {1, 4, 7}, {1, 4, 8}, {1, 4, 9}, {1, 4, 10}, {1, 4, 11}, {1, 5, 6}, {1, 5, 7}, {1, 5, 8}, {1, 5, 9}, {1, 5, 10}, {1, 5, 11}, {1, 6, 7}, {1, 6, 8}, {1, 6, 9}, {1, 6, 10}, {1, 6, 11}, {1, 7, 8}, {1, 7, 9}, {1, 7, 10}, {1, 7, 11}, {1, 8, 9}, {1, 8, 10}, {1, 8, 11}, {1, 9, 10}, {1, 9, 11}, {1, 10, 11}, {2, 3, 4}, {2, 3, 5}, {2, 3, 6}, {2, 3, 7}, {2, 3, 8}, {2, 3, 9}, {2, 3, 10}, {2, 3, 11}, {2, 4, 5}, {2, 4, 6}, {2, 4, 7}, {2, 4, 8}, {2, 4, 9}, {2, 4, 10}, {2, 4, 11}, {2, 5, 6}, {2, 5, 7}, {2, 5, 8}, {2, 5, 9}, {2, 5, 10}, {2, 5, 11}, {2, 6, 7}, {2, 6, 8}, {2, 6, 9}, {2, 6, 10}, {2, 6, 11}, {2, 7, 8}, {2, 7, 9}, {2, 7, 10}, {2, 7, 11}, {2, 8, 9}, {2, 8, 10}, {2, 8, 11}, {2, 9, 10}, {2, 9, 11}, {2, 10, 11}, {3, 4, 5}, {3, 4, 6}, {3, 4, 7}, {3, 4, 8}, {3, 4, 9}, {3, 4, 10}, {3, 4, 11}, {3, 5, 6}, {3, 5, 7}, {3, 5, 8}, {3, 5, 9}, {3, 5, 10}, {3, 5, 11}, {3, 6, 7}, {3, 6, 8}, {3, 6, 9}, {3, 6, 10}, {3, 6, 11}, {3, 7, 8}, {3, 7, 9}, {3, 7, 10}, {3, 7, 11}, {3, 8, 9}, {3, 8, 10}, {3, 8, 11}, {3, 9, 10}, {3, 9, 11}, {3, 10, 11}, {4, 5, 6}, {4, 5, 7}, {4, 5, 8}, {4, 5, 9}, {4, 5, 10}, {4, 5, 11}, {4, 6, 7}, {4, 6, 8}, {4, 6, 9}, {4, 6, 10}, {4, 6, 11}, {4, 7, 8}, {4, 7, 9}, {4, 7, 10}, {4, 7, 11}, {4, 8, 9}, {4, 8, 10}, {4, 8, 11}, {4, 9, 10}, {4, 9, 11}, {4, 10, 11}, {5, 6, 7}, {5, 6, 8}, {5, 6, 9}, {5, 6, 10}, {5, 6, 11}, {5, 7, 8}, {5, 7, 9}, {5, 7, 10}, {5, 7, 11}, {5, 8, 9}, {5, 8, 10}, {5, 8, 11}, {5, 9, 10}, {5, 9, 11}, {5, 10, 11}, {6, 7, 8}, {6, 7, 9}, {6, 7, 10}, {6, 7, 11}, {6, 8, 9}, {6, 8, 10}, {6, 8, 11}, {6, 9, 10}, {6, 9, 11}, {6, 10, 11}, {7, 8, 9}, {7, 8, 10}, {7, 8, 11}, {7, 9, 10}, {7, 9, 11}, {7, 10, 11}, {8, 9, 10}, {8, 9, 11}, {8, 10, 11}, {9, 10, 11}} : Finset (Finset ℕ)) by decide +kernel] at hA
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (hB 0 (by decide) 0 (by decide) 2 (by decide) 0 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 2 (by decide) 0 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 2 (by decide) 0 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 2 (by decide) 0 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 2 (by decide) 0 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 2 (by decide) 0 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 2 (by decide) 0 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 2 (by decide) 0 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 2 (by decide) 0 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 4 (by decide) 0 (by decide) 1 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 1 (by decide) 5 (by decide) 0 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 0 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 3 (by decide) 1 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 3 (by decide) 1 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 3 (by decide) 1 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 3 (by decide) 1 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 3 (by decide) 1 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 5 (by decide) 0 (by decide) 1 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 1 (by decide) 1 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 1 (by decide) 7 (by decide) 0 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 8 (by decide) 0 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 9 (by decide) 1 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 1 (by decide) 1 (by decide) 10 (by decide) 4 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 1 (by decide) 11 (by decide) 4 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 0 (by decide) 1 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 7 (by decide) 1 (by decide) 1 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 5 (by decide) 5 (by decide) 1 (by decide) 1 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 1 (by decide) 9 (by decide) 0 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 0 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 11 (by decide) 1 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 7 (by decide) 0 (by decide) 1 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 8 (by decide) 1 (by decide) 1 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 9 (by decide) 9 (by decide) 6 (by decide) 6 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 6 (by decide) 6 (by decide) 1 (by decide) 1 (by decide) 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 1 (by decide) 11 (by decide) 0 (by decide) 6 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 8 (by decide) 0 (by decide) 1 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 9 (by decide) 1 (by decide) 1 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 1 (by decide) 10 (by decide) 10 (by decide) 7 (by decide) 7 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact Or.inl rfl
  · exact absurd (hB 0 (by decide) 0 (by decide) 9 (by decide) 0 (by decide) 1 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 1 (by decide) 1 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact Or.inr (Or.inl rfl)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 0 (by decide) 1 (by decide) 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 11 (by decide) 1 (by decide) 1 (by decide) 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 11 (by decide) 0 (by decide) 1 (by decide) 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 4 (by decide) 0 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 5 (by decide) 0 (by decide) 2 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 0 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 3 (by decide) 3 (by decide) 2 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 3 (by decide) 3 (by decide) 2 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 3 (by decide) 3 (by decide) 2 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 3 (by decide) 3 (by decide) 2 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 3 (by decide) 3 (by decide) 2 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 4 (by decide) 0 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 4 (by decide) 0 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 4 (by decide) 0 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 4 (by decide) 0 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 4 (by decide) 0 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 4 (by decide) 0 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 4 (by decide) 0 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 2 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 7 (by decide) 0 (by decide) 2 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 2 (by decide) 8 (by decide) 0 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 9 (by decide) 2 (by decide) 2 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 0 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 2 (by decide) 2 (by decide) 11 (by decide) 5 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 2 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 8 (by decide) 0 (by decide) 2 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 2 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 2 (by decide) 10 (by decide) 0 (by decide) 6 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 2 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 8 (by decide) 8 (by decide) 2 (by decide) 7 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 9 (by decide) 0 (by decide) 2 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 7 (by decide) 7 (by decide) 2 (by decide) 2 (by decide) 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 11 (by decide) 2 (by decide) 2 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 9 (by decide) 9 (by decide) 2 (by decide) 8 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 0 (by decide) 2 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 2 (by decide) 11 (by decide) 11 (by decide) 8 (by decide) 8 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 10 (by decide) 10 (by decide) 2 (by decide) 9 (by decide) 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 11 (by decide) 0 (by decide) 2 (by decide) 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 11 (by decide) 11 (by decide) 2 (by decide) 10 (by decide) 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 3 (by decide) 5 (by decide) 0 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 0 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 7 (by decide) 0 (by decide) 3 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 8 (by decide) 0 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 9 (by decide) 3 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 3 (by decide) 3 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 11 (by decide) 3 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 0 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 3 (by decide) 7 (by decide) 0 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 8 (by decide) 0 (by decide) 3 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 9 (by decide) 3 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 0 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 11 (by decide) 3 (by decide) 3 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 0 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 0 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 0 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 0 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 6 (by decide) 0 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 7 (by decide) 7 (by decide) 3 (by decide) 3 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 9 (by decide) 3 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 0 (by decide) 3 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 3 (by decide) 11 (by decide) 0 (by decide) 7 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 9 (by decide) 3 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 8 (by decide) 8 (by decide) 3 (by decide) 3 (by decide) 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 11 (by decide) 0 (by decide) 3 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 9 (by decide) 3 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 9 (by decide) 3 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd (hB 0 (by decide) 4 (by decide) 6 (by decide) 0 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 5 (by decide) 7 (by decide) 4 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 8 (by decide) 0 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 9 (by decide) 0 (by decide) 4 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 0 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 4 (by decide) 11 (by decide) 5 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 6 (by decide) 6 (by decide) 4 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 8 (by decide) 0 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 6 (by decide) 6 (by decide) 4 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 0 (by decide) 4 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 6 (by decide) 6 (by decide) 4 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 8 (by decide) 0 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 9 (by decide) 9 (by decide) 4 (by decide) 7 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 4 (by decide) 10 (by decide) 0 (by decide) 7 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 11 (by decide) 0 (by decide) 4 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 8 (by decide) 0 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 8 (by decide) 0 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 8 (by decide) 0 (by decide) 4 (by decide) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 9 (by decide) 9 (by decide) 4 (by decide) 4 (by decide) 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 11 (by decide) 11 (by decide) 4 (by decide) 9 (by decide) 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd (hB 0 (by decide) 5 (by decide) 7 (by decide) 0 (by decide) 6 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 8 (by decide) 8 (by decide) 5 (by decide) 5 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 6 (by decide) 9 (by decide) 5 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 0 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 11 (by decide) 0 (by decide) 5 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 7 (by decide) 8 (by decide) 5 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 5 (by decide) 9 (by decide) 0 (by decide) 7 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 0 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 5 (by decide) 5 (by decide) 11 (by decide) 7 (by decide) 7 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 9 (by decide) 9 (by decide) 5 (by decide) 5 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 0 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 5 (by decide) 11 (by decide) 0 (by decide) 8 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 0 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 5 (by decide) 11 (by decide) 11 (by decide) 9 (by decide) 9 (by decide) 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 10 (by decide) 0 (by decide) 5 (by decide) 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 6 (by decide) 8 (by decide) 0 (by decide) 7 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 9 (by decide) 9 (by decide) 6 (by decide) 6 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 10 (by decide) 10 (by decide) 6 (by decide) 7 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 7 (by decide) 11 (by decide) 6 (by decide) 6 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 9 (by decide) 9 (by decide) 6 (by decide) 6 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 6 (by decide) 10 (by decide) 0 (by decide) 8 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 11 (by decide) 11 (by decide) 6 (by decide) 8 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 9 (by decide) 9 (by decide) 6 (by decide) 6 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 9 (by decide) 9 (by decide) 6 (by decide) 6 (by decide) 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 11 (by decide) 11 (by decide) 6 (by decide) 6 (by decide) 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 7 (by decide) 9 (by decide) 0 (by decide) 8 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 7 (by decide) 7 (by decide) 10 (by decide) 8 (by decide) 8 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 11 (by decide) 11 (by decide) 7 (by decide) 7 (by decide) 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 7 (by decide) 10 (by decide) 10 (by decide) 9 (by decide) 9 (by decide) 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 7 (by decide) 11 (by decide) 0 (by decide) 9 (by decide) 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 10 (by decide) 11 (by decide) 7 (by decide) 7 (by decide) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 8 (by decide) 10 (by decide) 0 (by decide) 9 (by decide) 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 8 (by decide) 8 (by decide) 11 (by decide) 9 (by decide) 9 (by decide) 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 8 (by decide) 11 (by decide) 11 (by decide) 10 (by decide) 10 (by decide) 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 9 (by decide) 11 (by decide) 0 (by decide) 10 (by decide) 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem two (A : Finset ℕ) (hc : A.card = 2) (hr : ∀ a ∈ A, 0 < a ∧ a ≤ 3) (hB : IsB3 A) : False := by
  have hA : A ∈ (Finset.Icc 1 3).powersetCard 2 := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun a ha => ?_, hc⟩
    have := hr a ha
    rw [Finset.mem_Icc]; omega
  rw [show (Finset.Icc 1 3).powersetCard 2 = ({{1, 2}, {1, 3}, {2, 3}} : Finset (Finset ℕ)) by decide +kernel] at hA
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl
  · exact absurd (hB 0 (by decide) 0 (by decide) 2 (by decide) 0 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 0 (by decide) 3 (by decide) 1 (by decide) 1 (by decide) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact absurd (hB 0 (by decide) 3 (by decide) 3 (by decide) 2 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

theorem b3_1 : IsB3 ({1} : Finset ℕ) := by unfold IsB3; decide
theorem b3_14 : IsB3 ({1, 4} : Finset ℕ) := by unfold IsB3; decide
theorem b3_1711 : IsB3 ({1, 7, 11} : Finset ℕ) := by unfold IsB3; decide

end OMA.P_mo_175832

open OMA.S_mo_175832 OMA.P_mo_175832 in
theorem OMA.solution : type_of% @OMA.S_mo_175832.main := by
  refine ⟨⟨⟨{1}, rfl, by simp, by simp, b3_1⟩, ?_⟩, ⟨⟨{1, 4}, rfl, by simp, by simp, b3_14⟩, ?_⟩,
    ⟨⟨{1, 7, 11}, rfl, by simp, by simp, b3_1711⟩, ?_⟩, classify⟩
  · rintro m ⟨A, -, hr, hm, -⟩
    exact (hr m hm).1
  · rintro m ⟨A, hc, hr, hm, hB⟩
    by_contra hlt
    push_neg at hlt
    exact two A hc (fun a ha => ⟨(hr a ha).1, by have := (hr a ha).2; omega⟩) hB
  · rintro m ⟨A, hc, hr, hm, hB⟩
    by_contra hlt
    push_neg at hlt
    have h11 := classify A hc (fun a ha => ⟨(hr a ha).1, by have := (hr a ha).2; omega⟩) hB
    have : (11 : ℕ) ∈ A := by rcases h11 with rfl | rfl | rfl | rfl <;> simp
    have := (hr 11 this).2
    omega
