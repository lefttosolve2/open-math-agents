import OMAStatements.S_mo_253095
import Mathlib

namespace P253095

def s2 : Fin 2 → Fin 2 → Fin 2 := ![![0, 1], ![1, 0]]
def g2 : Fin 2 → Fin 2 → ℤ := ![![1, 1], ![1, -1]]
def s4 : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]
def g4 : Fin 4 → Fin 4 → ℤ := ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, 1, -1, -1]]
def s8 : Fin 8 → Fin 8 → Fin 8 := ![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 0, 3, 2, 5, 4, 7, 6], ![2, 3, 0, 1, 6, 7, 4, 5], ![3, 2, 1, 0, 7, 6, 5, 4], ![4, 5, 6, 7, 0, 1, 2, 3], ![5, 4, 7, 6, 1, 0, 3, 2], ![6, 7, 4, 5, 2, 3, 0, 1], ![7, 6, 5, 4, 3, 2, 1, 0]]
def g8 : Fin 8 → Fin 8 → ℤ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, -1, 1, -1, 1, -1, -1, 1], ![1, -1, -1, 1, 1, 1, -1, -1], ![1, 1, -1, -1, 1, -1, 1, -1], ![1, -1, -1, -1, -1, 1, 1, 1], ![1, 1, -1, 1, -1, -1, -1, 1], ![1, 1, 1, -1, -1, 1, -1, -1], ![1, -1, 1, 1, -1, -1, 1, -1]]

theorem d2 (x : Fin 2 → ℝ) (i k : Fin 2) :
    ∑ j, ((g2 i j : ℝ) * x (s2 i j)) * ((g2 k j : ℝ) * x (s2 k j)) =
      if i = k then ∑ j, x j ^ 2 else 0 := by
  fin_cases i <;> fin_cases k <;> simp [g2, s2, Fin.sum_univ_two] <;> ring

theorem d4 (x : Fin 4 → ℝ) (i k : Fin 4) :
    ∑ j, ((g4 i j : ℝ) * x (s4 i j)) * ((g4 k j : ℝ) * x (s4 k j)) =
      if i = k then ∑ j, x j ^ 2 else 0 := by
  fin_cases i <;> fin_cases k <;> simp [g4, s4, Fin.sum_univ_four] <;> ring

theorem d8 (x : Fin 8 → ℝ) (i k : Fin 8) :
    ∑ j, ((g8 i j : ℝ) * x (s8 i j)) * ((g8 k j : ℝ) * x (s8 k j)) =
      if i = k then ∑ j, x j ^ 2 else 0 := by
  fin_cases i <;> fin_cases k <;> simp [g8, s8, Fin.sum_univ_eight] <;> ring

end P253095

theorem OMA.solution : type_of% @OMA.S_mo_253095.main := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨P253095.s2, P253095.g2, by decide, P253095.d2⟩
  · exact ⟨P253095.s4, P253095.g4, by decide, P253095.d4⟩
  · exact ⟨P253095.s8, P253095.g8, by decide, P253095.d8⟩
