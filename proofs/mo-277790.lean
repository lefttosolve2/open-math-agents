-- Adapted from lefttosolve2/open-math-agents#80472 (Apache-2.0); modified.
import OMAStatements.S_mo_277790
import Mathlib

open OMA.S_mo_277790

theorem OMA.solution : type_of% @OMA.S_mo_277790.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_277790.UniqueWindows OMA.S_mo_277790.windows
    decide
  · unfold OMA.S_mo_277790.UniqueWindows OMA.S_mo_277790.windows
    decide
  · unfold OMA.S_mo_277790.UniqueWindows OMA.S_mo_277790.windows
    decide
  · intro s hs hu
    unfold OMA.S_mo_277790.UniqueWindows at hu
    let g : List (Fin 2) → Fin 2 × Fin 2 := fun l => (l.getD 0 0, l.getD 1 0)
    have hlen : (windows 2 s).length = s.length + 1 - 2 := by
      simp [OMA.S_mo_277790.windows]
    have hmem : ∀ x ∈ windows 2 s, x.length = 2 := by
      intro x hx
      simp only [OMA.S_mo_277790.windows, List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp
      omega
    have hinj : ∀ x ∈ windows 2 s, ∀ y ∈ windows 2 s, g x = g y → x = y := by
      intro x hx y hy h
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hmem x hx)
      obtain ⟨c, d, rfl⟩ := List.length_eq_two.mp (hmem y hy)
      simp [g] at h
      obtain ⟨h1, h2⟩ := h
      subst h1
      subst h2
      rfl
    have h := (hu.map_on hinj).length_le_card
    have h4 : Fintype.card (Fin 2 × Fin 2) = 4 := by simp
    rw [List.length_map, hlen, h4] at h
    omega
