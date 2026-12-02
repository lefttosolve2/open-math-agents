import OMAStatements.S_mo_454661
import Mathlib

theorem OMA.S454_part1 (R : Fin 4 → Fin 4 → Prop)
    (h1 : ∀ x y, R x y →
        R ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) x)
          ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) y))
    (h2 : ∀ x y, R x y →
        R ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x)
          ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) y)) :
    ∀ f : Equiv.Perm (Fin 4), ∀ x y, R x y → R (f x) (f y) := by
  have k1 : ∀ x y, R x y → R (![1, 2, 0, 3] x) (![1, 2, 0, 3] y) := by
    intro x y h
    have e : ∀ z, (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) z =
      ![1, 2, 0, 3] z := by decide
    have := h1 x y h
    rwa [e, e] at this
  have k2 : ∀ x y, R x y → R (![1, 0, 3, 2] x) (![1, 0, 3, 2] y) := by
    intro x y h
    have e : ∀ z, (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) z =
      ![1, 0, 3, 2] z := by decide
    have := h2 x y h
    rwa [e, e] at this
  have hA : ∀ x y : Fin 4, x ≠ y → R x y → R 0 1 := by
    intro x y hne h
    fin_cases x <;> fin_cases y
    · exact absurd rfl hne
    · exact h
    · exact (k2 1 0 (k1 0 2 h))
    · exact (k1 2 0 (k1 1 2 (k2 0 3 h)))
    · exact (k2 1 0 h)
    · exact absurd rfl hne
    · exact (k1 2 0 (k1 1 2 h))
    · exact (k2 1 0 (k1 0 2 (k2 1 3 h)))
    · exact (k1 2 0 h)
    · exact (k2 1 0 (k1 0 2 (k1 2 1 h)))
    · exact absurd rfl hne
    · exact (k1 2 0 (k1 1 2 (k2 0 3 (k1 2 3 h))))
    · exact (k1 2 0 (k2 3 1 (k1 3 0 h)))
    · exact (k1 2 0 (k2 3 1 h))
    · exact (k1 2 0 (k2 3 1 (k1 3 0 (k1 3 2 h))))
    · exact absurd rfl hne
  have hB : R 0 1 → ∀ x y : Fin 4, x ≠ y → R x y := by
    intro h x y hne
    fin_cases x <;> fin_cases y
    · exact absurd rfl hne
    · exact h
    · exact (k1 2 1 (k1 1 0 (k2 0 1 h)))
    · exact (k2 1 2 (k1 0 1 h))
    · exact (k2 0 1 h)
    · exact absurd rfl hne
    · exact (k1 0 1 h)
    · exact (k1 0 3 (k2 1 2 (k1 0 1 h)))
    · exact (k1 1 2 (k1 0 1 h))
    · exact (k1 1 0 (k2 0 1 h))
    · exact absurd rfl hne
    · exact (k1 1 3 (k1 0 3 (k2 1 2 (k1 0 1 h))))
    · exact (k2 2 1 (k1 1 0 (k2 0 1 h)))
    · exact (k2 2 0 (k1 1 2 (k1 0 1 h)))
    · exact (k1 3 1 (k2 2 0 (k1 1 2 (k1 0 1 h))))
    · exact absurd rfl hne
  have hC : ∀ x : Fin 4, R x x → R 0 0 := by
    intro x h
    fin_cases x
    · exact h
    · exact (k2 1 1 h)
    · exact (k1 2 2 h)
    · exact (k1 2 2 (k2 3 3 h))
  have hD : R 0 0 → ∀ x : Fin 4, R x x := by
    intro h x
    fin_cases x
    · exact h
    · exact (k1 0 0 h)
    · exact (k1 1 1 (k1 0 0 h))
    · exact (k2 2 2 (k1 1 1 (k1 0 0 h)))
  intro f x y h
  by_cases hxy : x = y
  · subst hxy
    exact hD (hC x h) (f x)
  · exact hB (hA x y hxy h) (f x) (f y) (f.injective.ne hxy)

theorem OMA.solution : type_of% @OMA.S_mo_454661.main := by
  refine ⟨OMA.S454_part1, ?_⟩
  intro H
  obtain ⟨R, hR⟩ := H 4 (alternatingGroup (Fin 4))
  have hall := OMA.S454_part1 R
    ((hR _).1 (by rw [Equiv.Perm.mem_alternatingGroup]; decide))
    ((hR _).1 (by rw [Equiv.Perm.mem_alternatingGroup]; decide))
  have hs := (hR (Equiv.swap 0 1)).2 (hall _)
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)] at hs
  exact absurd hs (by decide)

