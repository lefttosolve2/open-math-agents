import OMAStatements.S_mo_188699
import Mathlib

/-!
# MO 188699: no commutative group surjects onto `S₃`

If `f : G →* S₃` were onto, pick preimages `g, h` of the transpositions `(0 1)` and `(1 2)`. Since
`g h = h g`, their images would commute, but `(0 1)(1 2) ≠ (1 2)(0 1)` (checked by `decide`).
-/

namespace OMA.P188699

theorem main' : ∀ (G : Type*) [CommGroup G] (f : G →* Equiv.Perm (Fin 3)),
    ¬ Function.Surjective f := by
  intro G _ f hf
  obtain ⟨g, hg⟩ := hf (Equiv.swap 0 1)
  obtain ⟨h, hh⟩ := hf (Equiv.swap 1 2)
  have key : f (g * h) = f (h * g) := by rw [mul_comm]
  rw [map_mul, map_mul, hg, hh] at key
  exact absurd key (by decide)

end OMA.P188699

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := OMA.P188699.main'
