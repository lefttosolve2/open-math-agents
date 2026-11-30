import Mathlib

/-!
# An edge of a cube has two supporting hyperplanes

The question suggests there may be only countably many boundary points of
a bounded open convex set with more than one supporting hyperplane. In three
dimensions, every point (1,1,z), -1<z<1, on an edge of the open cube
(-1,1)^3 lies on the boundary and has the distinct supporting hyperplanes
x₀=1 and x₁=1. The points are distinct as z varies. This addresses that
suggestion, not the question's separate countable-C¹-covering assertion.

Source: https://mathoverflow.net/questions/169237
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_169237

def cube : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ => Set.Ioo (-1) 1)
def edge (z : ℝ) : Fin 3 → ℝ := ![1,1,z]

theorem main :
    (∀ z ∈ Set.Ioo (-1 : ℝ) 1, edge z ∈ frontier cube ∧
      edge z 0 = 1 ∧ edge z 1 = 1 ∧
      ∀ w ∈ cube, w 0 < 1 ∧ w 1 < 1) ∧
    Function.Injective edge ∧
    (fun w : Fin 3 → ℝ => w 0) ≠ (fun w : Fin 3 → ℝ => w 1) := by sorry

end OMA.S_mo_169237