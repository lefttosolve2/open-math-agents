import Mathlib
/-! # Explicit description of isomorphism when decomposing into irreps
https://mathoverflow.net/questions/120873 -/
namespace OMA.S_mo_120873
abbrev V := Fin 3 → ℚ
abbrev T := Fin 3 → Fin 3 → Fin 3 → ℚ
def pureT (u : Fin 3 → V) : T := fun i j k => u 0 i * u 1 j * u 2 k
def s (a : T) : T := fun i j k => a j i k
def t (a : T) : T := fun i j k => a k j i
-- Row symmetrizer times column antisymmetrizer for (2,1) and its transpose.
def c (a : T) : T := (a - t a) + s (a - t a)
def ct (a : T) : T := (a - s a) + t (a - s a)
-- Coordinate model of V tensor V and of the ambient tensor product of Schur images.
abbrev M := Fin 3 → Fin 3 → ℚ
abbrev Out := Fin 3 → Fin 3 → Fin 3 → T
def pairV (u w : V) : M := fun i j => u i * w j
def component (u w : Fin 3 → V) : Out := fun i j k l m n => c (pureT u) i j k * ct (pureT w) l m n
-- Necessary (2,1)-component of the proposed exterior-cube formula in dimensions 3,3.
theorem main : ∃ F : M [⋀^Fin 3]→ₗ[ℚ] Out, ∀ u w : Fin 3 → V,
    F (fun i => pairV (u i) (w i)) = component u w := by sorry
end OMA.S_mo_120873
