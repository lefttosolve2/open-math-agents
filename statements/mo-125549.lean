import Mathlib

/-!
# Orthogonal transformations with trivial spinor norm as product of reflections $r_w$ with $(w,w)=-2$

Source: https://mathoverflow.net/questions/125549
Credit: @para1lel

We use the positive Cartan form for the lattice denoted by E8. The source's spinor
sign counts positive-square reflections with sign −1 and negative ones with sign +1.
-/

namespace OMA.S_mo_125549

abbrev Coord (u e : ℕ) := (Fin u × Fin 2) ⊕ (Fin e × Fin 8)

def gram (u e : ℕ) : Matrix (Coord u e) (Coord u e) ℚ
  | .inl (i, a), .inl (j, b) => if i = j ∧ a ≠ b then 1 else 0
  | .inr (i, a), .inr (j, b) => if i = j then (CartanMatrix.E₈ a b : ℚ) else 0
  | _, _ => 0

def pairing {u e : ℕ} (x y : Coord u e → ℚ) : ℚ :=
  x ⬝ᵥ (gram u e).mulVec y

def reflections {u e : ℕ} (ws : List (Coord u e → ℚ)) (x : Coord u e → ℚ) : Coord u e → ℚ :=
  ws.foldr (fun w y => y - (2 * pairing y w / pairing w w) • w) x

def rationalVector {u e : ℕ} (w : Coord u e → ℤ) : Coord u e → ℚ := fun j => w j

theorem main : ∀ (u e : ℕ) (g : (Coord u e → ℤ) ≃ₗ[ℤ] (Coord u e → ℤ)),
    (∀ x y, pairing (rationalVector (g x)) (rationalVector (g y)) =
      pairing (rationalVector x) (rationalVector y)) →
    (∃ ws : List (Coord u e → ℚ), (∀ w ∈ ws, pairing w w ≠ 0) ∧
      Even (ws.filter (fun w => decide (0 < pairing w w))).length ∧
      ∀ x, rationalVector (g x) = reflections ws (rationalVector x)) →
    ∃ roots : List (Coord u e → ℤ),
      (∀ w ∈ roots, pairing (rationalVector w) (rationalVector w) = -2) ∧
      ∀ x, rationalVector (g x) = reflections (roots.map rationalVector) (rationalVector x) := by
  sorry

end OMA.S_mo_125549

