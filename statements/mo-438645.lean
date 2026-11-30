import Mathlib

/-!
# The minimal graph equation in local coordinates

https://mathoverflow.net/questions/438645

At a point of a graph in a Riemannian three-manifold, p is the gradient
and X is the Hessian in the base coordinates. The pointwise metric is g
and Gamma gives the ambient Christoffel symbols in the coordinate basis.
The Colding–Minicozzi expression equals the trace of the second fundamental
form divided by the metric pairing of the third coordinate vector with
the unit normal. In particular its vanishing is the minimal graph equation.
-/

namespace OMA.S_mo_438645

abbrev V := ℝ × ℝ × ℝ

def vertical : V := (0, 0, 1)

def tangent (p : Fin 2 → ℝ) (i : Fin 2) : V :=
  (if i = 0 then (1, 0, 0) else (0, 1, 0)) + p i • vertical

def graphMetric (g : LinearMap.BilinForm ℝ V) (p : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => g (tangent p i) (tangent p j)

def acceleration (Γ : Fin 3 → Fin 3 → V) (p : Fin 2 → ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) : V :=
  X i j • vertical + Γ i.castSucc j.castSucc +
    p i • Γ 2 j.castSucc + p j • Γ i.castSucc 2 + (p i * p j) • Γ 2 2

def graphCovector (p : Fin 2 → ℝ) (v : V) : ℝ :=
  v.2.2 - (p 0 * v.1 + p 1 * v.2.1)

theorem main :
    ∀ (g : LinearMap.BilinForm ℝ V) (Γ : Fin 3 → Fin 3 → V) (p : Fin 2 → ℝ)
      (X : Matrix (Fin 2) (Fin 2) ℝ) (n : V),
      (∀ i, g (tangent p i) n = 0) → g n n = 1 →
      let hInv := (graphMetric g p)⁻¹
      g vertical n ≠ 0 ∧
        (∑ i, ∑ j, hInv i j * graphCovector p (acceleration Γ p X i j)) =
          (∑ i, ∑ j, hInv i j * g (acceleration Γ p X i j) n) / g vertical n := by
  sorry

end OMA.S_mo_438645
