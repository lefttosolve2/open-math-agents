import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Product integration for a constrained Volterra problem

Source: https://mathoverflow.net/questions/226191 (Henry)
Formalization by @manolosake.

The last paragraph explicitly asks for an alternative numerical approach to
the original minimization with constraint (3). Discretize that problem directly.
Use nodes 0,h,...,nh, fix the initial value, and leave the endpoint free
(the natural terminal condition). On cell j integrate 1 / sqrt(t-s) exactly,
sampling the density and exponential at its right endpoint. For the diagonal
cell use the limiting exponential 1 of a piecewise linear path. No evaluation
of 1 / sqrt 0 or division by a terminal integral is needed.

The result certifies the finite numerical problem for every mesh and path.
It eliminates the state by a lower triangular solve and gives the transposed
solve for its discrete multiplier. It also gives an exact cost comparison
between paths and the sharp cost uncertainty for any componentwise bounds
on the state residual. It does not assume the proposed equations (1)-(2)
are the Euler equations or claim convergence of continuous minimizers.
-/

namespace OMA.S_mo_226191

open Matrix

variable {n : ℕ}

noncomputable def weight (h : ℝ) (k : ℕ) : ℝ :=
  2 * (Real.sqrt (((k : ℝ) + 1) * h) - Real.sqrt ((k : ℝ) * h))

noncomputable def kernel (h : ℝ) (x : Fin (n+1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if j ≤ i then
      let k := i.val - j.val
      weight h k * (if i = j then 1 else
        Real.exp (-((x i.succ - x j.succ) ^ 2) / (4 * (k : ℝ) * h)))
    else 0

noncomputable def rhs (h : ℝ) (x : Fin (n+1) → ℝ) (i : Fin n) : ℝ :=
  let t := ((i.val : ℝ) + 1) * h
  Real.exp (-(x i.succ ^ 2) / (4 * t)) / Real.sqrt t

noncomputable def energy (h α : ℝ) (x : Fin (n+1) → ℝ) : ℝ :=
  α / h * ∑ i : Fin n, (x i.succ - x i.castSucc) ^ 2

noncomputable def cost (h α : ℝ) (x : Fin (n+1) → ℝ) (z : Fin n → ℝ) : ℝ :=
  (fun _ => h) ⬝ᵥ z + energy h α x

noncomputable def state (h : ℝ) (x : Fin (n+1) → ℝ) : Fin n → ℝ :=
  (kernel h x)⁻¹ *ᵥ rhs h x

theorem main :
    ∀ (n : ℕ) (h α : ℝ), 0 < h →
    (∀ m : ℕ, ∑ k ∈ Finset.range m, weight h k = 2 * Real.sqrt ((m : ℝ) * h)) ∧
    ∀ x : Fin (n+1) → ℝ,
    let A := kernel h x
    let j := state h x
    let p := (Aᵀ)⁻¹ *ᵥ (fun _ => h)
    A.IsLowerTriangular ∧ A.det = (2 * Real.sqrt h) ^ n ∧
    (∀ z, A *ᵥ z = rhs h x ↔ z = j) ∧
    (∀ q, Aᵀ *ᵥ q = (fun _ => h) ↔ q = p) ∧
    ((∀ y : Fin (n+1) → ℝ, y 0 = x 0 → ∀ z, kernel h y *ᵥ z = rhs h y →
        cost h α x j ≤ cost h α y z) ↔
      ∀ y : Fin (n+1) → ℝ, y 0 = x 0 → cost h α x j ≤ cost h α y (state h y)) ∧
    (∀ y : Fin (n+1) → ℝ, cost h α y (state h y) - cost h α x j =
      energy h α y - energy h α x +
        p ⬝ᵥ (rhs h y - rhs h x - (kernel h y - A) *ᵥ state h y)) ∧
    (∀ ε : Fin n → ℝ, (∀ i, 0 ≤ ε i) →
      IsGreatest {e : ℝ | ∃ z : Fin n → ℝ,
        (∀ i, |(A *ᵥ z - rhs h x) i| ≤ ε i) ∧ e = |cost h α x z - cost h α x j|}
        (∑ i, |p i| * ε i)) := by
  sorry

end OMA.S_mo_226191
