import Mathlib

/-!
# Stable simultaneous approximation from two independent boundary grids

Lozio
Source https://mathoverflow.net/questions/512297 by Malkoun.
We use the conformal coordinates discussed in the comments.

For a simple polygon take the Riemann maps from the disk to the inside
and the outside on the sphere, sending zero to infinity in the exterior
case. They extend homeomorphically to the boundary by Carathéodory.
Let F and G denote the two pullbacks. Use degree n polynomials in each
chart. In physical coordinates this is a pair of finite bases adapted to
the corners. At a boundary point the two inverse images z,w need not
agree. The jump approximation is P(z) − Q(w).

Here is a sampling and stability theorem in those coordinates. In each
chart sample at 2n²+1 roots of unity and fit by discrete minimax to
arbitrary positive optimization tolerance η. The proof uses a power of
the polynomial in discrete Fourier interpolation. The resulting bound is
uniform in n and does not depend on distances to vertices. The inputs to
the fit are only the sampled data. Noise is measured at the grid points.

The estimate is valid against every comparison pair, also for functions
outside the disk algebra. For the question, both pullbacks belong to the
disk algebra, so their best uniform polynomial errors tend to zero
(by radial dilation and Taylor approximation on the enlarged disk).
Thus letting noise and fitting tolerance tend to zero gives uniform
convergence of both functions and the jump. No rate of best approximation
at a corner or accuracy of numerical conformal mapping is assumed.
-/

namespace OMA.S_mo_512297

open Polynomial

def count (n : ℕ) := 2*n*n + 1

noncomputable def node (n j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (count n : ℂ)) ^ j

def Meets (n : ℕ) (s : ℕ → ℂ) (P : ℂ[X]) (r : ℝ) : Prop :=
  P.natDegree ≤ n ∧ 0 ≤ r ∧ ∀ j < count n, ‖P.eval (node n j) - s j‖ ≤ r

def Fit (n : ℕ) (s : ℕ → ℂ) (η : ℝ) (P : ℂ[X]) : Prop :=
  ∃ r : ℝ, Meets n s P r ∧ ∀ Q b, Meets n s Q b → r ≤ b + η

def Noise (n : ℕ) (s : ℕ → ℂ) (F : ℂ → ℂ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ j < count n, ‖F (node n j) - s j‖ ≤ δ

def Uniform (F : ℂ → ℂ) (P : ℂ[X]) (b : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 → ‖P.eval z - F z‖ ≤ b

def Benchmark (n : ℕ) (F : ℂ → ℂ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∃ P : ℂ[X], P.natDegree ≤ n ∧ Uniform F P ε

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∀ (P : ℂ[X]) (r : ℝ), P.natDegree ≤ n → 0 ≤ r →
      (∀ j < count n, ‖P.eval (node n j)‖ ≤ r) →
      ∀ z : ℂ, ‖z‖ ≤ 1 → ‖P.eval z‖ ≤ 2*r) ∧
    ∀ (s t : ℕ → ℂ) (η : ℝ), 0 < η →
      (∃ P Q, Fit n s η P ∧ Fit n t η Q) ∧
      ∀ (P Q : ℂ[X]), Fit n s η P → Fit n t η Q →
      ∀ (F G : ℂ → ℂ) (δ ε : ℝ), Noise n s F δ → Noise n t G δ →
        Benchmark n F ε → Benchmark n G ε →
        let b := 5*ε + 4*δ + 2*η
        Uniform F P b ∧ Uniform G Q b ∧
        ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
          ‖(P.eval z - Q.eval w) - (F z - G w)‖ ≤ 2*b := by
  sorry

end OMA.S_mo_512297
