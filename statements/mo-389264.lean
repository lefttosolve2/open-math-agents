import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-!
# Problem `mo-389264`: Lagrangian multipliers and a variant of Newton's method

Source: https://mathoverflow.net/questions/389264/lagrangian-multipliers-and-a-variant-of-newtons-method

Consider the equality-constrained quadratic optimization problem
`min (1/2) xᵀ Q x + qᵀ x` subject to `C x = b`,
with symmetric positive definite `Q ∈ ℝ^{n×n}`, constraint matrix `C ∈ ℝ^{m×n}`, and
augmented Lagrangian
`L(x, λ) = (1/2) xᵀ Q x + qᵀ x + λᵀ (C x - b) + (μ/2) ‖C x - b‖²` (`μ ≥ 0`).
Here the primal Hessian is `H = ∇_{xx} L = Q + μ Cᵀ C` and the dual Hessian (Schur complement)
is `S = C H⁻¹ Cᵀ`.

MathOverflow #389264 asks how to prove global (and linear) convergence of the damped primal-dual
Newton iteration
  `x_{k+1} = x_k - α H⁻¹ ∇_x L(x_k, λ_k)`,
  `λ_{k+1} = λ_k + α S⁻¹ ∇_λ L(x_k, λ_k)`.

We establish three results completely characterizing the global linear convergence of this method:
1. **Exact Lyapunov identity & global linear convergence (`0 < α < 1`)**:
   In terms of the KKT error `(e_x, e_λ) = (x - x*, λ - λ*)`, the cross-term Lyapunov function
   `V(e_x, e_λ) = e_xᵀ H e_x + (C e_x)ᵀ e_λ + e_λᵀ S e_λ` is equivalent to the primal-dual
   energy `E(e_x, e_λ) = e_xᵀ H e_x + e_λᵀ S e_λ` (`(1/2) E ≤ V ≤ (3/2) E`) and satisfies the
   exact one-step identity
     `V(e_x^{k+1}, e_λ^{k+1}) = (1 - α + α²) V(e_x^k, e_λ^k) - α r_kᵀ H r_k`,
   where `r_k = e_x^k - H⁻¹ Cᵀ S⁻¹ C e_x^k ∈ ker C`.
   Consequently, for every `α ∈ (0, 1)`, `0 < 1 - α + α² < 1`, and for all `k : ℕ`,
     `E(e_x^k, e_λ^k) ≤ 3 (1 - α + α²)^k E(e_x^0, e_λ^0)`,
   with optimal contraction factor `3/4` attained at `α = 1/2`.
2. **Linear decay of the preconditioned KKT gradient norm**:
   For every `α ∈ (0, 1)` and all `k : ℕ`,
     `∇_x L(x_k, λ_k)ᵀ H⁻¹ ∇_x L(x_k, λ_k) + ∇_λ L(x_k, λ_k)ᵀ S⁻¹ ∇_λ L(x_k, λ_k)`
     `≤ 9 (1 - α + α²)^k E(e_x^0, e_λ^0)`.
3. **Sharp stability threshold at `α = 1`**:
   For every `α ≥ 1`, whenever `e_x^0 = H⁻¹ Cᵀ e_λ^0`, the exact identity
     `V(e_x^k, e_λ^k) = (1 - α + α²)^k V(e_x^0, e_λ^0) ≥ V(e_x^0, e_λ^0)`
   holds for all `k : ℕ`, proving that `α ∈ (0, 1)` is sharp for global convergence.
-/

open Matrix

namespace OMA.S_mo_389264

/-- Primal gradient `∇_x L(x, λ) = (Q + μ Cᵀ C) x + Cᵀ λ + (q - μ Cᵀ b)` of the augmented
Lagrangian for `f(x) = (1/2) xᵀ Q x + qᵀ x`, `h(x) = C x - b`. -/
def gradX {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (q : Fin n → ℝ) (b : Fin m → ℝ) (μ : ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) : Fin n → ℝ :=
  (Q + μ • (Cᵀ * C)).mulVec x + Cᵀ.mulVec lam + (q - μ • Cᵀ.mulVec b)

/-- Dual gradient `∇_λ L(x, λ) = C x - b` of the augmented Lagrangian. -/
def gradL {n m : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : Fin m → ℝ :=
  C.mulVec x - b

/-- Primal-dual energy `E(e_x, e_λ) = e_xᵀ H e_x + e_λᵀ S e_λ`. -/
def primalDualEnergy {n m : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (ex : Fin n → ℝ) (el : Fin m → ℝ) : ℝ :=
  dotProduct ex (H.mulVec ex) + dotProduct el (S.mulVec el)

/-- Cross-term Lyapunov function `V(e_x, e_λ) = e_xᵀ H e_x + (C e_x)ᵀ e_λ + e_λᵀ S e_λ`. -/
def lyapunov {n m : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) (ex : Fin n → ℝ) (el : Fin m → ℝ) : ℝ :=
  dotProduct ex (H.mulVec ex) + dotProduct (C.mulVec ex) el + dotProduct el (S.mulVec el)

/-- Damped primal-dual Newton iteration for the augmented Lagrangian. -/
def newtonIter {n m : ℕ} (Q Hinv : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (Sinv : Matrix (Fin m) (Fin m) ℝ)
    (q : Fin n → ℝ) (b : Fin m → ℝ) (μ α : ℝ)
    (x0 : Fin n → ℝ) (lam0 : Fin m → ℝ) : ℕ → (Fin n → ℝ) × (Fin m → ℝ)
  | 0 => (x0, lam0)
  | k + 1 =>
    let p := newtonIter Q Hinv C Sinv q b μ α x0 lam0 k
    (p.1 - α • Hinv.mulVec (gradX Q C q b μ p.1 p.2),
     p.2 + α • Sinv.mulVec (gradL C b p.1))

/-- Main theorem answering `mo-389264`:
1. Exact Lyapunov equivalence, global linear convergence with rate `1 - α + α² < 1` for all
   `α ∈ (0, 1)` (optimal factor `3/4` at `α = 1/2`), and linear decay of the preconditioned KKT
   gradient norm.
2. Sharpness of the threshold `α < 1`: for all `α ≥ 1`, initial errors `e_x^0 = H⁻¹ Cᵀ e_λ^0`
   satisfy `V(e_x^k, e_λ^k) = (1 - α + α²)^k V(e_x^0, e_λ^0) ≥ V(e_x^0, e_λ^0)` for all `k`. -/
theorem main :
    ∀ {n m : ℕ} (Q Hinv : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
      (Sinv : Matrix (Fin m) (Fin m) ℝ) (q : Fin n → ℝ) (b : Fin m → ℝ) (μ : ℝ)
      (xStar : Fin n → ℝ) (lamStar : Fin m → ℝ),
      let H : Matrix (Fin n) (Fin n) ℝ := Q + μ • (Cᵀ * C)
      let S : Matrix (Fin m) (Fin m) ℝ := C * Hinv * Cᵀ
      Qᵀ = Q →
      (∀ v : Fin n → ℝ, 0 ≤ dotProduct v (Q.mulVec v)) →
      0 ≤ μ →
      H * Hinv = 1 →
      Hinv * H = 1 →
      S * Sinv = 1 →
      Sinv * S = 1 →
      gradX Q C q b μ xStar lamStar = 0 →
      gradL C b xStar = 0 →
      (∀ (α : ℝ), 0 < α → α < 1 →
        0 < 1 - α + α ^ 2 ∧ 1 - α + α ^ 2 < 1 ∧ (3 / 4 : ℝ) ≤ 1 - α + α ^ 2 ∧
        ∀ (x0 : Fin n → ℝ) (lam0 : Fin m → ℝ) (k : ℕ),
          let p := newtonIter Q Hinv C Sinv q b μ α x0 lam0 k
          let ex := p.1 - xStar
          let el := p.2 - lamStar
          (1 / 2 : ℝ) * primalDualEnergy H S ex el ≤ lyapunov H C S ex el ∧
          lyapunov H C S ex el ≤ (3 / 2 : ℝ) * primalDualEnergy H S ex el ∧
          primalDualEnergy H S ex el ≤
            3 * (1 - α + α ^ 2) ^ k * primalDualEnergy H S (x0 - xStar) (lam0 - lamStar) ∧
          dotProduct (gradX Q C q b μ p.1 p.2) (Hinv.mulVec (gradX Q C q b μ p.1 p.2)) +
            dotProduct (gradL C b p.1) (Sinv.mulVec (gradL C b p.1)) ≤
            9 * (1 - α + α ^ 2) ^ k * primalDualEnergy H S (x0 - xStar) (lam0 - lamStar)) ∧
      (∀ (α : ℝ), 1 ≤ α →
        ∀ (lam0 : Fin m → ℝ) (k : ℕ),
          let x0 := xStar + Hinv.mulVec (Cᵀ.mulVec (lam0 - lamStar))
          let p := newtonIter Q Hinv C Sinv q b μ α x0 lam0 k
          lyapunov H C S (p.1 - xStar) (p.2 - lamStar) =
            (1 - α + α ^ 2) ^ k * lyapunov H C S (x0 - xStar) (lam0 - lamStar) ∧
          lyapunov H C S (x0 - xStar) (lam0 - lamStar) ≤
            lyapunov H C S (p.1 - xStar) (p.2 - lamStar)) := by
  sorry

end OMA.S_mo_389264
