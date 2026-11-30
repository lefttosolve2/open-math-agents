import Mathlib

/-!
# Stationary convergence for clipped alternating least squares

https://mathoverflow.net/questions/277180

The proposed stationary-convergence guarantee in the case where both raw
least-squares updates keep having negative entries. The matrix equations
are the ordinary least-squares normal equations before clipping. Stationarity
uses the first-order conditions for the nonnegative orthant and the squared
Frobenius loss.
-/

open Filter
open scoped Matrix Topology

namespace OMA.S_mo_277180

def nonnegative {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : Prop :=
  ∀ i j, 0 ≤ A i j

noncomputable def clip {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin k) ℝ := fun i j ↦ max 0 (A i j)

def stationary {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (T : Matrix (Fin m) (Fin k) ℝ) (P : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  let R := T * Pᵀ - X
  nonnegative T ∧ nonnegative P ∧ nonnegative (R * P) ∧ nonnegative (Rᵀ * T) ∧
    (∀ i j, T i j * (R * P) i j = 0) ∧
    (∀ i j, P i j * (Rᵀ * T) i j = 0)

theorem main :
    ∀ {m n k : ℕ}, 0 < m → 0 < n → 0 < k →
      ∀ (X : Matrix (Fin m) (Fin n) ℝ), nonnegative X →
        ∀ (T Traw : ℕ → Matrix (Fin m) (Fin k) ℝ)
          (P Praw : ℕ → Matrix (Fin n) (Fin k) ℝ), nonnegative (T 0) →
          (∀ t, (T t)ᵀ * (T t * (Praw t)ᵀ - X) = 0 ∧
            P t = clip (Praw t) ∧
            (Traw t * (P t)ᵀ - X) * P t = 0 ∧
            T (t + 1) = clip (Traw t) ∧
            (∃ i j, Praw t i j < 0) ∧ (∃ i j, Traw t i j < 0)) →
          ∃ Tlim Plim, Tendsto (fun t ↦ (T t, P t)) atTop (𝓝 (Tlim, Plim)) ∧
            stationary X Tlim Plim := by
  sorry

end OMA.S_mo_277180
