import Mathlib

/-!
# Linear state augmentation for fixed-delay observations

MathOverflow question 180443 and answer 203832.
https://mathoverflow.net/questions/180443

At original time t + N, the augmented state holds the current state and its N lags.
Its transition shifts those lags, and the output reads the oldest one.
-/

namespace OMA.S_mo_180443

variable {V U Y : Type} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y]

def window (N : ℕ) (x : ℕ → V) (t : ℕ) (i : Fin (N + 1)) : V :=
  x (t + (N - i.val))

def transition (N : ℕ) (A : V →ₗ[ℝ] V) : (Fin (N + 1) → V) →ₗ[ℝ] (Fin (N + 1) → V) :=
  LinearMap.pi (Fin.cases (A.comp (LinearMap.proj 0)) fun i => LinearMap.proj i.castSucc)

def injectHead (N : ℕ) : V →ₗ[ℝ] (Fin (N + 1) → V) :=
  LinearMap.pi (Fin.cases LinearMap.id fun _ => 0)

def observation (N : ℕ) (C : V →ₗ[ℝ] Y) : (Fin (N + 1) → V) →ₗ[ℝ] Y :=
  C.comp (LinearMap.proj (Fin.last N))

theorem main :
    ∀ (N : ℕ) (A : V →ₗ[ℝ] V) (B : U →ₗ[ℝ] V) (C : V →ₗ[ℝ] Y)
      (x : ℕ → V) (u : ℕ → U) (w : ℕ → V) (z y : ℕ → Y),
      (∀ t, x (t + 1) = A (x t) + B (u t) + w t) →
      (∀ t, y t = C (x t) + z t) →
      ∀ t, window N x (t + 1) =
          transition N A (window N x t) +
            ((injectHead N).comp B) (u (t + N)) + injectHead N (w (t + N)) ∧
        y t = observation N C (window N x t) + z t := by
  sorry

end OMA.S_mo_180443
