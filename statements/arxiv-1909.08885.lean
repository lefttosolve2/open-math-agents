import Mathlib

/-!
# Radial conjugation of the adjoint damped wave operator

Wei Dai, Hideo Kubo, and Motohiro Sobajima,
*Blow-up for Strauss type wave equation with damping and potential*, Lemma 2.1.
https://arxiv.org/abs/1909.08885

On spherically symmetric functions, the Laplacian is written in its radial
coordinate. Multiplication by the radial power with the prescribed indicial
exponent removes the inverse-square potential and changes the coefficient
of the first radial derivative.
-/

namespace OMA.S_arxiv_1909_08885

noncomputable def rho (n : ℕ) (B : ℝ) : ℝ :=
  (2 - (n : ℝ) + √(((n : ℝ) - 2) ^ 2 + 4 * B)) / 2

noncomputable def radialAdjoint (A B d : ℝ) (F : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  deriv (fun s => deriv (fun u => F u r) s) t - A / r * deriv (fun s => F s r) t -
    deriv (fun s => deriv (F t) s) r - (d - 1) / r * deriv (F t) r + B / r ^ 2 * F t r

theorem main :
    ∀ (n : ℕ) (A B : ℝ), 0 < n → 0 ≤ A → -((n : ℝ) - 2) ^ 2 / 4 ≤ B →
    ∀ (Φ : ℝ → ℝ → ℝ),
      (∀ t r : ℝ, 0 < t → 0 < r → DifferentiableAt ℝ (fun s => Φ s r) t) →
      (∀ t r : ℝ, 0 < t → 0 < r → DifferentiableAt ℝ (deriv fun s => Φ s r) t) →
      (∀ t r : ℝ, 0 < t → 0 < r → DifferentiableAt ℝ (Φ t) r) →
      (∀ t r : ℝ, 0 < t → 0 < r → DifferentiableAt ℝ (deriv (Φ t)) r) →
      ∀ t r : ℝ, 0 < t → 0 < r →
      (radialAdjoint A B n (fun s u => u ^ rho n B * Φ s u) t r = 0 ↔
        radialAdjoint A 0 ((n : ℝ) + 2 * rho n B) Φ t r = 0) := by
  sorry

end OMA.S_arxiv_1909_08885
