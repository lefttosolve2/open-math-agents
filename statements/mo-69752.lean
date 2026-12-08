import Mathlib

/-!
# Synchronization frequency of the Kuramoto model with rates c_i and coupling c_i K_0
Source: https://mathoverflow.net/questions/69752

The asker studies  theta_i' = c_i (omega_0 + K_0 sum_j sin(theta_j - theta_i))  and suspects that
a synchronized state has a common frequency related to the arithmetic mean of the rates.

Claim (for every number n of oscillators, all rates c_i nonzero, all omega_0, K_0):
(A) every solution satisfies the exact conservation law
    sum_i theta_i(t)/c_i = sum_i theta_i(0)/c_i + n omega_0 t;
(B) if every phase has mean frequency Omega (theta_i(t)/t -> Omega) then
    Omega * sum_i 1/c_i = n omega_0, so Omega is omega_0 times the HARMONIC mean of the c_i;
(C) for n = 2, c = (1, 3), omega_0 = K_0 = 1 a phase-locked solution exists, with common frequency
    3/2 (harmonic mean), which is not the arithmetic mean 2.
-/

namespace OMA.S_mo_69752

theorem main :
    (∀ (n : ℕ) (c : Fin n → ℝ) (ω₀ K₀ : ℝ) (θ : ℝ → Fin n → ℝ),
      (∀ i, c i ≠ 0) →
      (∀ t i, HasDerivAt (fun s => θ s i)
        (c i * (ω₀ + K₀ * ∑ j, Real.sin (θ t j - θ t i))) t) →
      (∀ t, ∑ i, θ t i / c i = ∑ i, θ 0 i / c i + n * ω₀ * t) ∧
      (∀ Ω : ℝ, (∀ i, Filter.Tendsto (fun t => θ t i / t) Filter.atTop (nhds Ω)) →
        Ω * ∑ i, 1 / c i = n * ω₀)) ∧
    (∃ θ : ℝ → Fin 2 → ℝ,
      (∀ t i, HasDerivAt (fun s => θ s i)
        ((![1, 3] : Fin 2 → ℝ) i * (1 + 1 * ∑ j, Real.sin (θ t j - θ t i))) t) ∧
      (∀ t i, θ t i = 3 / 2 * t + θ 0 i)) := by
  sorry

end OMA.S_mo_69752
