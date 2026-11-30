import Mathlib

/-!
# Local energy balance in the scalar dyadic fluid model

Alexey Cheskidov, Mimi Dai and Susan Friedlander, *Dyadic models for fluid equations:
a survey*, Section 2.3, the displayed local energy identity following the definitions
of the scalar fluxes Q and P.
https://arxiv.org/abs/2209.10203

Multiplying the shell equation (2.7) by its amplitude gives the balance for
half the squared amplitude. Both nonlinear terms appear as differences of
outgoing and incoming fluxes, with a separate viscous term.
-/

namespace OMA.S_arxiv_2209_10203

noncomputable def shellWaveNumber (L : ℝ) (j : ℤ) : ℝ :=
  (2 : ℝ) ^ j / L

theorem main :
    ∀ (a : ℤ → ℝ → ℝ) (L d ν α β t aDot : ℝ) (j : ℤ)
    (_hL : 0 < L) (_hd : d ∈ Set.Icc 0 3) (_hν : 0 ≤ ν)
    (_hα : 0 ≤ α) (_hβ : 0 ≤ β),
    let k := shellWaveNumber L
    let θ := (5 - d) / 2
    let Q := fun i : ℤ => α * k i ^ θ * a i t ^ 2 * a (i + 1) t
    let P := fun i : ℤ => β * k i ^ θ * a i t * a (i + 1) t ^ 2
    HasDerivAt (a j) aDot t →
    aDot + ν * k j ^ (2 : ℕ) * a j t
      - α * (k (j - 1) ^ θ * a (j - 1) t ^ 2 - k j ^ θ * a j t * a (j + 1) t)
      - β * (k (j - 1) ^ θ * a (j - 1) t * a j t - k j ^ θ * a (j + 1) t ^ 2) = 0 →
    (1 / 2 : ℝ) * deriv (fun s => a j s ^ (2 : ℕ)) t
      + Q j - Q (j - 1) + P j - P (j - 1) + ν * k j ^ (2 : ℕ) * a j t ^ 2 = 0 := by
  sorry

end OMA.S_arxiv_2209_10203
