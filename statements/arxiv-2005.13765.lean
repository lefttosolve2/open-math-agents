import Mathlib

/-!
# A sector with linear resonance growth forces Breit–Wigner divergence

Aidan Backus, *The Breit-Wigner series for noncompactly supported potentials
on the line*, Lemma 3.2.
https://arxiv.org/abs/2005.13765

The nonzero resonance multiset is represented by a family of complex numbers,
one index per occurrence. If a closed sector strictly inside the lower
half-plane contains at least linearly many resonances, the Breit–Wigner series
cannot be summable.
-/

namespace OMA.S_arxiv_2005_13765

def sectorIndices (res : ℕ → ℂ) (r θ φ : ℝ) : Set ℕ :=
  {j | ∃ s ∈ Set.Ioc 0 r, ∃ α ∈ Set.Icc θ φ,
    res j = (s : ℂ) * Complex.exp ((α : ℂ) * Complex.I)}

theorem main : ∀ (res : ℕ → ℂ) (θ φ : ℝ),
    Real.pi < θ → θ ≤ φ → φ < 2 * Real.pi →
    (∀ r : ℝ, (sectorIndices res r θ φ).Finite) →
    (∃ c > (0 : ℝ), ∃ R : ℝ, ∀ r ≥ R,
      c * r ≤ ((sectorIndices res r θ φ).ncard : ℝ)) →
    ¬ Summable (fun j => -(res j).im / ‖res j‖ ^ 2) := by
  sorry

end OMA.S_arxiv_2005_13765
