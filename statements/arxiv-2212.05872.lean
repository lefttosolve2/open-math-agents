import Mathlib

/-!
# Energy derivative for the normalized oscillatory equation

Assia Benabdallah, Matania Ben-Artzi, and Yves Dermenjian,
*Concentration and non-concentration of eigenfunctions of second-order elliptic
operators in layered media*, equation (4.27) in the proof of Proposition 4.8.
https://arxiv.org/abs/2212.05872

For the scalar equation (4.23), write the two components as the solution and
its derivative divided by the local frequency. At a point where the derivatives
exist, the cross terms cancel in the derivative of the squared length, leaving
only the logarithmic derivative of the frequency.
-/

namespace OMA.S_arxiv_2212_05872

noncomputable def energy (u velocity frequency : ℝ → ℝ) (y : ℝ) : ℝ :=
  u y ^ 2 + (velocity y / frequency y) ^ 2

theorem main :
    ∀ (u velocity frequency : ℝ → ℝ) (y frequencyDeriv : ℝ),
    0 < frequency y →
    HasDerivAt u (velocity y) y →
    HasDerivAt velocity (-(frequency y ^ 2) * u y) y →
    HasDerivAt frequency frequencyDeriv y →
    HasDerivAt (energy u velocity frequency)
      (-2 * (frequencyDeriv / frequency y) * (velocity y / frequency y) ^ 2) y := by
  sorry

end OMA.S_arxiv_2212_05872
