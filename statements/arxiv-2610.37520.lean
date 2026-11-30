import Mathlib

/-!
# First-order identity for the heat-Fisher response

Gunhee Cho and Hyun Chul Jang,
*Statistical Uniformization of Surfaces by Heat-Kernel Fisher Information*,
Lemma 10.3, equation (10.6) and its right endpoint limit at zero.
https://arxiv.org/abs/2610.37520

The normalized closed-form response is written after cancelling the exponential
in front of the hyperbolic sine integral. Its derivative is expressed by the
difference of two explicit polynomials, one multiplied by an exponential.
-/

namespace OMA.S_arxiv_2610_37520

open Filter Topology

noncomputable def sinhIntegral (z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..z, dslope Real.sinh 0 s

def responseDenom (z : ℝ) : ℝ := z ^ 3 - z ^ 2 + 2 * z + 2

noncomputable def responseNum (z : ℝ) : ℝ :=
  Real.exp z * (z ^ 2 + 3) + Real.exp (-z) * ((z - 3) * (z + 1))

noncomputable def responsePrimitive (z : ℝ) : ℝ :=
  responseNum z / (2 * responseDenom z) - sinhIntegral z

noncomputable def responseSign (z : ℝ) : ℝ :=
  (2 * z ^ 4 + 2 * z ^ 3 + 2 * z ^ 2 + 4 * z + 1) -
    Real.exp (2 * z) * (2 * z ^ 3 - 4 * z ^ 2 + 2 * z + 1)

theorem main :
    Tendsto responsePrimitive (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∀ z : ℝ, 0 < z →
      HasDerivAt responsePrimitive
        (2 * Real.exp (-z) * responseSign z / (z * responseDenom z ^ 2)) z := by
  sorry

end OMA.S_arxiv_2610_37520
