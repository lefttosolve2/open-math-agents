import Mathlib

/-!
# complex contour integral calculation after Möbius transformation

Source: https://mathoverflow.net/questions/143126
Credit: @marcusbuffett

The original integral has a logarithmic endpoint divergence. Its real
part already tends to positive infinity on truncating any sufficiently
short interval at the origin.
-/

open Filter
open scoped Topology

namespace OMA.S_mo_143126

noncomputable def numerator (α β σ L x : ℝ) : ℂ :=
  Complex.exp (((α : ℂ) - (x : ℂ) * β * Complex.I) / ((1 + x ^ 2 * σ ^ 2 : ℝ) : ℂ)) /
    ((Real.rpow (1 + x ^ 2 * σ ^ 2) L : ℝ) : ℂ)

noncomputable def integrand (α β σ L x : ℝ) : ℂ := numerator α β σ L x / (x : ℂ)

theorem main : ∀ α β σ L : ℝ, 0 < σ →
    ∃ δ : ℝ, 0 < δ ∧
      Tendsto (fun ε : ℝ ↦ ∫ x in ε..δ, (integrand α β σ L x).re) (𝓝[>] 0) atTop := by
  sorry

end OMA.S_mo_143126
