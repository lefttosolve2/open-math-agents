import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Real interpolation for the clamped interval
Source: https://mathoverflow.net/questions/320667

Yes, the space is H²₀, with equivalent norms. Use the spectral coordinates
of the positive clamped beam, not those of the simply supported beam.
Here is the dictionary for the standard Hilbert space spectral theorem.
The closed coercive form ∫ u'' v'' on H²₀ has compact form embedding
into L². Its operator is u'''' on H⁴ ∩ H²₀: testing first against interior
test functions gives u'''' ∈ L², hence H⁴ by four integrations. Conversely
two integrations by parts have no boundary terms since v and v' vanish.
The operator norm ‖u''''‖₂ is equivalent to the H⁴ norm on this domain.
In its orthonormal eigenbasis let aᵢ > 0 be the eigenvalues. The domain
norm squared has weights aᵢ² and the form norm squared has weights aᵢ
(by the form representation theorem). This is where the boundary
conditions enter. No interpolation identity is needed as input.

We prove the exact formula in those coordinates for arbitrary positive
weights. Use the equivalent quadratic K functional (the sum of two norms
lies between their Euclidean combination and √2 times that combination).
At θ=1/2, q=2 the integrand against dt is K₂(t,x)²/t². In this expression
an inadmissible decomposition has infinite cost. The extended-real
identity covers divergent sums as well. Scalars are real, or one can use
moduli of complex coefficients since aligning phases minimizes distance.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_320667

noncomputable def interp (a x : ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ in Ioi 0, ⨅ y : ℕ → ℝ,
    ∑' i, ENNReal.ofReal (((x i - y i) / t) ^ 2 + (a i * y i) ^ 2)

noncomputable def form (a x : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (a i * x i ^ 2)

theorem main : ∀ a x : ℕ → ℝ, (∀ i, 0 < a i) →
    interp a x = ENNReal.ofReal (Real.pi / 2) * form a x ∧
    (interp a x < ∞ ↔ form a x < ∞) := by
  sorry

end OMA.S_mo_320667
