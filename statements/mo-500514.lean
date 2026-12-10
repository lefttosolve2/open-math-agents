import Mathlib

namespace OMA.S_mo_500514

/-- Riemann's Removable Singularity Theorem: if `f : ℂ → ℂ` is complex-differentiable on a
punctured neighborhood `s \ {c}` and `f z - f c = o((z - c)⁻¹)` as `z → c` (`z ≠ c`),
then updating `f` at `c` with its limit yields a complex-differentiable function on `s`. -/
theorem main :
    ∀ {f : ℂ → ℂ} {s : Set ℂ} {c : ℂ},
      s ∈ nhds c → DifferentiableOn ℂ f (s \ {c}) →
      ((fun z => f z - f c) =o[nhdsWithin c {c}ᶜ] fun z => (z - c)⁻¹) →
      DifferentiableOn ℂ (Function.update f c ((nhdsWithin c {c}ᶜ).limUnder f)) s := by
  sorry

end OMA.S_mo_500514
