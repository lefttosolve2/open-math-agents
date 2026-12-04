import Mathlib

/-!
# MathOverflow 226484: Isolated Eigenvalue of `T` is also an isolated eigenvalue of `T̄`?

Source: https://mathoverflow.net/questions/226484
Credit: @YevhenDiachenko0

`Ω` is a compact metric space with its Borel σ-algebra, `T : C(Ω) → C(Ω)` (real continuous
functions, sup norm) is a bounded linear positive operator with a positive eigenvalue `lam` whose
eigenspace is one-dimensional and with `lam > sup {|β| : β ∈ σ(T) \ {lam}}`; `ν` is a Borel
probability measure with `‖T u‖_{L¹(ν)} ≤ lam ‖u‖_{L¹(ν)}` for continuous `u`, and `Tbar` is the
bounded operator on `L¹(ν)` extending `T` (continuous functions are dense in `L¹(ν)`, so this
extension is unique; we quantify over every bounded `Tbar` that agrees with `T` on `C(Ω)`).
The question asks whether `lam > sup {|β| : β ∈ σ(Tbar) \ {lam}}`.
Conventions: the spaces are real, as in the post, and `σ` is Mathlib's spectrum `spectrum ℝ`
of the operator in the algebra of bounded operators; the supremum is `sSup` on `ℝ`.
-/

namespace OMA.S_mo_226484

open MeasureTheory

theorem main :
    ∀ (Ω : Type) [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
      (T : C(Ω, ℝ) →L[ℝ] C(Ω, ℝ)) (lam : ℝ) (ν : Measure Ω) [IsProbabilityMeasure ν]
      (Tbar : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 ν),
      (∀ f : C(Ω, ℝ), 0 ≤ f → 0 ≤ T f) →
      0 < lam →
      Module.End.HasEigenvalue (T : C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ)) lam →
      sSup ((fun β : ℝ => |β|) '' (spectrum ℝ T \ {lam})) < lam →
      Module.finrank ℝ (Module.End.eigenspace (T : C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ)) lam) = 1 →
      (∀ u : C(Ω, ℝ), ∫ x, |T u x| ∂ν ≤ lam * ∫ x, |u x| ∂ν) →
      (∀ u : C(Ω, ℝ), Tbar (ContinuousMap.toLp (E := ℝ) 1 ν ℝ u) =
        ContinuousMap.toLp (E := ℝ) 1 ν ℝ (T u)) →
      sSup ((fun β : ℝ => |β|) '' (spectrum ℝ Tbar \ {lam})) < lam := by
  sorry

end OMA.S_mo_226484
