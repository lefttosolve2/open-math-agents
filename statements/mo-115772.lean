import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Raw stopping times for the integrated norm in filtering
Source: https://mathoverflow.net/questions/115772

Use the positive measure ν(ω)(ds) = ‖ĥ(s,ω)‖ ds on the observation
interval, extended by zero. Its cumulative mass is raw adapted by
progressive measurability and Tonelli. The only path integrability
required is almost sure finiteness through T. There is no assumption
of completeness or right continuity of the filtration.

The construction replaces the cumulative norm by the supremum of its
finite readings at strictly earlier rational times. On every good path
this leaves the entire function unchanged. On bad paths it prevents
an immediate jump from a finite value to infinity just after a time t
from making a stopping decision at t depend on future information.
This gives bounded raw localizers for the integrated norm, which also
controls the norm of the signed integral by the triangle inequality.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_115772

noncomputable def past (ν : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ q : {q : ℚ // (q : ℝ) < t},
    if ν (Iic (q.val : ℝ)) = ∞ then 0 else ν (Iic (q.val : ℝ))

noncomputable def stop (T : ℝ) (r : ℝ≥0∞) (ν : Measure ℝ) : ℝ :=
  sInf (insert T {t | 0 ≤ t ∧ r ≤ past ν t})

theorem main : ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ m) (ν : Ω → Measure ℝ)
    (T : ℝ), 0 ≤ T → (∀ ω, NullSingletonClass (ν ω)) →
    (∀ t, Measurable[F t] (fun ω => ν ω (Iic t))) →
    (∀ᵐ ω ∂P, ν ω (Iic T) ≠ ∞) →
    (∀ r : ℝ≥0∞, IsStoppingTime F (fun ω => (stop T r (ν ω) : WithTop ℝ))) ∧
    (∀ᵐ ω ∂P, ∀ r : ℝ≥0∞, ∀ t ∈ Ico (0 : ℝ) T,
      stop T r (ν ω) ≤ t ↔ r ≤ ν ω (Iic t)) := by
  sorry

end OMA.S_mo_115772
