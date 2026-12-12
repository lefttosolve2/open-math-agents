import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Independent reflected paths need not imply independent paths
Source: https://mathoverflow.net/questions/116009
Construction due to Vincent Beffara, https://mathoverflow.net/a/131716.

Start with two independent Brownian paths. The only facts needed about
their laws are the fair sign of the first path at time one, invariance
of the second law under global negation and positive probability of a
positive value at one. Use the sign of the first path to orient the
second. The entire path law is preserved, not just individual marginals.
Consequently the new process is Brownian in law and the original absolute
paths are unchanged, but independence fails. No common filtration making
both paths Brownian is assumed. The construction is anticipative and
makes no such claim in the common-filtration setting.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OMA.S_mo_116009

def positiveAtOne : Set (ℝ → ℝ) := {w | 0 < w 1}

noncomputable def reflected (w : ℝ → ℝ) : ℝ → ℝ := fun t => |w t|

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ → ℝ),
    Measurable X → Measurable Y → IndepFun X Y P →
    P (X ⁻¹' positiveAtOne) = 1 / 2 → P (Y ⁻¹' positiveAtOne) ≠ 0 →
    P.map (fun ω => -Y ω) = P.map Y →
    ∃ Z : Ω → ℝ → ℝ, Measurable Z ∧ P.map Z = P.map Y ∧
      (∀ ω, reflected (Z ω) = reflected (Y ω)) ∧
      IndepFun (reflected ∘ X) (reflected ∘ Z) P ∧ ¬ IndepFun X Z P := by
  sorry

end OMA.S_mo_116009
