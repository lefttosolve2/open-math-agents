import Mathlib

/-!
# Involutions on the four-ball with a fixed arc

Source: https://mathoverflow.net/questions/386964

The source discussion treats the arc as the whole fixed set, with its endpoints on the
boundary. Smooth maps on the closed ball and on the closed parameter interval are represented
by smooth ambient extensions. All identities of disk maps are restricted to the closed ball.
-/

open scoped ContDiff

namespace OMA.S_mo_386964

abbrev E := EuclideanSpace ℝ (Fin 4)

def disk : Set E := Metric.closedBall 0 1

/-- The standard reflection fixes the fourth coordinate and negates the first three. -/
def standardReflection (x : E) : E :=
  WithLp.toLp 2 (fun i : Fin 4 => if i = 3 then x.ofLp i else -x.ofLp i)

def SmoothDiskMap (f : E → E) : Prop :=
  ContDiff ℝ ∞ f ∧ Set.MapsTo f disk disk

def HasFixedArc (f : E → E) : Prop :=
  ∃ γ : ℝ → E,
    ContDiff ℝ ∞ γ ∧
    Set.InjOn γ (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, deriv γ t ≠ 0) ∧
    γ 0 ∈ Metric.sphere 0 1 ∧ γ 1 ∈ Metric.sphere 0 1 ∧
    Set.MapsTo γ (Set.Ioo 0 1) (Metric.ball 0 1) ∧
    {x ∈ disk | f x = x} = γ '' Set.Icc 0 1

def SmoothlyConjugate (f g : E → E) : Prop :=
  ∃ h k : E → E,
    SmoothDiskMap h ∧ SmoothDiskMap k ∧
    Set.LeftInvOn k h disk ∧ Set.LeftInvOn h k disk ∧
    Set.EqOn (h ∘ f) (g ∘ h) disk

/-- The sign at the origin tests orientation on the connected interior of the disk. -/
theorem main :
    ∃ f : E → E,
      SmoothDiskMap f ∧
      Set.LeftInvOn f f disk ∧
      LinearMap.det (fderiv ℝ f 0).toLinearMap < 0 ∧
      HasFixedArc f ∧
      ¬ SmoothlyConjugate f standardReflection := by
  sorry

end OMA.S_mo_386964
