import Mathlib

/-!
# Strong maximum principle for weak solutions

Lozio
Source https://mathoverflow.net/questions/179654 by LapLace, including
the clarification accepting an almost-everywhere formulation.

We state the negative answer to the whole-cylinder implication as the
existence of a counterexample already for the heat operator on an interval.
Here u_t - u_xx = f ≤ 0 in the weak sense. We require square-integrable
u, u_x, u_t and f, so in particular the example must belong to
L²(0,T;H¹) ∩ H¹(0,T;H⁻¹). The one-variable identities below test the
weak derivatives on almost every slice. The spatial equation is tested
after integrating by parts once. No boundary conditions were specified.

We require a continuous representative attaining its maximum on a
nonempty open interior set, and failure of constancy even almost everywhere.
This asks about constancy on the entire cylinder. The usual parabolic
conclusion restricted to times up to a maximizing time is a different claim.
-/

namespace OMA.S_mo_179654

open MeasureTheory Set

def cylinder (T : ℝ) : Set (ℝ × ℝ) := Ioo 0 T ×ˢ Ioo 0 1

/-- Weak derivative on (0,b) tested against C¹ functions with zero end values. -/
def WeakDeriv (b : ℝ) (v w : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = 0 → φ b = 0 →
    (∫ x in (0:ℝ)..b, v x * deriv φ x) = -(∫ x in (0:ℝ)..b, w x * φ x)

/-- Coordinates are time and space, in that order. -/
def WeakHeat (T : ℝ) (u ux ut f : ℝ × ℝ → ℝ) : Prop :=
  let μ := volume.restrict (cylinder T)
  MemLp u 2 μ ∧ MemLp ux 2 μ ∧ MemLp ut 2 μ ∧ MemLp f 2 μ ∧
  (∀ᵐ z ∂μ, f z ≤ 0) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T),
    WeakDeriv 1 (fun x => u (t,x)) (fun x => ux (t,x)) ∧
    WeakDeriv 1 (fun x => ux (t,x)) (fun x => ut (t,x) - f (t,x))) ∧
  (∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),
    WeakDeriv T (fun t => u (t,x)) (fun t => ut (t,x)))

theorem main :
    ∃ (T : ℝ) (u ux ut f : ℝ × ℝ → ℝ), 0 < T ∧
      ContinuousOn u (closure (cylinder T)) ∧ WeakHeat T u ux ut f ∧
      (∃ (M : ℝ) (U : Set (ℝ × ℝ)), IsOpen U ∧ U.Nonempty ∧ U ⊆ cylinder T ∧
        (∀ z ∈ cylinder T, u z ≤ M) ∧ ∀ z ∈ U, u z = M) ∧
      ¬ ∃ c : ℝ, ∀ᵐ z ∂volume.restrict (cylinder T), u z = c := by
  sorry

end OMA.S_mo_179654
