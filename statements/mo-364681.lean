import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Two conductor potentials and an unavoidable interior critical point
Source: https://mathoverflow.net/questions/364681
The author clarifies in the comments that existence is known and
asks about uniqueness and critical sets.

Use the compact connected smooth region X in the post. A is the outer
sphere at lower potential a and B the torus at b. They cannot be
homeomorphic (their fundamental groups differ). Use ordinary Dirichlet
existence for the smooth datum zero on A and one on B. Here H is the
space of harmonic functions, including constants, and we use the
maximum principle, strict interior bounds and the Hopf lemma.

We spell out the ODE input. If there are no critical points, integrate
grad u/|grad u|². The derivative of u along this field is one.
On the compact domain the field is smooth and bounded, so the flow
continues as long as the potential stays in the allowed interval:
the only possible exits are the two end levels, and Hopf gives
transversality there. Fixed-time continuity and reversal are the
usual continuous dependence and uniqueness for ODEs. From these
properties we construct an actual homeomorphism of boundary components,
contradicting their topology. Consequently a critical point is necessary,
independently of the knot and of the choice of distinct voltages.
-/

open Set
namespace OMA.S_mo_364681

theorem main : ∀ {X : Type} [TopologicalSpace X] (A B : Set X)
    (H : Set (X → ℝ)) (crit : (X → ℝ) → X → Prop)
    (a b : ℝ), a < b → IsEmpty (A ≃ₜ B) →
    (∃ h ∈ H, (∀ x ∈ A, h x = 0) ∧ (∀ x ∈ B, h x = 1)) →
    (∀ h ∈ H, ∀ c d : ℝ, (fun x => c + d*h x) ∈ H) →
    (∀ u ∈ H, ∀ v ∈ H, (∀ x ∈ A ∪ B, u x ≤ v x) → ∀ x, u x ≤ v x) →
    (∀ u ∈ H, (∀ x ∈ A, u x = a) → (∀ x ∈ B, u x = b) →
      (∀ x ∉ A ∪ B, a < u x ∧ u x < b) ∧ (∀ x ∈ A ∪ B, ¬crit u x)) →
    (∀ u ∈ H, (∀ x ∈ A, u x = a) → (∀ x ∈ B, u x = b) →
      (∀ x, ¬crit u x) → ∃ F : ℝ → X → X,
      ∀ t, ContinuousOn (F t) {x | a ≤ u x + t ∧ u x + t ≤ b} ∧
        ∀ x, a ≤ u x + t → u x + t ≤ b →
          u (F t x) = u x + t ∧ F (-t) (F t x) = x) →
    ∃ u ∈ H, (∀ x ∈ A, u x = a) ∧ (∀ x ∈ B, u x = b) ∧
      (∀ v ∈ H, (∀ x ∈ A, v x = a) → (∀ x ∈ B, v x = b) → v = u) ∧
      (∃ x ∉ A ∪ B, crit u x) := by
  sorry

end OMA.S_mo_364681
