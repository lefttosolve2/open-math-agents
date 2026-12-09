import Mathlib

/-!
# A weakly Lindelöf determined Banach space without a copy of c₀

Source: https://mathoverflow.net/questions/66398
Credit: @xstreck1
-/

namespace OMA.S_mo_66398

open Set
open scoped ZeroAtInfty

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linearly dense subset countably supports every continuous linear functional. -/
def WeaklyLindelofDetermined : Prop :=
  ∃ D : Set E, Dense (Submodule.span ℝ D : Set E) ∧
    ∀ φ : E →L[ℝ] ℝ, {x ∈ D | φ x ≠ 0}.Countable

/-- On each open convex domain, the Gâteaux differentiability points of
every continuous convex function contain a relatively dense Gδ set. -/
def WeakAsplund : Prop :=
  ∀ (U : Set E) (f : E → ℝ), IsOpen U → ConvexOn ℝ U f → ContinuousOn f U →
    ∃ D : Set E, D ⊆ U ∧ IsGδ D ∧ U ⊆ closure D ∧
      ∀ x ∈ D, ∃ L : E →L[ℝ] ℝ, ∀ v, HasLineDerivAt ℝ f (L v) x v

/-- Here c₀ is the real space of sequences tending to zero, with the
supremum norm. Containment means a closed linearly isomorphic copy. -/
theorem main :
    ∃ (E : Type) (normed : NormedAddCommGroup E),
    letI := normed
    ∃ scalars : NormedSpace ℝ E,
    letI := scalars
    CompleteSpace E ∧ WeaklyLindelofDetermined E ∧ ¬ WeakAsplund E ∧
    ∀ F : Submodule ℝ E, IsClosed (F : Set E) → IsEmpty (C₀(ℕ, ℝ) ≃L[ℝ] F) := by
  sorry

end OMA.S_mo_66398
