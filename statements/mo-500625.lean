import Mathlib

/-!
# When is the domain of a closed operator T : X → Y Borel, if X and Y are Banach spaces?

Source: https://mathoverflow.net/questions/500625
Credit: @bufoproover

The source recalls that a closed operator on a separable Banach space has Borel
domain and notes that the domain and codomain need not belong to the same
Banach space. For a closed unbounded linear operator T : D(T) ⊆ X → Y between
Banach spaces, what happens when separability is dropped for X, for Y, or for
both? Where the conclusion fails, can a classical nonseparable space such as
L∞ occur in a counterexample?

The statement gives the Borel conclusion whenever Y is separable, whether or
not X is separable. For each of the other two cases it asks for a
counterexample with Y equal to L∞ of the natural numbers with counting measure,
the space of bounded scalar sequences indexed from zero. In the existential
clause, true means X is separable and false means X is nonseparable.

The scalar field is real or complex. The domain is a linear subspace with the
norm inherited from X, with no density requirement. Unbounded means that the
linear map on this subspace is not continuous. Closed means that the graph is
closed in X × Y, and Borel refers to the sigma algebra of the norm topology
on X.
-/

namespace OMA.S_mo_500625

open MeasureTheory TopologicalSpace

abbrev SequenceLInf (𝕜 : Type*) [NormedAddCommGroup 𝕜] :=
  ↥(Lp 𝕜 ⊤ (Measure.count : Measure ℕ))

theorem main : ∀ (𝕜 : Type*) [RCLike 𝕜],
    (∀ (X : Type*) (Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
        [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [CompleteSpace X] [CompleteSpace Y],
      SeparableSpace Y →
        ∀ T : X →ₗ.[𝕜] Y,
          T.IsClosed → ¬ Continuous (fun x : T.domain => T x) →
            @MeasurableSet X (borel X) (T.domain : Set X)) ∧
    (letI : Fact (1 ≤ (⊤ : ENNReal)) := ⟨le_top⟩
     ¬ SeparableSpace (SequenceLInf 𝕜) ∧
       ∀ s : Bool, ∃ (X : Type) (normX : NormedAddCommGroup X),
         letI := normX
         ∃ spaceX : NormedSpace 𝕜 X,
           letI := spaceX
           CompleteSpace X ∧ (SeparableSpace X ↔ s = true) ∧
             ∃ T : X →ₗ.[𝕜] SequenceLInf 𝕜,
               T.IsClosed ∧ ¬ Continuous (fun x : T.domain => T x) ∧
                 ¬ @MeasurableSet X (borel X) (T.domain : Set X)) := by
  sorry

end OMA.S_mo_500625
