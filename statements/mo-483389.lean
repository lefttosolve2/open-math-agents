import Mathlib
/-! # A Suslin strong dual has cylindrical Borel structure
https://mathoverflow.net/questions/483389 -/
namespace OMA.S_mo_483389
open Set
theorem main : ∀ (V : Type*) [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (A : Set V) (v : ℕ → V), (∀ n, v n ∈ A) →
    Function.Injective (fun f : StrongDual ℝ V => fun n => f (v n)) →
    ∀ (P : Type*) [TopologicalSpace P] [PolishSpace P] (q : P → StrongDual ℝ V),
    Continuous q → Function.Surjective q →
    (∀ a ∈ A, Continuous (fun f : StrongDual ℝ V => f a)) →
    borel (StrongDual ℝ V) = ⨆ a : A, MeasurableSpace.comap (fun f : StrongDual ℝ V => f a.val) (borel ℝ) := by sorry
end OMA.S_mo_483389
