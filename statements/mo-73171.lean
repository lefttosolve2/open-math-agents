import Mathlib
/-! # The pullback presheaf and proper base change, Q2
https://mathoverflow.net/questions/73171

For the sheaf of all integer-valued functions with pointwise addition,
represent neighborhood-colimit elements by sections on open neighborhoods.
Equality after restriction to D is agreement on a common neighborhood of f(D).
-/
namespace OMA.S_mo_73171
open TopologicalSpace
structure Rep {X Y : Type} [TopologicalSpace Y] (f : X → Y) (V : Set X) where
  U : Opens Y
  covers : ∀ x ∈ V, f x ∈ U
  val : U → ℤ

def Agree {X Y : Type} [TopologicalSpace Y] {f : X → Y} {V W : Set X}
    (a : Rep f V) (b : Rep f W) (D : Set X) : Prop :=
  ∃ N : Opens Y, (∀ x ∈ D, f x ∈ N) ∧ ∃ (ha : N ≤ a.U) (hb : N ≤ b.U),
    ∀ y : N, a.val ⟨y, ha y.property⟩ = b.val ⟨y, hb y.property⟩

def Fails {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  Continuous f ∧ ∃ (V W : Opens X) (a : Rep f V) (b : Rep f W),
    Agree a b ((V : Set X) ∩ W) ∧ ¬ ∃ c : Rep f ((V : Set X) ∪ W),
      Agree c a V ∧ Agree c b W

/-- Both folding the real line and projecting the plane fail gluing. -/
theorem main : Fails (fun x : ℝ => x^2) ∧ Fails (Prod.fst : ℝ × ℝ → ℝ) := by sorry
end OMA.S_mo_73171
