import Mathlib

/-!
# Extending a partially prescribed equivariant map

https://mathoverflow.net/questions/333984

For maps of sets between free group actions on manifolds, agreement on a prescribed
subset is possible precisely when the prescribed values are compatible on each orbit,
provided the connected components of the source and target neighborhoods are invariant.
The components must be invariant if they are to contain connected invariant neighborhoods,
as requested in the discussion.
-/

namespace OMA.S_mo_333984

theorem main :
    ∀ (G M N : Type*) [Group G] [MulAction G M] [MulAction G N]
      [TopologicalSpace M] [TopologicalSpace N] [LocallyConnectedSpace M] [LocallyConnectedSpace N]
      [ContinuousConstSMul G M] [ContinuousConstSMul G N],
    ∀ (_ : ∀ x : M, Function.Injective (fun g : G => g • x))
      (U₁ : Set M) (V₁ : Set N) (_ : IsOpen U₁) (_ : IsOpen V₁)
      (_ : IsConnected U₁) (_ : IsConnected V₁) (p : U₁) (q : V₁)
      (s₁ : U₁ → V₁) (A : Set M) (hA : A ⊆ U₁),
    (∃ (U : SubMulAction G M) (V : SubMulAction G N)
      (hU : U₁ ⊆ (U : Set M)) (_ : V₁ ⊆ (V : Set N)) (s : U →[G] V),
      IsOpen (U : Set M) ∧ IsOpen (V : Set N) ∧
      IsConnected (U : Set M) ∧ IsConnected (V : Set N) ∧
      ∀ x (hx : x ∈ A), (s ⟨x, hU (hA hx)⟩ : N) = (s₁ ⟨x, hA hx⟩ : N)) ↔
    ((∀ g : G, g • (p : M) ∈ connectedComponent (p : M)) ∧
     (∀ g : G, g • (q : N) ∈ connectedComponent (q : N)) ∧
     (∀ x (hx : x ∈ A) (g : G) (hg : g • x ∈ A),
      (s₁ ⟨g • x, hA hg⟩ : N) = g • (s₁ ⟨x, hA hx⟩ : N))) := by
  sorry

end OMA.S_mo_333984
