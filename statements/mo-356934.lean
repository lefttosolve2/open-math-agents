import Mathlib
/-! # Colimits of weak Hausdorff k-spaces
https://mathoverflow.net/questions/356934

The walking parallel pair, with source in degree zero and target in degree one,
is direct Reedy with empty matching categories, hence has fibrant constants.
We ask for preservation on this shape, in terms of the two universal properties.
-/
namespace OMA.S_mo_356934

def K (X : Type) [TopologicalSpace X] : Prop := ∀ U : Set X, (∀ (A : Type) [TopologicalSpace A] [CompactSpace A] [T2Space A] (f : C(A,X)), IsOpen (f ⁻¹' U)) → IsOpen U

def WH (X : Type) [TopologicalSpace X] : Prop := ∀ (A : Type) [TopologicalSpace A] [CompactSpace A] [T2Space A] (f : C(A,X)), IsClosed (Set.range f)

def Factors {A B Q Y : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q] [TopologicalSpace Y] (f g : C(A,B)) (q : C(B,Q)) := ∀ h : C(B,Y), h.comp f = h.comp g → ∃! u : C(Q,Y), u.comp q = h

theorem main : ∀ (A B Q : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q], K A → WH A → K B → WH B → K Q → WH Q → ∀ (f g : C(A,B)) (q : C(B,Q)), Topology.IsClosedEmbedding f → Topology.IsClosedEmbedding g → q.comp f = q.comp g → (∀ (Y : Type) [TopologicalSpace Y], K Y → WH Y → Factors (Y := Y) f g q) → ∀ (Y : Type) [TopologicalSpace Y], K Y → Factors (Y := Y) f g q := by sorry
end OMA.S_mo_356934
