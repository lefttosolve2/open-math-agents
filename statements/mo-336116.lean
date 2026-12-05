import Mathlib

/-! # The k-ification of the compact-open topology for weak Hausdorff compactly generated spaces
https://mathoverflow.net/questions/336116 -/
namespace OMA.S_mo_336116
open Set

def kTop {Z : Type} (t : TopologicalSpace Z) : TopologicalSpace Z where
  IsOpen S := ∀ (P : Type) [p : TopologicalSpace P] [CompactSpace P] [T2Space P]
    (g : P → Z), @Continuous _ _ p t g → IsOpen (g ⁻¹' S)
  isOpen_univ := by intros; exact isOpen_univ
  isOpen_inter := by intro S T h j P p c d g hg; exact (h P g hg).inter (j P g hg)
  isOpen_sUnion := by
    intro ss h P p c d g hg
    rw [preimage_sUnion]
    exact isOpen_biUnion fun S hS => h S hS P g hg

def WH (Z : Type) [TopologicalSpace Z] : Prop := ∀ (P : Type) [TopologicalSpace P]
  [CompactSpace P] [T2Space P] (g : C(P,Z)), IsClosed (range g)

def probeTop (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : TopologicalSpace C(X,Y) :=
  TopologicalSpace.generateFrom {S | ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
    (_ : T2Space P) (u : C(P,X)) (A : Set Y), IsOpen A ∧ S = {f : C(X,Y) | MapsTo (⇑f) (range u) A}}

theorem main : ∀ (X Y : Type) [tx : TopologicalSpace X] [ty : TopologicalSpace Y],
  kTop tx = tx → WH X → kTop ty = ty → WH Y →
  kTop (probeTop X Y) = kTop (ContinuousMap.compactOpen (X := X) (Y := Y)) := by sorry
end OMA.S_mo_336116
