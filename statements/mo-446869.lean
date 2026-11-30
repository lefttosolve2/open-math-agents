import Mathlib

/-!
# Recovery of topological one-point compactification

MathOverflow question 446869 and Will Sawin's proposed construction in answer 446878.
https://mathoverflow.net/questions/446869#446878

For the condensed set represented by a locally compact Hausdorff space, the proposed
sections consist of an open subset of the profinite test space and compatible continuous
maps to the space on its clopen subsets. The claimed recovery of the usual one-point
compactification requires each such family to extend continuously by infinity.
-/

namespace OMA.S_mo_446869

theorem main :
    ∀ (S : Profinite.{0}) (X : Type) [TopologicalSpace X] [LocallyCompactSpace X]
      [T2Space X] (U : Set S), IsOpen U →
      ∀ (f : ∀ K : Set S, IsClopen K → K ⊆ U → C(↥K, X)),
      (∀ (K L : Set S) (hK : IsClopen K) (hL : IsClopen L)
        (hKU : K ⊆ U) (hLU : L ⊆ U) (hKL : K ⊆ L) (x : K),
        f K hK hKU x = f L hL hLU ⟨x, hKL x.property⟩) →
      ∃ g : C(S, OnePoint X),
        (∀ x ∉ U, g x = OnePoint.infty) ∧
        (∀ (K : Set S) (hK : IsClopen K) (hKU : K ⊆ U) (x : K),
          g x = ↑(f K hK hKU x)) := by
  sorry

end OMA.S_mo_446869
