import Mathlib

/-!
# Pro-objects of finite etale schemes and profinite-etale schemes

Source: https://mathoverflow.net/questions/231796

Let `S` be a connected scheme (not assumed Noetherian, quasi-compact, or quasi-separated), let
`I` be a nonempty directed set, let `D : Iᵒᵖ ⥤ Over S` be a projective system of finite etale
schemes over `S`, and let `X : Over S` be a finite etale scheme over `S`.

The question asks whether everything in the Noetherian discussion is correct and whether a
non-Noetherian connected base `S` can give an example where the canonical comparison map
`colim_{i ∈ I} Hom_{Sch/S}(C_i, X) → Hom_{Sch/S}(lim_{i ∈ I} C_i, X)` fails to be a bijection.

In fact, no such counterexample exists: for every connected scheme `S`, the inverse limit
`lim_{i ∈ I} C_i` exists in `Over S` (`HasLimit D`), and `yoneda.obj X` preserves the colimit
of `D.op` (`PreservesColimit D.op (yoneda.obj X)`), meaning that the canonical comparison
`colim_{i ∈ I} Hom_{Over S}(D.obj i, X) → Hom_{Over S}(lim D, X)` is always a bijection.
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace OMA.S_mo_231796

theorem main :
    ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
      {S : Scheme.{u}} [ConnectedSpace S]
      (D : Iᵒᵖ ⥤ Over S) [∀ i, IsFinite (D.obj i).hom] [∀ i, Etale (D.obj i).hom]
      (X : Over S) [IsFinite X.hom] [Etale X.hom],
      HasLimit D ∧ PreservesColimit D.op (yoneda.obj X) := by
  sorry

end OMA.S_mo_231796
