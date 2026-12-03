import Mathlib

/-!
# Characterize pullback functors among copresheaf-pras

Source: https://mathoverflow.net/questions/365271
Credit: @pankajarm

What is stated:
We formalize Simon Henry's characterization of pullback functors `Δ_f : (C ⥤ Type) ⥤ (D ⥤ Type)`
among copresheaf parametric right adjoints (copresheaf-pras), together with the necessity of the
Cauchy-completeness (idempotent-completeness) hypothesis:
1. For every idempotent-complete small category `C` and small category `D`, a functor
   `F : (C ⥤ Type) ⥤ (D ⥤ Type)` is naturally isomorphic to the pullback (precomposition) functor
   `(whiskeringLeft D C Type).obj f` for some `f : D ⥤ C` if and only if `F` is both a left
   adjoint and a right adjoint.
2. Without the idempotent-completeness assumption on `C`, this characterization fails: there exist
   small categories `C, D` and a functor `F : (C ⥤ Type) ⥤ (D ⥤ Type)` that is both a left adjoint
   and a right adjoint, yet is not naturally isomorphic to `(whiskeringLeft D C Type).obj f` for
   any `f : D ⥤ C`.

Reading choices:
- Small categories `C, D` are taken at universe level `0` (`SmallCategory`), with copresheaf
  categories `C ⥤ Type` and `D ⥤ Type` in `Type 0`.
- Every right adjoint `F : (C ⥤ Type) ⥤ (D ⥤ Type)` is automatically a parametric right adjoint
  (and similarly any right adjoint `G` to `F` is automatically a parametric right adjoint), so
  inside the bicategory `pra` of copresheaf parametric right adjoints, the condition that `F` has
  a right adjoint in `pra` and a further left adjoint on global sections `pra(∅, C) ≃ (C ⥤ Type)`
  is equivalent to `F.IsLeftAdjoint ∧ F.IsRightAdjoint`.
- Cauchy completeness of a small category `C` (in the `Set`-enriched sense) is Mathlib's
  `CategoryTheory.IsIdempotentComplete C`.
- Pullback `Δ_f` is Mathlib's `(CategoryTheory.whiskeringLeft D C Type).obj f`.

Asks left out:
- Question 2 (characterizing `Π_f` among copresheaf-pras) is equivalent to Question 1 via the
  adjunction `Δ_f ⊣ Π_f`, as both the asker and the answer note; we formalize Question 1 directly.

How the source settles it:
For idempotent-complete `C`, any pullback `Δ_f` has left and right Kan extensions as left and right
adjoints; conversely, if `L ⊣ F ⊣ R`, then for each `d : D` the copresheaf `P_d = L(coyoneda d)`
has a colimit-preserving representable functor `Hom(P_d, -) ≅ (F -)(d)`, forcing `P_d` to be a
retract of a corepresentable `coyoneda c`, whose splitting in `C` yields `f : D ⥤ C` with
`F ≅ Δ_f`. Without idempotent completeness, taking `C` to be the single-object category of the
2-element idempotent monoid `{1, e}` (`e * e = e`) and `D = 1`, the fixed-point functor
`X ↦ {x ∈ X | e · x = x}` is both left and right adjoint to the constant functor, yet cannot be
isomorphic to `Δ_f` for any `f : D ⥤ C`.
-/

namespace OMA.S_mo_365271

open CategoryTheory

theorem main :
    (∀ (C D : Type) [SmallCategory C] [SmallCategory D] [IsIdempotentComplete C]
        (F : (C ⥤ Type) ⥤ (D ⥤ Type)),
      (∃ (f : D ⥤ C), Nonempty (F ≅ (Functor.whiskeringLeft D C Type).obj f)) ↔
        (F.IsLeftAdjoint ∧ F.IsRightAdjoint)) ∧
    (∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D)
        (F : (C ⥤ Type) ⥤ (D ⥤ Type)),
      F.IsLeftAdjoint ∧ F.IsRightAdjoint ∧
      ∀ (f : D ⥤ C), IsEmpty (F ≅ (Functor.whiskeringLeft D C Type).obj f)) := by
  sorry

end OMA.S_mo_365271
