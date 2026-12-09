import Mathlib

/-!
# Do there exist projective realcompact covers?

Source: https://mathoverflow.net/questions/164371
Credit: @SirMacke

Gleason: in the category of compact Hausdorff spaces, `p : EX → X` is a projective cover of `X`
if for any surjection `f : P → X` with `P` compact there is `p̄ : EX → P` with `f ∘ p̄ = p`, and
additionally, for `P = EX` and `f = p`, (any such) `p̄` is a homeomorphism.

Question: do we have projective covers in the category of realcompact spaces? That is: does every
realcompact space `X` have such a cover `p : EX → X` with `EX` realcompact, the lifting property
being required for every continuous surjection `f : P → X` from a realcompact space `P`?

Conventions.
* Realcompact (Hewitt): homeomorphic to a closed subspace of a power `ℝ^ι` of the real line
  (such a space is automatically Tychonoff). Mathlib has no definition, so we give this one.
  The index type lives in the same universe as the space, which loses nothing since one can always
  take `ι = C(X, ℝ)`.
* Morphisms are continuous maps; the cover map `p` is a continuous surjection (a cover of `X`;
  without surjectivity the empty space would trivially satisfy the two displayed conditions).
* "`p̄` is a homeomorphism" is read as: every continuous `q : EX → EX` with `p ∘ q = p` is a
  homeomorphism (as in Gleason's characterization of the projective cover).
* All spaces are taken in one universe `u`.
-/

namespace OMA.S_mo_164371

universe u

/-- Hewitt's realcompactness: `X` embeds as a closed subspace of a power of `ℝ`. -/
def IsRealcompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (ι : Type u) (e : X → (ι → ℝ)), Topology.IsClosedEmbedding e

/-- `p : E → X` is a projective cover of `X` in the category of realcompact spaces, in the sense
of the source. -/
def IsRealcompactProjectiveCover {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) : Prop :=
  IsRealcompact E ∧ Continuous p ∧ Function.Surjective p ∧
    (∀ (P : Type u) [TopologicalSpace P], IsRealcompact P →
      ∀ f : P → X, Continuous f → Function.Surjective f →
        ∃ q : E → P, Continuous q ∧ f ∘ q = p) ∧
    (∀ q : E → E, Continuous q → p ∘ q = p → ∃ h : E ≃ₜ E, ⇑h = q)

/-- Every realcompact space has a projective cover in the category of realcompact spaces. -/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X], IsRealcompact X →
      ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X), IsRealcompactProjectiveCover p := by
  sorry

end OMA.S_mo_164371
