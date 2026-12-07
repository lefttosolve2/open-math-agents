import Mathlib

/-!
# Eigenspaces and covering relations of twisted involutions

Source: https://mathoverflow.net/questions/300822

Let `θ : G → G` be an involution of a complex connected reductive Lie group preserving a maximal
torus `T` and a Borel subgroup `B ⊇ T`. In terms of the induced finite reduced crystallographic
root pairing `P : RootPairing ι ℂ M N` between the dual Cartan subalgebra `M = 𝔱*` and the Cartan
subalgebra `N = 𝔱`, the base `b : P.Base` of simple roots determined by `B`, and the involutive
automorphism `θ : P.Aut` stabilizing `b.support`, the twisted involutions in the Weyl group
`W = P.weylGroup` are `{w ∈ W : θ · w = w⁻¹}` (where `θ · w = θ w θ⁻¹`), ordered by the induced
strong Bruhat order, and `E_-(w) ≤ 𝔱*` is the `(-1)`-eigenspace of `w θ` on `M = 𝔱*`.

Allen Knutson asks whether, for every covering relation `v ⋖ w` in the subposet of
twisted involutions, the quotient `E_-(w) / (E_-(w) ∩ E_-(v))` is `1`-dimensional.
-/

namespace OMA.S_mo_300822

/-- Product in the Weyl group `P.weylGroup` of a list of reflections indexed by `ι`. -/
noncomputable def simpleWordProd {ι M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) (l : List ι) : P.weylGroup :=
  (l.map (RootPairing.weylGroup.ofIdx P)).prod

/-- Coxeter length `ℓ(w)` of `w ∈ P.weylGroup` with respect to the simple reflections indexed by
`b.support`. -/
noncomputable def coxeterLength {ι M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) (b : P.Base) (w : P.weylGroup) : ℕ :=
  sInf {n : ℕ | ∃ l : List ι, (∀ i ∈ l, i ∈ b.support) ∧ simpleWordProd P l = w ∧ l.length = n}

/-- Single generating step of the strong Bruhat order on `P.weylGroup`: multiplication by a
reflection that strictly increases Coxeter length. -/
def BruhatStep {ι M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) (b : P.Base) (u u' : P.weylGroup) : Prop :=
  ∃ k : ι, u' = RootPairing.weylGroup.ofIdx P k * u ∧ coxeterLength P b u < coxeterLength P b u'

/-- Strong Bruhat order `v ≤ w` on the Weyl group `P.weylGroup` with respect to `b`. -/
def BruhatLE {ι M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) (b : P.Base) (v w : P.weylGroup) : Prop :=
  Relation.ReflTransGen (BruhatStep P b) v w

/-- Strict strong Bruhat relation `v < w` on `P.weylGroup`. -/
def BruhatLT {ι M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) (b : P.Base) (v w : P.weylGroup) : Prop :=
  BruhatLE P b v w ∧ v ≠ w

/-- A Weyl group element `w ∈ P.weylGroup` is a `θ`-twisted involution if `θ w θ⁻¹ = w⁻¹`. -/
def IsTwistedInvolution {ι M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) (θ : P.Aut) (w : P.weylGroup) : Prop :=
  θ * w.1 * θ⁻¹ = (w⁻¹).1

/-- `w` covers `v` (`v ⋖ w`) in the subposet of `P.weylGroup` consisting of `θ`-twisted
involutions under the strong Bruhat order. -/
def IsTwistedInvolutionCover {ι M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) (b : P.Base) (θ : P.Aut) (v w : P.weylGroup) : Prop :=
  IsTwistedInvolution P θ v ∧ IsTwistedInvolution P θ w ∧ BruhatLT P b v w ∧
    ¬ ∃ u : P.weylGroup, IsTwistedInvolution P θ u ∧ BruhatLT P b v u ∧ BruhatLT P b u w

/-- The `(-1)`-eigenspace `E_-(w) ≤ M` (`M = 𝔱*`) of `w θ`. -/
noncomputable def minusEigenspace {ι M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) (θ : P.Aut) (w : P.weylGroup) : Submodule ℂ M :=
  Module.End.eigenspace (RootPairing.Equiv.weightHom P (w.1 * θ)).toLinearMap (-1)

theorem main :
    ∀ {ι M N : Type*} [Finite ι]
      [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
      [AddCommGroup N] [Module ℂ N] [Module.Finite ℂ N]
      (P : RootPairing ι ℂ M N) [P.IsCrystallographic] [P.IsReduced]
      (b : P.Base) (θ : P.Aut),
      θ * θ = 1 →
      (∀ i ∈ b.support, θ.indexEquiv i ∈ b.support) →
      ∀ v w : P.weylGroup,
        IsTwistedInvolutionCover P b θ v w →
        Module.finrank ℂ
          (↥(minusEigenspace P θ w) ⧸
            (minusEigenspace P θ w ⊓ minusEigenspace P θ v).submoduleOf
              (minusEigenspace P θ w)) = 1 := by
  sorry

end OMA.S_mo_300822
