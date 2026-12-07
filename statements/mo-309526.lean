import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Twisted Jacquet module of an irreducible smooth representation

Source: https://mathoverflow.net/questions/309526

Let `G` be a Hausdorff, totally disconnected, locally compact topological group, and let `(V, π)`
be an irreducible smooth complex representation of `G`. Given a closed normal subgroup `N` of `G`
and a smooth linear character `λ : N →* ℂˣ`, the twisted Jacquet module is the quotient
`V_λ = V / V(λ)` by `V(λ) = ⟨π(n)v - λ(n)v | v ∈ V, n ∈ N⟩_ℂ`, equipped with the induced action
of the stabilizer `Z_G(λ)` of `λ` under conjugation by `G`. This file formalizes the question of
whether every nonzero twisted Jacquet module `V_λ` is irreducible as a `Z_G(λ)`-module.
-/

namespace OMA.S_mo_309526

/-- A complex representation `(V, π)` of a topological group `G` is smooth if every vector has an
open stabilizer in `G`. -/
def IsSmoothRep {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) : Prop :=
  ∀ v : V, IsOpen {g : G | π g v = v}

/-- A complex representation `(V, π)` of a group `G` is irreducible if `V` is nontrivial and has
no `G`-invariant `ℂ`-subspaces other than `⊥` and `⊤`. -/
def IsIrreducibleRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ g : G, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤

/-- A linear character `λ : N →* ℂˣ` of a topological group `N` is smooth if its kernel is open
in `N`. -/
def IsSmoothChar {N : Type*} [Group N] [TopologicalSpace N] (lam : N →* ℂˣ) : Prop :=
  IsOpen {n : N | lam n = 1}

/-- The `ℂ`-subspace `V(λ) = ⟨π(n)v - λ(n)v | v ∈ V, n ∈ N⟩_ℂ`. -/
def twistedJacquetSubmodule {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (N : Subgroup G) (lam : N →* ℂˣ) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range fun p : N × V => π p.1.1 p.2 - ((lam p.1 : ℂˣ) : ℂ) • p.2)

/-- The twisted Jacquet space `V_λ = V / V(λ)`. -/
abbrev TwistedJacquet {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (N : Subgroup G) (lam : N →* ℂˣ) : Type _ :=
  V ⧸ twistedJacquetSubmodule π N lam

/-- The stabilizer `Z_G(λ)` of `λ` under conjugation by `G` on the normal subgroup `N`. -/
def charStabilizer {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (lam : N →* ℂˣ) : Subgroup G where
  carrier := {g : G | ∀ n : N, lam (MulAut.conjNormal g n) = lam n}
  one_mem' n := congrArg lam (DFunLike.congr_fun (map_one (MulAut.conjNormal (H := N))) n)
  mul_mem' {g h} hg hh n :=
    (congrArg lam (DFunLike.congr_fun (map_mul (MulAut.conjNormal (H := N)) g h) n)).trans
      ((hg (MulAut.conjNormal h n)).trans (hh n))
  inv_mem' {g} hg n :=
    (hg ((MulAut.conjNormal g)⁻¹ n)).symm.trans
      (congrArg lam (MulEquiv.apply_symm_apply (MulAut.conjNormal g) n))

/-- The induced representation of `Z_G(λ)` on the twisted Jacquet module `V_λ = V / V(λ)`. -/
def twistedJacquetRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (N : Subgroup G) [N.Normal] (lam : N →* ℂˣ) :
    Representation ℂ (charStabilizer N lam) (TwistedJacquet π N lam) where
  toFun g :=
    Submodule.mapQ (twistedJacquetSubmodule π N lam) (twistedJacquetSubmodule π N lam) (π g.1)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun p =>
        show π g.1 (π p.1.1 p.2 - ((lam p.1 : ℂˣ) : ℂ) • p.2) ∈
            twistedJacquetSubmodule π N lam from
          (show π g.1 (π p.1.1 p.2 - ((lam p.1 : ℂˣ) : ℂ) • p.2) =
              π (MulAut.conjNormal g.1 p.1).1 (π g.1 p.2) -
                ((lam (MulAut.conjNormal g.1 p.1) : ℂˣ) : ℂ) • π g.1 p.2 from
            (map_sub (π g.1) (π p.1.1 p.2) (((lam p.1 : ℂˣ) : ℂ) • p.2)).trans
              (congrArg₂ Sub.sub
                ((LinearMap.congr_fun (π.map_mul g.1 p.1.1).symm p.2).trans
                  ((congrArg (fun x => π x p.2) (inv_mul_cancel_right (g.1 * p.1.1) g.1).symm).trans
                    (LinearMap.congr_fun (π.map_mul (g.1 * p.1.1 * g.1⁻¹) g.1) p.2)))
                ((map_smul (π g.1) ((lam p.1 : ℂˣ) : ℂ) p.2).trans
                  (congrArg (fun u : ℂˣ => ((u : ℂˣ) : ℂ) • π g.1 p.2)
                    ((g.2 : ∀ n : N, lam (MulAut.conjNormal g.1 n) = lam n) p.1).symm)))) ▸
          Submodule.subset_span ⟨(MulAut.conjNormal g.1 p.1, π g.1 p.2), rfl⟩))
  map_one' :=
    LinearMap.ext fun q => Quotient.inductionOn' q fun v =>
      congrArg Submodule.Quotient.mk (LinearMap.congr_fun π.map_one v)
  map_mul' g h :=
    LinearMap.ext fun q => Quotient.inductionOn' q fun v =>
      congrArg Submodule.Quotient.mk (LinearMap.congr_fun (π.map_mul g.1 h.1) v)

/-- Is every nonzero twisted Jacquet module `V_λ` of an irreducible smooth complex representation
`(V, π)` of a Hausdorff, totally disconnected, locally compact group `G` irreducible as a
`Z_G(λ)`-module? -/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [TotallyDisconnectedSpace G] [LocallyCompactSpace G]
      (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ G V),
      IsSmoothRep π →
      IsIrreducibleRep π →
      ∀ (N : Subgroup G) [N.Normal],
        IsClosed (N : Set G) →
        ∀ (lam : N →* ℂˣ),
          IsSmoothChar lam →
          Nontrivial (TwistedJacquet π N lam) →
          IsIrreducibleRep (twistedJacquetRep π N lam) := by
  sorry

end OMA.S_mo_309526
