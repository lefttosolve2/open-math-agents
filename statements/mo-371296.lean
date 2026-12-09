import Mathlib

/-!
# MathOverflow 371296 — Cohomology and base change along proper birational maps over `𝔸¹`

Let `X --v--> Y --q--> 𝔸¹_k` be proper morphisms of schemes over a field `k` such that both `X`
and `Y` are flat over `𝔸¹_k` and `v` is birational. Question 3 of MO 371296 asks whether the
cohomology of `𝒪_X` along `v` commutes with base change in `𝔸¹_k`.

In degree `0` (`R⁰ v_* 𝒪_X = v_* 𝒪_X`), commuting with base change at every point `s ∈ 𝔸¹_k` over
every affine open `U ⊆ Y` means that the canonical base-change homomorphism
`Γ(X, v⁻¹(U)) ⊗_{Γ(𝔸¹_k, ⊤)} κ(s) → Γ(X_s, (p.fiberι s)⁻¹(v⁻¹(U)))` is bijective, where
`p = v ≫ q` and `X_s = p.fiber s`.
-/

namespace OMA.S_mo_371296

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

/-- The affine line `𝔸¹_k = Spec k[t]` over a field `k`. -/
noncomputable abbrev A1 (k : Type) [Field k] : Scheme.{0} :=
  Spec (CommRingCat.of (Polynomial k))

/-- Canonical base-change homomorphism in degree `0` for `v : X ⟶ Y` over `q : Y ⟶ 𝔸¹_k` at a
point `s : 𝔸¹_k` and an open `U : Y.Opens`, mapping
`Γ(X, v⁻¹(U)) ⊗_{Γ(𝔸¹_k, ⊤)} κ(s) → Γ((v ≫ q).fiber s, ((v ≫ q).fiberι s)⁻¹(v⁻¹(U)))`. -/
noncomputable def baseChangeMap0 {k : Type} [Field k] {X Y : Scheme.{0}}
    (v : X ⟶ Y) (q : Y ⟶ A1 k) (s : A1 k) (U : Y.Opens) :
    letI : Algebra Γ(A1 k, ⊤) Γ(X, v ⁻¹ᵁ U) :=
      ((v ≫ q).appLE ⊤ (v ⁻¹ᵁ U) le_top).hom.toAlgebra
    letI : Algebra Γ(A1 k, ⊤) ((A1 k).residueField s) :=
      (((A1 k).fromSpecResidueField s).appTop ≫
        (Scheme.ΓSpecIso ((A1 k).residueField s)).hom).hom.toAlgebra
    Γ(X, v ⁻¹ᵁ U) ⊗[Γ(A1 k, ⊤)] ((A1 k).residueField s) →+*
      Γ((v ≫ q).fiber s, ((v ≫ q).fiberι s) ⁻¹ᵁ (v ⁻¹ᵁ U)) :=
  let p := v ≫ q
  let W : X.Opens := v ⁻¹ᵁ U
  let Ws : (p.fiber s).Opens := (p.fiberι s) ⁻¹ᵁ W
  let toSec : Γ(A1 k, ⊤) ⟶ Γ(X, W) := p.appLE ⊤ W le_top
  let toRes : Γ(A1 k, ⊤) ⟶ (A1 k).residueField s :=
    ((A1 k).fromSpecResidueField s).appTop ≫
      (Scheme.ΓSpecIso ((A1 k).residueField s)).hom
  let resMap : Γ(X, W) ⟶ Γ(p.fiber s, Ws) := (p.fiberι s).app W
  let fibMap : (A1 k).residueField s ⟶ Γ(p.fiber s, Ws) :=
    (Scheme.ΓSpecIso ((A1 k).residueField s)).inv ≫
      (p.fiberToSpecResidueField s).appLE ⊤ Ws le_top
  letI : Algebra Γ(A1 k, ⊤) Γ(X, W) := toSec.hom.toAlgebra
  letI : Algebra Γ(A1 k, ⊤) ((A1 k).residueField s) := toRes.hom.toAlgebra
  letI : Algebra Γ(A1 k, ⊤) Γ(p.fiber s, Ws) := (toRes ≫ fibMap).hom.toAlgebra
  have hcomm : toSec ≫ resMap = toRes ≫ fibMap :=
    ((congrArg (toSec ≫ ·) (p.fiberι s).app_eq_appLE).trans
      (Scheme.Hom.appLE_comp_appLE (p.fiberι s) p ⊤ W Ws le_top le_rfl)).trans
      ((congrArg (fun f : p.fiber s ⟶ A1 k => f.appLE ⊤ Ws le_top) (p.fiber_fac s)).trans
        ((Scheme.Hom.appLE_comp_appLE (p.fiberToSpecResidueField s)
            ((A1 k).fromSpecResidueField s) ⊤ ⊤ Ws le_top le_top).symm.trans
          ((congrArg (· ≫ (p.fiberToSpecResidueField s).appLE ⊤ Ws le_top)
              ((A1 k).fromSpecResidueField s).app_eq_appLE.symm).trans
            (congrArg (fun f => ((A1 k).fromSpecResidueField s).appTop ≫ f)
              ((Category.id_comp _).symm.trans
                (congrArg (· ≫ (p.fiberToSpecResidueField s).appLE ⊤ Ws le_top)
                  (Scheme.ΓSpecIso ((A1 k).residueField s)).hom_inv_id.symm))))))
  let fAlg : Γ(X, W) →ₐ[Γ(A1 k, ⊤)] Γ(p.fiber s, Ws) :=
    { toRingHom := resMap.hom
      commutes' := fun r => congrArg (fun g : Γ(A1 k, ⊤) ⟶ Γ(p.fiber s, Ws) => g.hom r) hcomm }
  let gAlg : ((A1 k).residueField s) →ₐ[Γ(A1 k, ⊤)] Γ(p.fiber s, Ws) :=
    { toRingHom := fibMap.hom
      commutes' := fun _ => rfl }
  (Algebra.TensorProduct.lift fAlg gAlg (fun _ _ => Commute.all _ _)).toRingHom

/-- Question 3 of MO 371296 (in degree `0`): if `X --v--> Y --q--> 𝔸¹_k` are proper morphisms
with `v` birational and both `X` and `Y` flat over `𝔸¹_k`, does `v_* 𝒪_X` commute with base
change to every point `s ∈ 𝔸¹_k` over every affine open `U ⊆ Y`? -/
theorem main :
    ∀ (k : Type) [Field k] (X Y : Scheme.{0}) (v : X ⟶ Y) (q : Y ⟶ A1 k)
      [IsProper v] [IsProper q] [Flat q] [Flat (v ≫ q)],
      Scheme.BirationalOver v (𝟙 Y) →
      ∀ (s : A1 k) (U : Y.Opens), IsAffineOpen U →
        Function.Bijective (baseChangeMap0 v q s U) := by
  sorry

end OMA.S_mo_371296
