import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Profinite

/-!
# $L$-function of induced Galois representation

Source: https://mathoverflow.net/questions/295691
-/

namespace OMA.S_mo_295691

open scoped NumberField Pointwise Polynomial

noncomputable instance instNumberFieldIntermediate (L : Type*) [Field L] [NumberField L]
    (K : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L K] :
    NumberField K :=
  NumberField.of_module_finite L K

noncomputable instance instSMulCommClassGal (L : Type*) [Field L] :
    SMulCommClass (Gal(AlgebraicClosure L / L)) (𝓞 L) (𝓞 (AlgebraicClosure L)) where
  smul_comm g a b := Subtype.ext (
    (map_mul g (algebraMap L (AlgebraicClosure L) a.1) b.1).trans
      (congrArg (· * g b.1) (g.commutes a.1)))

noncomputable instance instSMulCommClassFixing (L : Type*) [Field L]
    (K : IntermediateField L (AlgebraicClosure L)) :
    SMulCommClass K.fixingSubgroup (𝓞 K) (𝓞 (AlgebraicClosure L)) where
  smul_comm h a b := Subtype.ext (
    (map_mul h.1 (algebraMap (↥K) (AlgebraicClosure L) a.1) b.1).trans
      (congrArg (· * h.1 b.1) (h.2 a.1)))

structure ContinuousRepresentation (G E V : Type*) [Group G] [TopologicalSpace G]
    [Semiring E] [AddCommMonoid V] [Module E V] [TopologicalSpace V] where
  action : G →* (V ≃ₗ[E] V)
  continuous_action : Continuous (fun gv : G × V => action gv.1 gv.2)

def indModule {L : Type*} [Field L] (K : IntermediateField L (AlgebraicClosure L))
    {E V : Type*} [Semiring E] [AddCommMonoid V] [Module E V]
    (ρ : K.fixingSubgroup →* (V ≃ₗ[E] V)) :
    Submodule E (Gal(AlgebraicClosure L / L) → V) where
  carrier := {f | ∀ (h : K.fixingSubgroup) (g : Gal(AlgebraicClosure L / L)),
    f (h.1 * g) = ρ h (f g)}
  zero_mem' _ _ := (map_zero _).symm
  add_mem' := fun ha hb h g => (congrArg₂ (· + ·) (ha h g) (hb h g)).trans (map_add _ _ _).symm
  smul_mem' := fun c _ ha h g =>
    (congrArg (c • ·) (ha h g)).trans (LinearEquiv.map_smul _ _ _).symm

noncomputable def indAction {L : Type*} [Field L] (K : IntermediateField L (AlgebraicClosure L))
    {E V : Type*} [Semiring E] [AddCommMonoid V] [Module E V]
    (ρ : K.fixingSubgroup →* (V ≃ₗ[E] V)) :
    Gal(AlgebraicClosure L / L) →* (indModule K ρ ≃ₗ[E] indModule K ρ) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.1 (x * g), fun h x =>
        Eq.trans (congrArg f.1 (mul_assoc h.1 x g)) (f.2 h (x * g))⟩
      invFun := fun f => ⟨fun x => f.1 (x * g⁻¹), fun h x =>
        Eq.trans (congrArg f.1 (mul_assoc h.1 x g⁻¹)) (f.2 h (x * g⁻¹))⟩
      left_inv := fun f => Subtype.ext (funext fun x =>
        congrArg f.1 (inv_mul_cancel_right x g))
      right_inv := fun f => Subtype.ext (funext fun x =>
        congrArg f.1 (mul_inv_cancel_right x g))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearEquiv.ext fun f => Subtype.ext (funext fun x => congrArg f.1 (mul_one x))
  map_mul' g₁ g₂ :=
    LinearEquiv.ext fun f => Subtype.ext (funext fun x => congrArg f.1 (mul_assoc x g₁ g₂).symm)

def IsGeomFrob (R : Type*) {B G : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G R B]
    (σ : G) (Q : Ideal B) : Prop :=
  IsArithFrobAt R σ⁻¹ Q

def invariantSubmodule {G E W : Type*} [Group G] [Semiring E] [AddCommMonoid W] [Module E W]
    (ρ : G →* (W ≃ₗ[E] W)) (I : Subgroup G) : Submodule E W where
  carrier := {w | ∀ u ∈ I, ρ u w = w}
  zero_mem' _ _ := map_zero _
  add_mem' := fun ha hb u hu => (map_add _ _ _).trans (congrArg₂ (· + ·) (ha u hu) (hb u hu))
  smul_mem' := fun c _ ha u hu =>
    (LinearEquiv.map_smul _ _ _).trans (congrArg (c • ·) (ha u hu))

def restrictNormalEnd {G E W : Type*} [Group G] [CommSemiring E] [AddCommMonoid W] [Module E W]
    (ρ : G →* (W ≃ₗ[E] W)) (I : Subgroup G) (σ : G)
    (hσ : ∀ u ∈ I, σ⁻¹ * u * σ ∈ I) :
    invariantSubmodule ρ I →ₗ[E] invariantSubmodule ρ I where
  toFun x := ⟨ρ σ x.1, fun u hu =>
    Eq.trans
      (congrArg (fun φ : W ≃ₗ[E] W => φ x.1) (map_mul ρ u σ).symm)
      (Eq.trans
        (congrArg (fun g => ρ g x.1)
          ((congrArg (· * σ) (mul_inv_cancel_left σ u)).symm.trans
            (mul_assoc σ (σ⁻¹ * u) σ)))
        (Eq.trans
          (congrArg (fun φ : W ≃ₗ[E] W => φ x.1) (map_mul ρ σ (σ⁻¹ * u * σ)))
          (congrArg (ρ σ) (x.2 (σ⁻¹ * u * σ) (hσ u hu)))))⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (LinearEquiv.map_smul _ _ _)

noncomputable def localLFactorPoly {R B G E W : Type*}
    [CommRing R] [CommRing B] [Algebra R B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G R B]
    [Field E] [AddCommGroup W] [Module E W]
    (ρ : G →* (W ≃ₗ[E] W)) (Q : Ideal B) [Q.IsPrime]
    (σ : G) (hσ : IsGeomFrob R σ Q) : E[X] :=
  let hconj : ∀ u ∈ Q.inertia G, σ⁻¹ * u * σ ∈ Q.inertia G := fun u hu x =>
    let hstab : σ ∈ MulAction.stabilizer G Q :=
      (Subgroup.inv_mem_iff (MulAction.stabilizer G Q)).mp (IsArithFrobAt.mem_stabilizer hσ)
    let heq : (σ⁻¹ * u * σ) • x - x = σ⁻¹ • (u • (σ • x) - σ • x) :=
      (congrArg₂ HSub.hSub
        ((mul_smul (σ⁻¹ * u) σ x).trans (mul_smul σ⁻¹ u (σ • x)))
        (inv_smul_smul σ x).symm).trans (smul_sub σ⁻¹ (u • (σ • x)) (σ • x)).symm
    heq ▸ (Ideal.mem_pointwise_smul_iff_inv_smul_mem (a := σ) (S := Q)).mp
      (hstab.symm ▸ hu (σ • x))
  let f := restrictNormalEnd ρ (Q.inertia G) σ hconj
  LinearMap.det (LinearMap.id - (Polynomial.X : E[X]) • f.baseChange E[X])

noncomputable def localLFactor {R B G E W : Type*}
    [CommRing R] [CommRing B] [Algebra R B] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R]
    [Group G] [MulSemiringAction G B] [SMulCommClass G R B]
    [Field E] [AddCommGroup W] [Module E W]
    (ρ : G →* (W ≃ₗ[E] W)) (p : Ideal R) (Q : Ideal B) [Q.IsPrime]
    (σ : G) (hσ : IsGeomFrob R σ Q) (ι : E →+* ℂ) (s : ℂ) : ℂ :=
  ((localLFactorPoly ρ Q σ hσ).map ι).eval ((Ideal.absNorm p : ℂ) ^ (-s))

theorem main :
    ∀ (L : Type) [Field L] [NumberField L]
      (K : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L K]
      (l : ℕ) [Fact l.Prime]
      (E : Type) [Field E] [Algebra (ℚ_[l]) E] [FiniteDimensional (ℚ_[l]) E]
        [TopologicalSpace E] [T2Space E] [IsTopologicalDivisionRing E]
      (V : Type) [AddCommGroup V] [Module E V] [FiniteDimensional E V] [TopologicalSpace V]
      (ρ : ContinuousRepresentation K.fixingSubgroup E V),
      FiniteDimensional E (indModule K ρ.action) ∧
      Continuous (fun gv : Gal(AlgebraicClosure L / L) × indModule K ρ.action =>
        indAction K ρ.action gv.1 gv.2) ∧
      ∀ (p : Ideal (𝓞 L)) [p.IsMaximal],
        (∃ (Q : Ideal (𝓞 (AlgebraicClosure L))) (_ : Q.IsPrime) (_ : Q.LiesOver p)
            (σ : Gal(AlgebraicClosure L / L)), IsGeomFrob (𝓞 L) σ Q) ∧
        (∀ P : p.primesOver (𝓞 K),
          ∃ (Q : Ideal (𝓞 (AlgebraicClosure L))) (_ : Q.IsPrime) (_ : Q.LiesOver P.1)
            (σ : K.fixingSubgroup), IsGeomFrob (𝓞 K) σ Q) ∧
        (∀ (Q : Ideal (𝓞 (AlgebraicClosure L))) [Q.IsPrime] [Q.LiesOver p]
            (σ : Gal(AlgebraicClosure L / L)) (hσ : IsGeomFrob (𝓞 L) σ Q)
            (Q' : p.primesOver (𝓞 K) → Ideal (𝓞 (AlgebraicClosure L)))
            (hQ'p : ∀ P, (Q' P).IsPrime) (hQ'o : ∀ P, (Q' P).LiesOver P.1)
            (σ' : p.primesOver (𝓞 K) → K.fixingSubgroup)
            (hσ' : ∀ P, IsGeomFrob (𝓞 K) (σ' P) (Q' P)),
          letI := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 K)
          letI := (Algebra.QuasiFinite.finite_primesOver (R := 𝓞 L) (S := 𝓞 K) p).fintype
          localLFactorPoly (indAction K ρ.action) Q σ hσ =
            ∏ P : p.primesOver (𝓞 K),
              (letI := hQ'p P
               localLFactorPoly ρ.action (Q' P) (σ' P) (hσ' P)).comp
                (Polynomial.X ^ P.1.inertiaDeg (𝓞 L)) ∧
          ∀ (ι : E →+* ℂ) (s : ℂ),
            localLFactor (indAction K ρ.action) p Q σ hσ ι s =
              ∏ P : p.primesOver (𝓞 K),
                (letI := hQ'p P
                 localLFactor ρ.action P.1 (Q' P) (σ' P) (hσ' P) ι s)) := by
  sorry

end OMA.S_mo_295691
