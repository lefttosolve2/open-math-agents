import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Splitting for Subsequence of Automorphism Sequence for Algebraic Groups

MathOverflow question 160470 asks: let `G` be a split reductive algebraic group over a field `k`
with a split maximal torus `T`, and let `θ : G → G` be an automorphism with `θ(T) = T`. Writing
`Aut(G, θ)` for the automorphisms of `G` commuting with `θ`, `Inn(G, θ)` for the inner
automorphisms in `G^{ad}(k)` commuting with `θ`, and `Out(G, θ) = Aut(G, θ) / Inn(G, θ)`, does
the short exact sequence `1 → Inn(G, θ) → Aut(G, θ) → Out(G, θ) → 1` always admit a splitting
`s : Out(G, θ) → Aut(G, θ)` whose image consists of automorphisms preserving `T`?

Reference: https://mathoverflow.net/questions/160470
-/

namespace OMA.S_mo_160470

universe u

/-- An affine group scheme over a field `k`, given by its coordinate `k`-algebra `Coord` and its
functorial group structure on `R`-points `Coord →ₐ[k] R` for all commutative `k`-algebras `R`. -/
structure AffineGroupScheme (k : Type u) [Field k] where
  Coord : Type u
  commRing : CommRing Coord
  algebra : Algebra k Coord
  ptsGroup : ∀ (R : Type u) [CommRing R] [Algebra k R],
    @Group (@AlgHom k Coord R _ commRing.toSemiring _ algebra _)
  map_mul' : ∀ {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S)
    (x y : @AlgHom k Coord R _ commRing.toSemiring _ algebra _),
    @AlgHom.comp k Coord R S _ commRing.toSemiring _ _ algebra _ _ f
      (@HMul.hMul _ _ _ (@instHMul _ (ptsGroup R).toMul) x y) =
    @HMul.hMul _ _ _ (@instHMul _ (ptsGroup S).toMul)
      (@AlgHom.comp k Coord R S _ commRing.toSemiring _ _ algebra _ _ f x)
      (@AlgHom.comp k Coord R S _ commRing.toSemiring _ _ algebra _ _ f y)

instance instCoordCommRing {k : Type u} [Field k] (G : AffineGroupScheme.{u} k) :
    CommRing G.Coord := G.commRing

instance instCoordAlgebra {k : Type u} [Field k] (G : AffineGroupScheme.{u} k) :
    Algebra k G.Coord := G.algebra

/-- The type of `R`-points `G(R) = Hom_{k-Alg}(k[G], R)` of an affine `k`-group scheme `G`. -/
structure Points {k : Type u} [Field k] (G : AffineGroupScheme.{u} k)
    (R : Type u) [CommRing R] [Algebra k R] where
  hom : G.Coord →ₐ[k] R

instance instPointsGroup {k : Type u} [Field k] (G : AffineGroupScheme.{u} k)
    (R : Type u) [CommRing R] [Algebra k R] : Group (Points G R) :=
  let g := G.ptsGroup R
  { mul := fun x y => ⟨@HMul.hMul _ _ _ (@instHMul _ g.toMul) x.hom y.hom⟩
    one := ⟨@One.one _ g.toOne⟩
    inv := fun x => ⟨@Inv.inv _ g.toInv x.hom⟩
    mul_assoc := fun a b c =>
      congrArg Points.mk (@Semigroup.mul_assoc _ g.toSemigroup a.hom b.hom c.hom)
    one_mul := fun a => congrArg Points.mk (@MulOneClass.one_mul _ g.toMulOneClass a.hom)
    mul_one := fun a => congrArg Points.mk (@MulOneClass.mul_one _ g.toMulOneClass a.hom)
    inv_mul_cancel := fun a => congrArg Points.mk (@Group.inv_mul_cancel _ g a.hom) }

/-- Functorial pushforward `G(R) →* G(S)` along a `k`-algebra homomorphism `f : R →ₐ[k] S`. -/
def Points.map {k : Type u} [Field k] {G : AffineGroupScheme.{u} k}
    {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) : Points G R →* Points G S :=
  MonoidHom.mk' (fun x => ⟨f.comp x.hom⟩)
    (fun x y => congrArg Points.mk (G.map_mul' f x.hom y.hom))

/-- A closed `k`-subgroup scheme `H ≤ G`, cut out by an ideal `ideal ⊆ k[G]` whose `R`-points
form a subgroup of `G(R)` for every commutative `k`-algebra `R`. -/
structure ClosedSubgroup {k : Type u} [Field k] (G : AffineGroupScheme.{u} k) where
  ideal : Ideal G.Coord
  one_mem' : ∀ (R : Type u) [CommRing R] [Algebra k R],
    ideal ≤ RingHom.ker (1 : Points G R).hom.toRingHom
  mul_mem' : ∀ (R : Type u) [CommRing R] [Algebra k R] {x y : Points G R},
    ideal ≤ RingHom.ker x.hom.toRingHom → ideal ≤ RingHom.ker y.hom.toRingHom →
    ideal ≤ RingHom.ker (x * y).hom.toRingHom
  inv_mem' : ∀ (R : Type u) [CommRing R] [Algebra k R] {x : Points G R},
    ideal ≤ RingHom.ker x.hom.toRingHom → ideal ≤ RingHom.ker x⁻¹.hom.toRingHom

/-- The subgroup `H(R) ≤ G(R)` of `R`-points of a closed `k`-subgroup scheme `H ≤ G`. -/
def ClosedSubgroup.subgroup {k : Type u} [Field k] {G : AffineGroupScheme.{u} k}
    (H : ClosedSubgroup G) (R : Type u) [CommRing R] [Algebra k R] : Subgroup (Points G R) where
  carrier := { x | H.ideal ≤ RingHom.ker x.hom.toRingHom }
  one_mem' := H.one_mem' R
  mul_mem' := H.mul_mem' R
  inv_mem' := H.inv_mem' R

/-- Functorial pushforward `H(R) →* H(S)` on a closed subgroup scheme `H ≤ G`. -/
def ClosedSubgroup.map {k : Type u} [Field k] {G : AffineGroupScheme.{u} k}
    (H : ClosedSubgroup G) {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) : H.subgroup R →* H.subgroup S where
  toFun x := ⟨Points.map f x.1, fun a ha =>
    (show f (x.1.hom a) = 0 from (congrArg f (x.2 ha)).trans (map_zero f))⟩
  map_one' := Subtype.ext (map_one (Points.map f))
  map_mul' x y := Subtype.ext (map_mul (Points.map f) x.1 y.1)

/-- A closed `k`-subgroup scheme `H ≤ G` is trivial if it is cut out by the augmentation ideal
`ker(ε : k[G] → k)` of the identity section. -/
def ClosedSubgroup.IsTrivial {k : Type u} [Field k] {G : AffineGroupScheme.{u} k}
    (H : ClosedSubgroup G) : Prop :=
  H.ideal = RingHom.ker (1 : Points G k).hom.toRingHom

/-- A closed `k`-subgroup scheme `H ≤ G` is normal if `H(R)` is normal in `G(R)` for every
commutative `k`-algebra `R`. -/
def ClosedSubgroup.IsNormal {k : Type u} [Field k] {G : AffineGroupScheme.{u} k}
    (H : ClosedSubgroup G) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R], (H.subgroup R).Normal

/-- A closed `k`-subgroup scheme `H ≤ G` is unipotent if it admits a functorial group-scheme
monomorphism into the unitriangular matrix group `U_n ⊆ GL_n` for some `n : ℕ`. -/
def ClosedSubgroup.IsUnipotent {k : Type u} [Field k] {G : AffineGroupScheme.{u} k}
    (H : ClosedSubgroup G) : Prop :=
  ∃ (n : ℕ)
    (ρ : ∀ (R : Type u) [CommRing R] [Algebra k R],
      H.subgroup R →* Matrix.GeneralLinearGroup (Fin n) R),
    (∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) (x : H.subgroup R),
      (ρ S (H.map f x)).1 = (ρ R x).1.map f.toRingHom) ∧
    (∀ (R : Type u) [CommRing R] [Algebra k R], Function.Injective (ρ R)) ∧
    (∀ (R : Type u) [CommRing R] [Algebra k R] (x : H.subgroup R) (i j : Fin n),
      j ≤ i → (ρ R x).1 i j = if i = j then 1 else 0)

/-- A closed `k`-subgroup scheme `T ≤ G` is a split `k`-torus if it is functorially isomorphic
to `𝔾_{m, k}^r` (`R ↦ (Fin r → Rˣ)`) for some rank `r : ℕ`. -/
def ClosedSubgroup.IsSplitTorus {k : Type u} [Field k] {G : AffineGroupScheme.{u} k}
    (T : ClosedSubgroup G) : Prop :=
  ∃ (r : ℕ)
    (e : ∀ (R : Type u) [CommRing R] [Algebra k R], T.subgroup R ≃* (Fin r → Rˣ)),
    ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) (t : T.subgroup R) (i : Fin r),
      (e S (T.map f t) i : S) = f (e R t i : R)

/-- Restriction of a `K`-algebra hom `K ⊗[k] A →ₐ[K] R` to `A →ₐ[k] R`. -/
def restrictBaseChange {k K A R : Type u} [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] [Algebra K R] [IsScalarTower k K R]
    (x : TensorProduct k K A →ₐ[K] R) : A →ₐ[k] R :=
  (x.restrictScalars k).comp Algebra.TensorProduct.includeRight

/-- Extension of a `k`-algebra hom `A →ₐ[k] R` to `K ⊗[k] A →ₐ[K] R`. -/
noncomputable def liftBaseChange {k K A R : Type u} [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] [Algebra K R] [IsScalarTower k K R]
    (y : A →ₐ[k] R) : TensorProduct k K A →ₐ[K] R :=
  Algebra.TensorProduct.lift (Algebra.ofId K R) y (fun _ _ => Commute.all _ _)

/-- Equivalence `(K ⊗[k] G.Coord →ₐ[K] R) ≃ G(R)` for any commutative `K`-algebra `R`. -/
noncomputable def baseChangeEquiv {k K : Type u} [Field k] [Field K] [Algebra k K]
    (G : AffineGroupScheme.{u} k) (R : Type u) [CommRing R] [Algebra k R] [Algebra K R]
    [IsScalarTower k K R] : (TensorProduct k K G.Coord →ₐ[K] R) ≃ Points G R where
  toFun x := ⟨restrictBaseChange (k := k) (K := K) x⟩
  invFun y := liftBaseChange (k := k) (K := K) y.hom
  left_inv x := Algebra.TensorProduct.ext
    (AlgHom.ext fun c => ((AlgHom.commutes _ c).trans (x.commutes c).symm))
    (AlgHom.ext fun a =>
      (Algebra.TensorProduct.lift_tmul (Algebra.ofId K R) _
        (fun _ _ => Commute.all _ _) 1 a).trans
        ((congrArg (· * x (1 ⊗ₜ[k] a)) (map_one (Algebra.ofId K R))).trans
          (one_mul (x (1 ⊗ₜ[k] a)))))
  right_inv y := congrArg Points.mk (AlgHom.ext fun a =>
    (Algebra.TensorProduct.lift_tmul (Algebra.ofId K R) y.hom
      (fun _ _ => Commute.all _ _) 1 a).trans
      ((congrArg (· * y.hom a) (map_one (Algebra.ofId K R))).trans (one_mul (y.hom a))))

/-- Base change `G_K` of an affine `k`-group scheme `G` along a field extension `K / k`. -/
noncomputable def AffineGroupScheme.baseChange {k : Type u} [Field k]
    (G : AffineGroupScheme.{u} k) (K : Type u) [Field K] [Algebra k K] :
    AffineGroupScheme.{u} K where
  Coord := TensorProduct k K G.Coord
  commRing := inferInstance
  algebra := Algebra.TensorProduct.leftAlgebra
  ptsGroup := fun R _ _ =>
    letI : Algebra k R := RingHom.toAlgebra ((algebraMap K R).comp (algebraMap k K))
    letI : IsScalarTower k K R := IsScalarTower.of_algebraMap_eq' rfl
    (baseChangeEquiv (k := k) (K := K) G R).group
  map_mul' := fun {R S} _ _ _ _ f x y =>
    letI : Algebra k R := RingHom.toAlgebra ((algebraMap K R).comp (algebraMap k K))
    letI : IsScalarTower k K R := IsScalarTower.of_algebraMap_eq' rfl
    letI : Algebra k S := RingHom.toAlgebra ((algebraMap K S).comp (algebraMap k K))
    letI : IsScalarTower k K S := IsScalarTower.of_algebraMap_eq' rfl
    let fr : R →ₐ[k] S :=
      { f.toRingHom with commutes' := fun c => f.commutes (algebraMap k K c) }
    let xyR : Points G R :=
      ⟨restrictBaseChange (k := k) (K := K) x⟩ * ⟨restrictBaseChange (k := k) (K := K) y⟩
    let xyS : Points G S :=
      ⟨restrictBaseChange (k := k) (K := K) (f.comp x)⟩ *
        ⟨restrictBaseChange (k := k) (K := K) (f.comp y)⟩
    let hR := fun a : G.Coord =>
      (Algebra.TensorProduct.lift_tmul (Algebra.ofId K R) xyR.hom
        (fun _ _ => Commute.all _ _) 1 a).trans
        ((congrArg (· * xyR.hom a) (map_one (Algebra.ofId K R))).trans (one_mul (xyR.hom a)))
    let hS := fun a : G.Coord =>
      (Algebra.TensorProduct.lift_tmul (Algebra.ofId K S) xyS.hom
        (fun _ _ => Commute.all _ _) 1 a).trans
        ((congrArg (· * xyS.hom a) (map_one (Algebra.ofId K S))).trans (one_mul (xyS.hom a)))
    Algebra.TensorProduct.ext
      (AlgHom.ext fun c => (AlgHom.commutes _ c).trans (AlgHom.commutes _ c).symm)
      (AlgHom.ext fun a => (congrArg f (hR a)).trans
        ((AlgHom.congr_fun (G.map_mul' fr (restrictBaseChange (k := k) (K := K) x)
          (restrictBaseChange (k := k) (K := K) y)) a).trans (hS a).symm))

/-- Inclusion `k[G] →+* (G.baseChange K).Coord` for base change of ideals. -/
noncomputable def baseChangeInclude {k : Type u} [Field k] (G : AffineGroupScheme.{u} k)
    (K : Type u) [Field K] [Algebra k K] : G.Coord →+* (G.baseChange K).Coord :=
  (Algebra.TensorProduct.includeRight : G.Coord →ₐ[k] TensorProduct k K G.Coord).toRingHom

/-- Base change `H_K ≤ G_K` of a closed `k`-subgroup scheme `H ≤ G` along `K / k`. -/
noncomputable def ClosedSubgroup.baseChange {k : Type u} [Field k] {G : AffineGroupScheme.{u} k}
    (H : ClosedSubgroup G) (K : Type u) [Field K] [Algebra k K] :
    ClosedSubgroup (G.baseChange K) where
  ideal := Ideal.map (baseChangeInclude G K) H.ideal
  one_mem' := fun R _ _ =>
    letI : Algebra k R := RingHom.toAlgebra ((algebraMap K R).comp (algebraMap k K))
    letI : IsScalarTower k K R := IsScalarTower.of_algebraMap_eq' rfl
    let y := (1 : Points G R).hom
    Ideal.map_le_iff_le_comap.mpr fun a ha =>
      (show liftBaseChange (k := k) (K := K) y ((1 : K) ⊗ₜ[k] a) = 0 from
        ((Algebra.TensorProduct.lift_tmul (Algebra.ofId K R) y
          (fun _ _ => Commute.all _ _) 1 a).trans
          ((congrArg (· * y a) (map_one (Algebra.ofId K R))).trans (one_mul (y a)))).trans
          (H.one_mem' R ha))
  mul_mem' := fun R _ _ {x y} hx hy =>
    letI : Algebra k R := RingHom.toAlgebra ((algebraMap K R).comp (algebraMap k K))
    letI : IsScalarTower k K R := IsScalarTower.of_algebraMap_eq' rfl
    let rx : Points G R := ⟨restrictBaseChange (k := k) (K := K) x.hom⟩
    let ry : Points G R := ⟨restrictBaseChange (k := k) (K := K) y.hom⟩
    let z := (rx * ry).hom
    Ideal.map_le_iff_le_comap.mpr fun a ha =>
      (show liftBaseChange (k := k) (K := K) z ((1 : K) ⊗ₜ[k] a) = 0 from
        ((Algebra.TensorProduct.lift_tmul (Algebra.ofId K R) z
          (fun _ _ => Commute.all _ _) 1 a).trans
          ((congrArg (· * z a) (map_one (Algebra.ofId K R))).trans (one_mul (z a)))).trans
          (H.mul_mem' R (fun _ hb => hx (Ideal.mem_map_of_mem _ hb))
            (fun _ hb => hy (Ideal.mem_map_of_mem _ hb)) ha))
  inv_mem' := fun R _ _ {x} hx =>
    letI : Algebra k R := RingHom.toAlgebra ((algebraMap K R).comp (algebraMap k K))
    letI : IsScalarTower k K R := IsScalarTower.of_algebraMap_eq' rfl
    let rx : Points G R := ⟨restrictBaseChange (k := k) (K := K) x.hom⟩
    let z := rx⁻¹.hom
    Ideal.map_le_iff_le_comap.mpr fun a ha =>
      (show liftBaseChange (k := k) (K := K) z ((1 : K) ⊗ₜ[k] a) = 0 from
        ((Algebra.TensorProduct.lift_tmul (Algebra.ofId K R) z
          (fun _ _ => Commute.all _ _) 1 a).trans
          ((congrArg (· * z a) (map_one (Algebra.ofId K R))).trans (one_mul (z a)))).trans
          (H.inv_mem' R (fun _ hb => hx (Ideal.mem_map_of_mem _ hb)) ha))

/-- A closed `k`-subgroup scheme `T ≤ G` is a split maximal torus if `T` is a split `k`-torus and
over every algebraically closed field extension `K / k`, no torus `T' ≤ G_K` strictly contains
`T_K` (note that `T_K ⊆ T'` corresponds to `T'.ideal ≤ (T.baseChange K).ideal`). -/
def ClosedSubgroup.IsSplitMaximalTorus {k : Type u} [Field k] {G : AffineGroupScheme.{u} k}
    (T : ClosedSubgroup G) : Prop :=
  T.IsSplitTorus ∧
    ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (T' : ClosedSubgroup (G.baseChange K)),
      T'.IsSplitTorus → T'.ideal ≤ (T.baseChange K).ideal → T'.ideal = (T.baseChange K).ideal

/-- A pair `(G, T)` is a split reductive algebraic group with split maximal torus `T` over `k` if
`G` is smooth (of finite presentation) and geometrically integral over `k`, has trivial geometric
unipotent radical (every smooth connected normal unipotent closed subgroup scheme of `G_K` over an
algebraically closed extension `K / k` is trivial), and `T` is a split maximal torus of `G`. -/
def IsSplitReductive {k : Type u} [Field k] (G : AffineGroupScheme.{u} k)
    (T : ClosedSubgroup G) : Prop :=
  Algebra.Smooth k G.Coord ∧
    (∀ (K : Type u) [Field K] [Algebra k K], IsDomain (TensorProduct k K G.Coord)) ∧
    (∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (U : ClosedSubgroup (G.baseChange K)),
      Algebra.Smooth K ((G.baseChange K).Coord ⧸ U.ideal) →
      ConnectedSpace (PrimeSpectrum ((G.baseChange K).Coord ⧸ U.ideal)) →
      U.IsNormal → U.IsUnipotent → U.IsTrivial) ∧
    T.IsSplitMaximalTorus

/-- An automorphism of the affine `k`-group scheme `G`: a `k`-algebra automorphism `e` of `k[G]`
inducing a group automorphism `x ↦ x ∘ e⁻¹` on `G(R)` for every commutative `k`-algebra `R`. -/
structure GroupAut {k : Type u} [Field k] (G : AffineGroupScheme.{u} k) where
  algEquiv : G.Coord ≃ₐ[k] G.Coord
  act_mul' : ∀ (R : Type u) [CommRing R] [Algebra k R] (x y : Points G R),
    (Points.mk ((x * y).hom.comp algEquiv.symm.toAlgHom) : Points G R) =
      Points.mk (x.hom.comp algEquiv.symm.toAlgHom) *
        Points.mk (y.hom.comp algEquiv.symm.toAlgHom)

/-- Action of `φ ∈ Aut(G)` on `R`-points `G(R)`. -/
def GroupAut.act {k : Type u} [Field k] {G : AffineGroupScheme.{u} k}
    (φ : GroupAut G) (R : Type u) [CommRing R] [Algebra k R] : Points G R →* Points G R :=
  MonoidHom.mk' (fun x => ⟨x.hom.comp φ.algEquiv.symm.toAlgHom⟩) (φ.act_mul' R)

instance instGroupAutGroup {k : Type u} [Field k] (G : AffineGroupScheme.{u} k) :
    Group (GroupAut G) :=
  let extAut : ∀ {φ ψ : GroupAut G}, φ.algEquiv = ψ.algEquiv → φ = ψ := fun {φ ψ} h =>
    GroupAut.casesOn φ (fun e₁ h₁ => GroupAut.casesOn ψ (fun e₂ h₂ =>
      fun (he : e₁ = e₂) => Eq.rec (motive := fun e _ =>
        ∀ h', GroupAut.mk e₁ h₁ = GroupAut.mk e h') (fun _ => rfl) he h₂)) h
  { one := ⟨AlgEquiv.refl, fun _ _ _ _ _ => rfl⟩
    mul := fun φ ψ => ⟨ψ.algEquiv.trans φ.algEquiv, fun R _ _ x y =>
      (φ.act_mul' R ⟨x.hom.comp ψ.algEquiv.symm.toAlgHom⟩
        ⟨y.hom.comp ψ.algEquiv.symm.toAlgHom⟩).symm ▸
        congrArg (fun z : Points G R => (⟨z.hom.comp φ.algEquiv.symm.toAlgHom⟩ : Points G R))
          (ψ.act_mul' R x y)⟩
    inv := fun φ => ⟨φ.algEquiv.symm, fun R _ _ x y =>
      let x' : Points G R := ⟨x.hom.comp φ.algEquiv.toAlgHom⟩
      let y' : Points G R := ⟨y.hom.comp φ.algEquiv.toAlgHom⟩
      let hx : (⟨x'.hom.comp φ.algEquiv.symm.toAlgHom⟩ : Points G R) = x :=
        congrArg Points.mk (AlgHom.ext fun a => congrArg x.hom (φ.algEquiv.apply_symm_apply a))
      let hy : (⟨y'.hom.comp φ.algEquiv.symm.toAlgHom⟩ : Points G R) = y :=
        congrArg Points.mk (AlgHom.ext fun a => congrArg y.hom (φ.algEquiv.apply_symm_apply a))
      let hxy : (⟨(x' * y').hom.comp φ.algEquiv.symm.toAlgHom⟩ : Points G R) = x * y :=
        (φ.act_mul' R x' y').trans (congrArg₂ (· * ·) hx hy)
      (congrArg (fun z : Points G R =>
        (⟨z.hom.comp φ.algEquiv.toAlgHom⟩ : Points G R)) hxy.symm).trans
        (congrArg Points.mk (AlgHom.ext fun a =>
          congrArg (x' * y').hom (φ.algEquiv.symm_apply_apply a)))⟩
    mul_assoc := fun _ _ _ => extAut (AlgEquiv.ext fun _ => rfl)
    one_mul := fun _ => extAut (AlgEquiv.ext fun _ => rfl)
    mul_one := fun _ => extAut (AlgEquiv.ext fun _ => rfl)
    inv_mul_cancel := fun φ => extAut (AlgEquiv.ext fun a => φ.algEquiv.symm_apply_apply a) }

/-- An automorphism `φ ∈ Aut(G)` preserves a closed subgroup scheme `H ≤ G` (`φ(H) = H`). -/
def ClosedSubgroup.IsInvariant {k : Type u} [Field k] {G : AffineGroupScheme.{u} k}
    (H : ClosedSubgroup G) (φ : GroupAut G) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] (x : Points G R),
    x ∈ H.subgroup R ↔ φ.act R x ∈ H.subgroup R

/-- Predicate that `φ ∈ Aut(G)` lies in `Inn(G) = G^{ad}(k)`: over the algebraic closure `k̄`,
`φ` is given functorially by conjugation by a point `g ∈ G(k̄)`. -/
def IsInnerAut {k : Type u} [Field k] (G : AffineGroupScheme.{u} k) (φ : GroupAut G) : Prop :=
  ∃ g : Points G (AlgebraicClosure k),
    ∀ (S : Type u) [CommRing S] [Algebra k S]
      (ι : AlgebraicClosure k →ₐ[k] S) (x : Points G S),
      φ.act S x = Points.map ι g * x * (Points.map ι g)⁻¹

/-- The normal subgroup `Inn(G) = G^{ad}(k) ≤ Aut(G)` of inner automorphisms. -/
def innSubgroup {k : Type u} [Field k] (G : AffineGroupScheme.{u} k) :
    Subgroup (GroupAut G) where
  carrier := { φ | IsInnerAut G φ }
  one_mem' := ⟨1, fun _ _ _ ι x =>
    ((mul_one x).symm.trans (congrArg (· * 1) (one_mul x).symm)).trans
      (congrArg₂ (· * ·) (congrArg (· * x) (map_one (Points.map ι)).symm)
        (inv_one.symm.trans (congrArg Inv.inv (map_one (Points.map ι)).symm)))⟩
  mul_mem' := fun {_ φ₂} ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ =>
    ⟨g₁ * g₂, fun S _ _ ι x =>
      let u₁ := Points.map ι g₁
      let u₂ := Points.map ι g₂
      let hm : Points.map ι (g₁ * g₂) = u₁ * u₂ := map_mul (Points.map ι) g₁ g₂
      ((h₁ S ι (φ₂.act S x)).trans (congrArg (fun z => u₁ * z * u₁⁻¹) (h₂ S ι x))).trans
        (((congrArg (· * u₁⁻¹) ((mul_assoc u₁ (u₂ * x) u₂⁻¹).symm.trans
          (congrArg (· * u₂⁻¹) (mul_assoc u₁ u₂ x).symm))).trans
          ((mul_assoc (u₁ * u₂ * x) u₂⁻¹ u₁⁻¹).trans
            (congrArg ((u₁ * u₂ * x) * ·) (mul_inv_rev u₁ u₂).symm))).trans
          (hm.symm ▸ rfl))⟩
  inv_mem' := fun {φ} ⟨g, h⟩ =>
    ⟨g⁻¹, fun S _ _ ι x =>
      let y := φ⁻¹.act S x
      let u := Points.map ι g
      let hxy : φ.act S y = x :=
        congrArg Points.mk (AlgHom.ext fun a => congrArg x.hom (φ.algEquiv.apply_symm_apply a))
      let hy : u * y * u⁻¹ = x := (h S ι y).symm.trans hxy
      let hy' : y = u⁻¹ * x * u :=
        ((inv_mul_cancel_left u y).symm.trans
          (congrArg (u⁻¹ * ·) (eq_mul_of_mul_inv_eq hy))).trans (mul_assoc u⁻¹ x u).symm
      let hi : Points.map ι g⁻¹ = u⁻¹ := map_inv (Points.map ι) g
      hy'.trans (congrArg₂ (· * ·) (congrArg (· * x) hi.symm)
        ((inv_inv u).symm.trans (congrArg Inv.inv hi.symm)))⟩

instance instInnNormal {k : Type u} [Field k] (G : AffineGroupScheme.{u} k) :
    (innSubgroup G).Normal :=
  ⟨fun φ hφ ψ => Exists.elim hφ fun g h =>
    ⟨ψ.act (AlgebraicClosure k) g, fun S _ _ ι x =>
      let u := Points.map ι g
      let v := ψ.act S u
      let y := ψ⁻¹.act S x
      let hvu : Points.map ι (ψ.act (AlgebraicClosure k) g) = v := rfl
      let h1 : (ψ * φ * ψ⁻¹).act S x = ψ.act S (φ.act S y) := rfl
      let h2 : ψ.act S y = x :=
        congrArg Points.mk (AlgHom.ext fun a => congrArg x.hom (ψ.algEquiv.apply_symm_apply a))
      h1.trans ((congrArg (ψ.act S) (h S ι y)).trans
        (((map_mul (ψ.act S) (u * y) u⁻¹).trans
          (congrArg₂ (· * ·) ((map_mul (ψ.act S) u y).trans (congrArg (v * ·) h2))
            (map_inv (ψ.act S) u))).trans (hvu.symm ▸ rfl)))⟩⟩

/-- The subgroup `Aut(G, θ) ≤ Aut(G)` of automorphisms of `G` commuting with `θ`. -/
def AutTheta {k : Type u} [Field k] (G : AffineGroupScheme.{u} k) (θ : GroupAut G) :
    Subgroup (GroupAut G) where
  carrier := { φ | φ * θ = θ * φ }
  one_mem' := (one_mul θ).trans (mul_one θ).symm
  mul_mem' := fun {a b} (ha : a * θ = θ * a) (hb : b * θ = θ * b) =>
    ((mul_assoc a b θ).trans (congrArg (a * ·) hb)).trans
      (((mul_assoc a θ b).symm.trans (congrArg (· * b) ha)).trans (mul_assoc θ a b))
  inv_mem' := fun {a} (ha : a * θ = θ * a) =>
    (eq_inv_mul_of_mul_eq (((mul_assoc a θ a⁻¹).symm.trans (congrArg (· * a⁻¹) ha)).trans
      ((mul_assoc θ a a⁻¹).trans ((congrArg (θ * ·) (mul_inv_cancel a)).trans (mul_one θ))))).symm

/-- The normal subgroup `Inn(G, θ) = Inn(G) ∩ Aut(G, θ) ◁ Aut(G, θ)`. -/
def InnTheta {k : Type u} [Field k] (G : AffineGroupScheme.{u} k) (θ : GroupAut G) :
    Subgroup (AutTheta G θ) :=
  (innSubgroup G).subgroupOf (AutTheta G θ)

instance instInnThetaNormal {k : Type u} [Field k] (G : AffineGroupScheme.{u} k)
    (θ : GroupAut G) : (InnTheta G θ).Normal :=
  Subgroup.normal_subgroupOf

/-- The quotient group `Out(G, θ) = Aut(G, θ) / Inn(G, θ)`. -/
def OutTheta {k : Type u} [Field k] (G : AffineGroupScheme.{u} k) (θ : GroupAut G) : Type u :=
  AutTheta G θ ⧸ InnTheta G θ

instance instOutThetaGroup {k : Type u} [Field k] (G : AffineGroupScheme.{u} k)
    (θ : GroupAut G) : Group (OutTheta G θ) :=
  QuotientGroup.Quotient.group (InnTheta G θ)

/-- The canonical projection `Aut(G, θ) →* Out(G, θ)`. -/
def outThetaProj {k : Type u} [Field k] (G : AffineGroupScheme.{u} k) (θ : GroupAut G) :
    AutTheta G θ →* OutTheta G θ :=
  QuotientGroup.mk' (InnTheta G θ)

/-- Does the short exact sequence `1 → Inn(G, θ) → Aut(G, θ) → Out(G, θ) → 1` always admit a
splitting `s : Out(G, θ) →* Aut(G, θ)` whose image consists of automorphisms preserving `T`? -/
theorem main :
    ∀ (k : Type u) [Field k] (G : AffineGroupScheme.{u} k) (T : ClosedSubgroup G),
      IsSplitReductive G T →
      ∀ (θ : GroupAut G), T.IsInvariant θ →
        ∃ s : OutTheta G θ →* AutTheta G θ,
          (∀ c : OutTheta G θ, outThetaProj G θ (s c) = c) ∧
          (∀ c : OutTheta G θ, T.IsInvariant (s c).1) := by
  sorry

end OMA.S_mo_160470
