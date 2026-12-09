import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Deformation of vector bundle on projective space with same Hilbert polynomial as multiple of
structure sheaf

Source: https://mathoverflow.net/questions/203547

Formalizes Steven Sam's question on MathOverflow 203547:
Let `E` be a vector bundle on projective space `P^n` over an algebraically closed field `k` whose
Hilbert polynomial equals that of `O^{rank(E)}`. Does there exist a vector bundle over
`P^n × Spec(R)` for some discrete valuation ring `R` (with residue field `k`) whose general fiber
is isomorphic to `O^{rank(E)}` and whose special fiber is isomorphic to `E`?

Conventions:
* Projective space `P^n_A` over a commutative ring `A` is covered by the `n + 1` standard affine
  charts `U_i = D_+(X_i) = Spec (ProjRing A n {i})`, where `ProjRing A n I` is the degree-0
  homogeneous Laurent polynomial ring regular on `⋂_{i ∈ I} D_+(X_i)`.
* A vector bundle of rank `r` on `P^n_A` (`ProjVectorBundle A n r`) is given by standard affine
  gluing data: Zariski-locally-free `ProjRing A n {i}`-modules `(M i).carrier` of constant rank
  `r`, with `ProjRing A n {i, j}`-linear transition isomorphisms `φ i j` satisfying the cocycle
  condition on triple overlaps `U_i ∩ U_j ∩ U_k`.
* `TwistedGlobalSections E m` is the `A`-module `H^0(P^n_A, E(m))` of global sections of the
  `m`-th Serre twist of `E`. By Serre vanishing, `E` has the same Hilbert polynomial as
  `O_{P^n_k}^r` if and only if `finrank_k H^0(P^n_k, E(m)) = r * Nat.choose (m + n) n` for all
  sufficiently large `m : ℕ`.
-/

namespace OMA.S_mo_203547

/-- Exponents of degree-0 homogeneous Laurent monomials on `P^n` regular on `⋂_{i ∈ I} D_+(X_i)`. -/
def DegZeroExp (n : ℕ) (I : Set (Fin (n + 1))) : AddSubmonoid (Fin (n + 1) → ℤ) where
  carrier := {e | (∑ k : Fin (n + 1), e k) = 0 ∧ ∀ k : Fin (n + 1), k ∉ I → 0 ≤ e k}
  add_mem' ha hb :=
    ⟨(Finset.sum_add_distrib.trans (congrArg₂ (· + ·) ha.1 hb.1)).trans (add_zero 0),
     fun k hk => add_nonneg (ha.2 k hk) (hb.2 k hk)⟩
  zero_mem' := ⟨Finset.sum_const_zero, fun _ _ => le_refl 0⟩

/-- Coordinate ring `𝒪_{P^n_A}(⋂_{i ∈ I} D_+(X_i))`. -/
abbrev ProjRing (A : Type) [CommRing A] (n : ℕ) (I : Set (Fin (n + 1))) : Type :=
  AddMonoidAlgebra A (DegZeroExp n I)

/-- Inclusion of exponent monoids for `I ⊆ J`. -/
def degZeroIncl {n : ℕ} {I J : Set (Fin (n + 1))} (h : I ⊆ J) :
    DegZeroExp n I →+ DegZeroExp n J where
  toFun e := ⟨e.1, e.2.1, fun k hk => e.2.2 k (fun hkI => hk (h hkI))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction ring homomorphism `𝒪(U_I) → 𝒪(U_J)` for `I ⊆ J`. -/
noncomputable def projRes (A : Type) [CommRing A] {n : ℕ} {I J : Set (Fin (n + 1))} (h : I ⊆ J) :
    ProjRing A n I →+* ProjRing A n J :=
  AddMonoidAlgebra.mapDomainRingHom A (degZeroIncl h)

/-- Restriction `𝒪(U_i) → 𝒪(U_i ∩ U_j)`. -/
noncomputable def projResLeft (A : Type) [CommRing A] {n : ℕ} (i j : Fin (n + 1)) :
    ProjRing A n {i} →+* ProjRing A n {i, j} :=
  projRes A (fun _ h => Or.inl h)

/-- Restriction `𝒪(U_j) → 𝒪(U_i ∩ U_j)`. -/
noncomputable def projResRight (A : Type) [CommRing A] {n : ℕ} (i j : Fin (n + 1)) :
    ProjRing A n {j} →+* ProjRing A n {i, j} :=
  projRes A (fun _ h => Or.inr h)

/-- Base-change ring homomorphism `𝒪_{P^n_A}(U_I) → 𝒪_{P^n_B}(U_I)` along `ψ : A →+* B`. -/
noncomputable def projBaseChange {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B)
    (n : ℕ) (I : Set (Fin (n + 1))) : ProjRing A n I →+* ProjRing B n I :=
  AddMonoidAlgebra.mapRingHom (DegZeroExp n I) ψ

/-- Scalar inclusion `A →+* ProjRing A n I`. -/
noncomputable def projConst (A : Type) [CommRing A] (n : ℕ) (I : Set (Fin (n + 1))) :
    A →+* ProjRing A n I :=
  AddMonoidAlgebra.singleZeroRingHom

/-- Exponent of `X_j / X_i` in `DegZeroExp n {i, j}`. -/
def ratioExp {n : ℕ} (j i : Fin (n + 1)) : DegZeroExp n ({i, j} : Set (Fin (n + 1))) :=
  ⟨fun k => (if k = j then (1 : ℤ) else 0) - (if k = i then (1 : ℤ) else 0),
   (Finset.sum_sub_distrib (s := Finset.univ)
     (f := fun k => if k = j then (1 : ℤ) else 0)
     (g := fun k => if k = i then (1 : ℤ) else 0)).trans
     ((congrArg₂ (· - ·)
       ((Finset.sum_ite_eq' Finset.univ j (fun _ => (1 : ℤ))).trans (if_pos (Finset.mem_univ j)))
       ((Finset.sum_ite_eq' Finset.univ i (fun _ => (1 : ℤ))).trans
         (if_pos (Finset.mem_univ i)))).trans
       (sub_self 1)),
   fun k hk =>
     if hkj : k = j then
       False.elim (hk (Or.inr hkj))
     else if hki : k = i then
       False.elim (hk (Or.inl hki))
     else
       sub_nonneg.mpr ((if_neg hki).trans_le ((if_neg hkj).symm ▸ le_refl 0))⟩

/-- `X_j / X_i` as a unit of `ProjRing A n {i, j}`. -/
noncomputable def ratioUnit (A : Type) [CommRing A] {n : ℕ} (j i : Fin (n + 1)) :
    (ProjRing A n ({i, j} : Set (Fin (n + 1))))ˣ where
  val := AddMonoidAlgebra.single (ratioExp j i) (1 : A)
  inv := AddMonoidAlgebra.single ⟨(ratioExp i j).1, (ratioExp i j).2.1,
    fun k hk => (ratioExp i j).2.2 k (fun h => hk h.symm)⟩ (1 : A)
  val_inv :=
    (AddMonoidAlgebra.single_mul_single (ratioExp j i) _ (1 : A) (1 : A)).trans
      ((congrArg₂ AddMonoidAlgebra.single
        (Subtype.ext (funext fun _ => (sub_add_sub_cancel' _ _ _).trans (sub_self _)))
        (mul_one 1)).trans rfl)
  inv_val :=
    (AddMonoidAlgebra.single_mul_single _ (ratioExp j i) (1 : A) (1 : A)).trans
      ((congrArg₂ AddMonoidAlgebra.single
        (Subtype.ext (funext fun _ => (sub_add_sub_cancel' _ _ _).trans (sub_self _)))
        (mul_one 1)).trans rfl)

/-- Wrapper viewing `S` as an `(R, S)`-bimodule via an explicit ring homomorphism `f : R →+* S`. -/
def AsAlg {R S : Type} [CommRing R] [CommRing S] (_f : R →+* S) : Type := S

instance asAlgCommRing {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    CommRing (AsAlg f) :=
  inferInstanceAs (CommRing S)

instance asAlgAlgebra {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    Algebra R (AsAlg f) :=
  f.toAlgebra

instance asAlgModuleS {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    Module S (AsAlg f) :=
  inferInstanceAs (Module S S)

instance asAlgSMulComm {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    SMulCommClass R S (AsAlg f) :=
  ⟨fun r s (x : S) => mul_left_comm (f r) s x⟩

/-- Conversion from `S` to `AsAlg f`. -/
def toAsAlg {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : S) : AsAlg f := s

/-- Conversion from `AsAlg f` to `S`. -/
def ofAsAlg {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (s : AsAlg f) : S := s

/-- Extension of scalars `S ⊗_R M` along a ring homomorphism `f : R →+* S`. -/
abbrev ExtScalar {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Type) [AddCommGroup M] [Module R M] : Type :=
  TensorProduct R (AsAlg f) M

/-- Elementary tensor `s ⊗ₜ m` in `ExtScalar f M`. -/
noncomputable def extTmul {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {M : Type} [AddCommGroup M] [Module R M] (s : S) (m : M) : ExtScalar f M :=
  TensorProduct.tmul R (toAsAlg f s) m

/-- Universal `S`-linear map `ExtScalar f M →ₗ[S] N` from an `f`-semilinear map `φ : M →ₛₗ[f] N`. -/
noncomputable def extLift {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (φ : M →ₛₗ[f] N) : ExtScalar f M →ₗ[S] N :=
  let _ : Algebra R S := f.toAlgebra
  let _ : Module R N := Module.compHom N f
  let _ : IsScalarTower R S N := ⟨fun r s x => mul_smul (f r) s x⟩
  let _ : IsScalarTower R S (AsAlg f) := ⟨fun r s (x : S) => mul_assoc (f r) s x⟩
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s =>
        { toFun := fun m => ofAsAlg s • φ m
          map_add' := fun x y => (congrArg (ofAsAlg s • ·) (φ.map_add x y)).trans (smul_add _ _ _)
          map_smul' := fun r x =>
            (congrArg (ofAsAlg s • ·) (map_smulₛₗ φ r x)).trans
              (smul_comm (ofAsAlg s) (f r) (φ x)) }
      map_add' := fun s₁ s₂ => LinearMap.ext fun m => add_smul (ofAsAlg s₁) (ofAsAlg s₂) (φ m)
      map_smul' := fun t s => LinearMap.ext fun m => mul_smul t (ofAsAlg s) (φ m) }

/-- Semilinear extension `ExtScalar f M →ₛₗ[g] ExtScalar h M` when `g.comp f = h`. -/
noncomputable def extChangeRing {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (h : R →+* T) (hcomp : g.comp f = h)
    (M : Type) [AddCommGroup M] [Module R M] :
    ExtScalar f M →ₛₗ[g] ExtScalar h M :=
  let _ : Module S (ExtScalar h M) := Module.compHom (ExtScalar h M) g
  let L : ExtScalar f M →ₗ[S] ExtScalar h M :=
    extLift f
      { toFun := fun m => extTmul h 1 m
        map_add' := fun x y => TensorProduct.tmul_add (R := R) (toAsAlg h 1) x y
        map_smul' := fun r x =>
          (TensorProduct.tmul_smul (R := R) r (toAsAlg h 1) x).trans
            ((congrArg (fun c : AsAlg h => TensorProduct.tmul R c x)
              ((mul_one (h r)).trans
                ((congrArg (fun k : R →+* T => k r) hcomp.symm).trans
                  (mul_one (g (f r))).symm))).trans
              (TensorProduct.smul_tmul' (R := R) (g (f r)) (toAsAlg h 1) x).symm) }
  { toFun := L
    map_add' := L.map_add
    map_smul' := L.map_smul }

/-- Zariski-locally-free `R`-module of constant rank `r` on `Spec R`. -/
def IsLocallyFreeRank (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    (r : ℕ) : Prop :=
  ∀ (p : Ideal R), p.IsPrime →
    ∃ f : R, f ∉ p ∧
      Nonempty (ExtScalar (algebraMap R (Localization.Away f)) M ≃ₗ[Localization.Away f]
        (Fin r → Localization.Away f))

/-- Bundled module over a commutative ring `R` for affine chart data. -/
structure ChartMod (R : Type) [CommRing R] where
  carrier : Type
  instAdd : AddCommGroup carrier
  instMod : Module R carrier

instance chartModAdd {R : Type} [CommRing R] (M : ChartMod R) : AddCommGroup M.carrier :=
  M.instAdd

instance chartModMod {R : Type} [CommRing R] (M : ChartMod R) : Module R M.carrier :=
  M.instMod

/-- Lift a transition map on `U_I` to `U_K` for `I ⊆ K`. -/
noncomputable def liftTransition {A : Type} [CommRing A] {n : ℕ} {I K : Set (Fin (n + 1))}
    {i j : Fin (n + 1)} (hi : ({i} : Set (Fin (n + 1))) ⊆ I)
    (hj : ({j} : Set (Fin (n + 1))) ⊆ I) (hIK : I ⊆ K)
    {Mi Mj : Type} [AddCommGroup Mi] [Module (ProjRing A n {i}) Mi]
    [AddCommGroup Mj] [Module (ProjRing A n {j}) Mj]
    (φ : ExtScalar (projRes A hj) Mj →ₗ[ProjRing A n I] ExtScalar (projRes A hi) Mi) :
    ExtScalar (projRes A (hj.trans hIK)) Mj →ₗ[ProjRing A n K]
      ExtScalar (projRes A (hi.trans hIK)) Mi :=
  let inc : ExtScalar (projRes A hi) Mi →ₛₗ[projRes A hIK]
      ExtScalar (projRes A (hi.trans hIK)) Mi :=
    extChangeRing (projRes A hi) (projRes A hIK) (projRes A (hi.trans hIK))
      (AddMonoidAlgebra.mapDomainRingHom_comp (degZeroIncl hIK) (degZeroIncl hi)).symm Mi
  extLift (projRes A (hj.trans hIK))
    { toFun := fun m => inc (φ (extTmul (projRes A hj) 1 m))
      map_add' := fun x y =>
        (congrArg (fun z => inc (φ z)) (TensorProduct.tmul_add (R := ProjRing A n {j})
          (toAsAlg (projRes A hj) 1) x y)).trans
          ((congrArg inc (φ.map_add _ _)).trans (inc.map_add _ _))
      map_smul' := fun r x =>
        (congrArg (fun z => inc (φ z))
          ((TensorProduct.tmul_smul (R := ProjRing A n {j}) r (toAsAlg (projRes A hj) 1) x).trans
            (TensorProduct.smul_tmul' (R := ProjRing A n {j})
              (projRes A hj r) (toAsAlg (projRes A hj) 1) x).symm)).trans
          ((congrArg inc (φ.map_smul _ _)).trans
            ((map_smulₛₗ inc (projRes A hj r) (φ (extTmul (projRes A hj) 1 x))).trans
              (congrArg (· • inc (φ (extTmul (projRes A hj) 1 x)))
                (congrArg (fun f : ProjRing A n {j} →+* ProjRing A n K => f r)
                  (AddMonoidAlgebra.mapDomainRingHom_comp
                    (degZeroIncl hIK) (degZeroIncl hj)).symm)))) }

/-- A vector bundle of rank `r` on `P^n_A` given by gluing data on the standard affine cover. -/
structure ProjVectorBundle (A : Type) [CommRing A] (n r : ℕ) where
  M : ∀ i : Fin (n + 1), ChartMod (ProjRing A n {i})
  locallyFree : ∀ i, IsLocallyFreeRank (ProjRing A n {i}) (M i).carrier r
  φ : ∀ i j : Fin (n + 1),
    ExtScalar (projResRight A i j) (M j).carrier ≃ₗ[ProjRing A n {i, j}]
      ExtScalar (projResLeft A i j) (M i).carrier
  φ_self : ∀ (i : Fin (n + 1)) (m : (M i).carrier),
    (φ i i) (extTmul (projResRight A i i) 1 m) = extTmul (projResLeft A i i) 1 m
  cocycle : ∀ (i j k : Fin (n + 1)),
    (liftTransition (I := {i, j}) (K := {i, j, k})
      (fun _ h => Or.inl h) (fun _ h => Or.inr h)
      (fun _ h => h.elim Or.inl (fun hj => Or.inr (Or.inl hj))) (φ i j).toLinearMap).comp
    (liftTransition (I := {j, k}) (K := {i, j, k})
      (fun _ h => Or.inl h) (fun _ h => Or.inr h)
      (fun _ h => Or.inr h) (φ j k).toLinearMap) =
    liftTransition (I := {i, k}) (K := {i, j, k})
      (fun _ h => Or.inl h) (fun _ h => Or.inr h)
      (fun _ h => h.elim Or.inl (fun hk => Or.inr (Or.inr hk))) (φ i k).toLinearMap

/-- Subgroup of global sections `H^0(P^n_A, E(m))` of the `m`-th Serre twist of `E`. -/
def twistedGlobalSectionsSubgroup {A : Type} [CommRing A] {n r : ℕ}
    (E : ProjVectorBundle A n r) (m : ℤ) : AddSubgroup (∀ i : Fin (n + 1), (E.M i).carrier) where
  carrier := {s | ∀ i j : Fin (n + 1),
    (((ratioUnit A j i ^ m : (ProjRing A n {i, j})ˣ) : ProjRing A n {i, j})) •
      E.φ i j (extTmul (projResRight A i j) 1 (s j)) =
      extTmul (projResLeft A i j) 1 (s i)}
  add_mem' ha hb i j :=
    (congrArg (fun z => (((ratioUnit A j i ^ m : _) : ProjRing A n {i, j})) • E.φ i j z)
      (TensorProduct.tmul_add (R := ProjRing A n {j})
        (toAsAlg (projResRight A i j) 1) _ _)).trans
      ((congrArg ((((ratioUnit A j i ^ m : _) : ProjRing A n {i, j})) • ·)
        ((E.φ i j).map_add _ _)).trans
        ((smul_add _ _ _).trans
          ((congrArg₂ (· + ·) (ha i j) (hb i j)).trans
            (TensorProduct.tmul_add (R := ProjRing A n {i})
              (toAsAlg (projResLeft A i j) 1) _ _).symm)))
  zero_mem' i j :=
    (congrArg (fun z => (((ratioUnit A j i ^ m : _) : ProjRing A n {i, j})) • E.φ i j z)
      (TensorProduct.tmul_zero (R := ProjRing A n {j}) (N := (E.M j).carrier)
        (toAsAlg (projResRight A i j) 1))).trans
      ((congrArg ((((ratioUnit A j i ^ m : _) : ProjRing A n {i, j})) • ·)
        ((E.φ i j).map_zero)).trans
        ((smul_zero _).trans
          (TensorProduct.tmul_zero (R := ProjRing A n {i}) (N := (E.M i).carrier)
            (toAsAlg (projResLeft A i j) 1)).symm))
  neg_mem' ha i j :=
    (congrArg (fun z => (((ratioUnit A j i ^ m : _) : ProjRing A n {i, j})) • E.φ i j z)
      (TensorProduct.tmul_neg (R := ProjRing A n {j})
        (toAsAlg (projResRight A i j) 1) _)).trans
      ((congrArg ((((ratioUnit A j i ^ m : _) : ProjRing A n {i, j})) • ·)
        ((E.φ i j).map_neg _)).trans
        ((smul_neg _ _).trans
          ((congrArg (- ·) (ha i j)).trans
            (TensorProduct.tmul_neg (R := ProjRing A n {i})
              (toAsAlg (projResLeft A i j) 1) _).symm)))

/-- Global sections `H^0(P^n_A, E(m))` of the `m`-th Serre twist of `E`. -/
abbrev TwistedGlobalSections {A : Type} [CommRing A] {n r : ℕ}
    (E : ProjVectorBundle A n r) (m : ℤ) : Type :=
  twistedGlobalSectionsSubgroup E m

noncomputable instance twistedGlobalSectionsModule {A : Type} [CommRing A] {n r : ℕ}
    (E : ProjVectorBundle A n r) (m : ℤ) : Module A (TwistedGlobalSections E m) where
  smul c s :=
    ⟨fun i => projConst A n {i} c • s.1 i,
     fun i j =>
       (congrArg (fun z => (((ratioUnit A j i ^ m : _) : ProjRing A n {i, j})) • E.φ i j z)
         ((TensorProduct.tmul_smul (R := ProjRing A n {j}) (projConst A n {j} c)
           (toAsAlg (projResRight A i j) 1) (s.1 j)).trans
           (TensorProduct.smul_tmul' (R := ProjRing A n {j})
             (projResRight A i j (projConst A n {j} c))
             (toAsAlg (projResRight A i j) 1) (s.1 j)).symm)).trans
         ((congrArg ((((ratioUnit A j i ^ m : _) : ProjRing A n {i, j})) • ·)
           ((E.φ i j).map_smul _ _)).trans
           ((smul_comm _ _ _).trans
             ((congrArg (projResRight A i j (projConst A n {j} c) • ·) (s.2 i j)).trans
               ((congrArg (· • extTmul (projResLeft A i j) 1 (s.1 i))
                 ((AddMonoidAlgebra.mapDomain_single
                   (f := degZeroIncl (I := {j}) (J := {i, j}) (fun _ h => Or.inr h))
                   (a := (0 : DegZeroExp n {j})) (r := c)).trans
                   (AddMonoidAlgebra.mapDomain_single
                     (f := degZeroIncl (I := {i}) (J := {i, j}) (fun _ h => Or.inl h))
                     (a := (0 : DegZeroExp n {i})) (r := c)).symm :
                   projResRight A i j (projConst A n {j} c) =
                     projResLeft A i j (projConst A n {i} c))).trans
                 ((TensorProduct.tmul_smul (R := ProjRing A n {i}) (projConst A n {i} c)
                   (toAsAlg (projResLeft A i j) 1) (s.1 i)).trans
                   (TensorProduct.smul_tmul' (R := ProjRing A n {i})
                     (projResLeft A i j (projConst A n {i} c))
                     (toAsAlg (projResLeft A i j) 1) (s.1 i)).symm).symm))))⟩
  one_smul _ := Subtype.ext (funext fun _ =>
    (congrArg (· • _) (map_one (projConst A n _))).trans (one_smul _ _))
  mul_smul _ _ _ := Subtype.ext (funext fun _ =>
    (congrArg (· • _) (map_mul (projConst A n _) _ _)).trans (mul_smul _ _ _))
  smul_zero _ := Subtype.ext (funext fun _ => smul_zero _)
  smul_add _ _ _ := Subtype.ext (funext fun _ => smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (funext fun _ =>
    (congrArg (· • _) (map_add (projConst A n _) _ _)).trans (add_smul _ _ _))
  zero_smul _ := Subtype.ext (funext fun _ =>
    (congrArg (· • _) (map_zero (projConst A n _))).trans (zero_smul _ _))

/-- `E` has the same Hilbert polynomial as `O_{P^n_k}^r`. -/
def SameHilbertPolynomialAsTrivial {k : Type} [Field k] {n r : ℕ}
    (E : ProjVectorBundle k n r) : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    Module.finrank k (TwistedGlobalSections E (m : ℤ)) = r * Nat.choose (m + n) n

/-- `F` on `P^n_B` is the base change (fiber) of `ℰ` on `P^n_A` along `ψ : A →+* B`. -/
def IsBaseChangeBundle {A B : Type} [CommRing A] [CommRing B] {n r : ℕ}
    (ℰ : ProjVectorBundle A n r) (ψ : A →+* B) (F : ProjVectorBundle B n r) : Prop :=
  ∃ e : ∀ i : Fin (n + 1),
    ExtScalar (projBaseChange ψ n {i}) (ℰ.M i).carrier ≃ₗ[ProjRing B n {i}] (F.M i).carrier,
    ∀ (i j : Fin (n + 1)) (m : (ℰ.M j).carrier),
      let _ : Module (ProjRing A n {i, j})
          (ExtScalar (projResLeft B i j) (F.M i).carrier) :=
        Module.compHom _ (projBaseChange ψ n {i, j})
      let baseLift :
          ExtScalar (projResLeft A i j) (ℰ.M i).carrier →ₗ[ProjRing A n {i, j}]
          ExtScalar (projResLeft B i j) (F.M i).carrier :=
        extLift (projResLeft A i j)
          { toFun := fun x =>
              extTmul (projResLeft B i j) 1
                (e i (extTmul (projBaseChange ψ n {i}) 1 x))
            map_add' := fun x y =>
              (congrArg (fun z => extTmul (projResLeft B i j) 1 (e i z))
                (TensorProduct.tmul_add (R := ProjRing A n {i})
                  (toAsAlg (projBaseChange ψ n {i}) 1) x y)).trans
                ((congrArg (extTmul (projResLeft B i j) 1) ((e i).map_add _ _)).trans
                  (TensorProduct.tmul_add (R := ProjRing B n {i})
                    (toAsAlg (projResLeft B i j) 1) _ _))
            map_smul' := fun a x =>
              (congrArg (fun z => extTmul (projResLeft B i j) 1 (e i z))
                ((TensorProduct.tmul_smul (R := ProjRing A n {i}) a
                  (toAsAlg (projBaseChange ψ n {i}) 1) x).trans
                  (TensorProduct.smul_tmul' (R := ProjRing A n {i})
                    (projBaseChange ψ n {i} a)
                    (toAsAlg (projBaseChange ψ n {i}) 1) x).symm)).trans
                ((congrArg (extTmul (projResLeft B i j) 1) ((e i).map_smul _ _)).trans
                  (((TensorProduct.tmul_smul (R := ProjRing B n {i})
                    (projBaseChange ψ n {i} a) (toAsAlg (projResLeft B i j) 1)
                    (e i (extTmul (projBaseChange ψ n {i}) 1 x))).trans
                    (TensorProduct.smul_tmul' (R := ProjRing B n {i})
                      (projResLeft B i j (projBaseChange ψ n {i} a))
                      (toAsAlg (projResLeft B i j) 1)
                      (e i (extTmul (projBaseChange ψ n {i}) 1 x))).symm).trans
                    (congrArg (· • extTmul (projResLeft B i j) 1
                      (e i (extTmul (projBaseChange ψ n {i}) 1 x)))
                      (congrArg (fun g : ProjRing A n {i} →+* ProjRing B n {i, j} => g a)
                        (AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom ψ
                          (degZeroIncl (I := {i}) (J := {i, j}) (fun _ h => Or.inl h))).symm)))) }
      F.φ i j (extTmul (projResRight B i j) 1
        (e j (extTmul (projBaseChange ψ n {j}) 1 m))) =
        baseLift (ℰ.φ i j (extTmul (projResRight A i j) 1 m))

/-- The base change of `ℰ` along `ψ : A →+* B` is isomorphic to the trivial bundle `O_{P^n_B}^r`. -/
def IsTrivialBaseChange {A B : Type} [CommRing A] [CommRing B] {n r : ℕ}
    (ℰ : ProjVectorBundle A n r) (ψ : A →+* B) : Prop :=
  ∃ e : ∀ i : Fin (n + 1),
    ExtScalar (projBaseChange ψ n {i}) (ℰ.M i).carrier ≃ₗ[ProjRing B n {i}]
      (Fin r → ProjRing B n {i}),
    ∀ (i j : Fin (n + 1)) (m : (ℰ.M j).carrier),
      let _ : Module (ProjRing A n {i, j}) (Fin r → ProjRing B n {i, j}) :=
        Module.compHom _ (projBaseChange ψ n {i, j})
      let trivLift :
          ExtScalar (projResLeft A i j) (ℰ.M i).carrier →ₗ[ProjRing A n {i, j}]
            (Fin r → ProjRing B n {i, j}) :=
        extLift (projResLeft A i j)
          { toFun := fun x c =>
              projResLeft B i j (e i (extTmul (projBaseChange ψ n {i}) 1 x) c)
            map_add' := fun x y => funext fun c =>
              (congrArg (fun z => projResLeft B i j (e i z c))
                (TensorProduct.tmul_add (R := ProjRing A n {i})
                  (toAsAlg (projBaseChange ψ n {i}) 1) x y)).trans
                ((congrArg (fun w : Fin r → ProjRing B n {i} => projResLeft B i j (w c))
                  ((e i).map_add _ _)).trans
                  (map_add (projResLeft B i j) _ _))
            map_smul' := fun a x => funext fun c =>
              (congrArg (fun z => projResLeft B i j (e i z c))
                ((TensorProduct.tmul_smul (R := ProjRing A n {i}) a
                  (toAsAlg (projBaseChange ψ n {i}) 1) x).trans
                  (TensorProduct.smul_tmul' (R := ProjRing A n {i})
                    (projBaseChange ψ n {i} a)
                    (toAsAlg (projBaseChange ψ n {i}) 1) x).symm)).trans
                ((congrArg (fun w : Fin r → ProjRing B n {i} => projResLeft B i j (w c))
                  ((e i).map_smul _ _)).trans
                  ((map_mul (projResLeft B i j) _ _).trans
                    (congrArg (· * projResLeft B i j
                      (e i (extTmul (projBaseChange ψ n {i}) 1 x) c))
                      (congrArg (fun g : ProjRing A n {i} →+* ProjRing B n {i, j} => g a)
                        (AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom ψ
                          (degZeroIncl (I := {i}) (J := {i, j}) (fun _ h => Or.inl h))).symm)))) }
      (fun c => projResRight B i j
        (e j (extTmul (projBaseChange ψ n {j}) 1 m) c)) =
        trivLift (ℰ.φ i j (extTmul (projResRight A i j) 1 m))

/-- MathOverflow 203547: Does every vector bundle on `P^n` with the same Hilbert polynomial as
`O^{rank(E)}` admit a flat degeneration from `O^{rank(E)}` over a DVR `R`? -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (n r : ℕ) (E : ProjVectorBundle k n r),
      SameHilbertPolynomialAsTrivial E →
      ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
        (res : R →+* k) (_ : Function.Surjective res)
        (_ : RingHom.ker res = IsLocalRing.maximalIdeal R)
        (ℰ : ProjVectorBundle R n r),
        IsTrivialBaseChange ℰ (algebraMap R (FractionRing R)) ∧
        IsBaseChangeBundle ℰ res E := by
  sorry

end OMA.S_mo_203547
