import OMAStatements.S_mo_120273
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Noetherian.Basic

/- Crux. For every field k and every local commutative k-algebra S with residue
field k, every local commutative k-algebra R with residue field k, every local
k-algebra map S → R making R finite over S, every local Artinian commutative
k-algebra A with residue field k, and every k-algebra map S → A, the tensor
product A ⊗[S] R is a local Artinian ring and its residue map restricts to a
surjection from k. Here residue field k means surjectivity of the canonical
map from k to the residue field. -/

open OMA.S_mo_120273
open IsLocalRing
open scoped TensorProduct BigOperators

namespace OMA

universe u

private noncomputable def residuePoint {k U : Type u} [Field k] [CommRing U] [Algebra k U]
    [IsLocalRing U] (h : Function.Surjective ((residue U).comp (algebraMap k U))) :
    U →ₐ[k] k :=
  let e := RingEquiv.ofBijective ((residue U).comp (algebraMap k U))
    ⟨RingHom.injective _, h⟩
  { toRingHom := e.symm.toRingHom.comp (residue U)
    commutes' := fun x => e.symm_apply_apply x }

private theorem ker_residuePoint {k U : Type u} [Field k] [CommRing U] [Algebra k U]
    [IsLocalRing U] (h : Function.Surjective ((residue U).comp (algebraMap k U))) :
    RingHom.ker (residuePoint h).toRingHom = maximalIdeal U := by
  rw [← ker_residue]
  ext x
  change _ ↔ residue U x = 0
  simp [residuePoint]

private theorem eq_comp_residuePoint {k U K : Type u} [Field k] [CommRing U] [Algebra k U]
    [IsLocalRing U] [CommRing K] [Algebra k K]
    (h : Function.Surjective ((residue U).comp (algebraMap k U)))
    (f : U →ₐ[k] K) (hf : RingHom.ker f.toRingHom = maximalIdeal U) :
    f = (Algebra.ofId k K).comp (residuePoint h) := by
  ext x
  have hz : x - algebraMap k U (residuePoint h x) ∈ maximalIdeal U := by
    rw [← ker_residuePoint h]
    change residuePoint h (x - algebraMap k U (residuePoint h x)) = 0
    simp
  rw [← hf] at hz
  change f (x - algebraMap k U (residuePoint h x)) = 0 at hz
  change f x = algebraMap k K (residuePoint h x)
  exact sub_eq_zero.mp (by simpa only [map_sub, AlgHom.commutes] using hz)

private theorem eq_residuePoint {k U : Type u} [Field k] [CommRing U] [Algebra k U]
    [IsLocalRing U] (h : Function.Surjective ((residue U).comp (algebraMap k U)))
    (f : U →ₐ[k] k) : f = residuePoint h := by
  have hf : Function.Surjective f := fun x => ⟨algebraMap k U x, f.commutes x⟩
  exact eq_comp_residuePoint h f
    (eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective f.toRingHom hf))

section Pushout

variable {k S A R : Type u} [Field k] [CommRing S] [Algebra k S]
  [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
  [CommRing R] [Algebra k R] [Algebra S R] [IsScalarTower k S R]

private abbrev pushLeft : A →ₐ[k] A ⊗[S] R :=
  Algebra.TensorProduct.includeLeft

private abbrev pushRight : R →ₐ[k] A ⊗[S] R :=
  (Algebra.TensorProduct.includeRight (R := S) (A := A)).restrictScalars k

private theorem push_compatible (s : S) :
    (pushRight (k := k) (S := S) (A := A) (R := R)) (algebraMap S R s) =
      (pushLeft (k := k) (S := S) (R := R)) (algebraMap S A s) :=
  (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := A) (B := R) s).symm

private noncomputable def pushLift {C : Type u} [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) (g : R →ₐ[k] C)
    (h : ∀ s : S, g (algebraMap S R s) = f (algebraMap S A s)) :
    A ⊗[S] R →ₐ[k] C :=
  letI : Algebra S C := ((f.toRingHom).comp (algebraMap S A)).toAlgebra
  letI : IsScalarTower k S C :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap k C x = f (algebraMap S A (algebraMap k S x))
      rw [← IsScalarTower.algebraMap_apply, f.commutes]
  let f' : A →ₐ[S] C := { toRingHom := f.toRingHom, commutes' := fun _ => rfl }
  let g' : R →ₐ[S] C := { toRingHom := g.toRingHom, commutes' := h }
  (Algebra.TensorProduct.productMap f' g').restrictScalars k

private theorem pushLift_tmul {C : Type u} [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) (g : R →ₐ[k] C)
    (h : ∀ s : S, g (algebraMap S R s) = f (algebraMap S A s)) (a : A) (r : R) :
    pushLift f g h (a ⊗ₜ[S] r) = f a * g r := rfl

private theorem pushLift_left {C : Type u} [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) (g : R →ₐ[k] C)
    (h : ∀ s : S, g (algebraMap S R s) = f (algebraMap S A s)) :
    (pushLift f g h).comp pushLeft = f := by
  ext a
  change pushLift f g h (a ⊗ₜ[S] (1 : R)) = f a
  rw [pushLift_tmul, map_one, mul_one]

private theorem pushLift_right {C : Type u} [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) (g : R →ₐ[k] C)
    (h : ∀ s : S, g (algebraMap S R s) = f (algebraMap S A s)) :
    (pushLift f g h).comp pushRight = g := by
  ext r
  change pushLift f g h ((1 : A) ⊗ₜ[S] r) = g r
  rw [pushLift_tmul, map_one, one_mul]

private theorem push_ext {C : Type u} [CommRing C] [Algebra k C]
    {f g : A ⊗[S] R →ₐ[k] C} (hl : f.comp pushLeft = g.comp pushLeft)
    (hr : f.comp pushRight = g.comp pushRight) : f = g := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a r =>
    have h : a ⊗ₜ[S] r = pushLeft (k := k) (S := S) (R := R) a *
        pushRight (k := k) (S := S) (A := A) r := by
      change _ = (a ⊗ₜ[S] (1 : R)) * ((1 : A) ⊗ₜ[S] r)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h, map_mul, map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hl a) (DFunLike.congr_fun hr r)
  | add x y hx hy => simp [hx, hy]

private theorem pushout_local [IsLocalRing A] [IsArtinianRing A]
    [IsLocalRing S] [IsLocalRing R] [Module.Finite S R]
    (hS : Function.Surjective ((residue S).comp (algebraMap k S)))
    (hA : Function.Surjective ((residue A).comp (algebraMap k A)))
    (hR : Function.Surjective ((residue R).comp (algebraMap k R))) :
    ∃ L : IsLocalRing (A ⊗[S] R), letI := L
      Function.Surjective ((residue (A ⊗[S] R)).comp (algebraMap k (A ⊗[S] R))) := by
  let T := A ⊗[S] R
  let a : A →ₐ[k] T := pushLeft
  let r : R →ₐ[k] T := pushRight
  let sa : S →ₐ[k] A := IsScalarTower.toAlgHom k S A
  let sr : S →ₐ[k] R := IsScalarTower.toAlgHom k S R
  have hsa := eq_residuePoint hS ((residuePoint hA).comp sa)
  have hsr := eq_residuePoint hS ((residuePoint hR).comp sr)
  have hcompat : ∀ s : S, residuePoint hR (algebraMap S R s) =
      residuePoint hA (algebraMap S A s) :=
    fun s => DFunLike.congr_fun (hsr.trans hsa.symm) s
  let p : T →ₐ[k] k := pushLift (residuePoint hA) (residuePoint hR) hcompat
  have hpa : p.comp a = residuePoint hA := pushLift_left _ _ hcompat
  have hpr : p.comp r = residuePoint hR := pushLift_right _ _ hcompat
  have hp : Function.Surjective p := fun x => ⟨algebraMap k T x, p.commutes x⟩
  let I : Ideal R := Ideal.map (algebraMap S R) (maximalIdeal S)
  letI : Algebra (ResidueField S) (R ⧸ I) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  letI : IsScalarTower S (ResidueField S) (R ⧸ I) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.Finite (ResidueField S) (R ⧸ I) := Module.Finite.of_restrictScalars_finite S _ _
  letI : IsArtinianRing (R ⧸ I) := IsArtinianRing.of_finite (ResidueField S) _
  have hunique : ∀ P : Ideal T, P.IsMaximal → P = RingHom.ker p.toRingHom := by
    intro P hP
    letI : P.IsMaximal := hP
    let π : T →ₐ[k] T ⧸ P := Ideal.Quotient.mkₐ k P
    let f := π.comp a
    let g := π.comp r
    have hfa : RingHom.ker f.toRingHom = maximalIdeal A := by
      letI := RingHom.ker_isPrime f.toRingHom
      exact eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime _)
    have hI : I ≤ RingHom.ker g.toRingHom := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro s hs
      have hs' : algebraMap S A s ∈ maximalIdeal A := by
        rw [← ker_residuePoint hA]
        change ((residuePoint hA).comp sa) s = 0
        rw [hsa]
        exact (show s ∈ RingHom.ker (residuePoint hS).toRingHom by
          rwa [ker_residuePoint hS])
      change g (algebraMap S R s) = 0
      change π (r (algebraMap S R s)) = 0
      rw [show r (algebraMap S R s) = a (algebraMap S A s) from push_compatible s]
      exact (show algebraMap S A s ∈ RingHom.ker f.toRingHom by rwa [hfa])
    let g' := Ideal.Quotient.lift I g.toRingHom (fun _ hx => hI hx)
    letI := RingHom.ker_isPrime g'
    letI : (RingHom.ker g').IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
    have hgr : RingHom.ker g.toRingHom = maximalIdeal R :=
      eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective (K := RingHom.ker g'))
    have hπ : π = (Algebra.ofId k (T ⧸ P)).comp p := by
      apply push_ext
      · rw [AlgHom.comp_assoc]
        change f = (Algebra.ofId k (T ⧸ P)).comp (p.comp a)
        rw [hpa]
        exact eq_comp_residuePoint hA f hfa
      · rw [AlgHom.comp_assoc]
        change g = (Algebra.ofId k (T ⧸ P)).comp (p.comp r)
        rw [hpr]
        exact eq_comp_residuePoint hR g hgr
    ext x
    change _ ↔ p x = 0
    rw [← Ideal.Quotient.eq_zero_iff_mem (I := P)]
    change π x = 0 ↔ p x = 0
    rw [hπ]
    exact map_eq_zero_iff _ (RingHom.injective (algebraMap k (T ⧸ P)))
  letI : IsLocalRing T := .of_unique_max_ideal
    ⟨_, RingHom.ker_isMaximal_of_surjective p.toRingHom hp, hunique⟩
  refine ⟨inferInstance, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := residue_surjective (R := T) x
  refine ⟨p y, ?_⟩
  have hmem : y - algebraMap k T (p y) ∈ maximalIdeal T := by
    rw [hunique _ (maximalIdeal.isMaximal T)]
    change p (y - algebraMap k T (p y)) = 0
    simp
  rw [← ker_residue] at hmem
  change residue T (y - algebraMap k T (p y)) = 0 at hmem
  change residue T (algebraMap k T (p y)) = residue T y
  exact (sub_eq_zero.mp (by simpa only [map_sub] using hmem)).symm

end Pushout

section Fibers

variable {k S R : Type u} [Field k] [CommRing S] [Algebra k S] [IsLocalRing S]
  [CommRing R] [Algebra k R] [IsLocalRing R] [Algebra S R] [IsScalarTower k S R]
  [Module.Finite S R]

private theorem pointTower {A : ArtLocalAlg k} (ξ : S →ₐ[k] A.carrier) :
    letI : Algebra S A.carrier := ξ.toRingHom.toAlgebra
    IsScalarTower k S A.carrier :=
  letI : Algebra S A.carrier := ξ.toRingHom.toAlgebra
  IsScalarTower.of_algebraMap_eq fun x => (ξ.commutes x).symm

private noncomputable abbrev tensorPoint
    (A : ArtLocalAlg k) [Algebra S A.carrier] [IsScalarTower k S A.carrier]
    (hS : Function.Surjective ((residue S).comp (algebraMap k S)))
    (hR : Function.Surjective ((residue R).comp (algebraMap k R))) : ArtLocalAlg k :=
  letI := (pushout_local hS A.residueSurjective hR).choose
  { carrier := A.carrier ⊗[S] R
    isArtinianRing := IsArtinianRing.of_finite A.carrier _
    residueSurjective := (pushout_local hS A.residueSurjective hR).choose_spec }

private noncomputable def tensorFiberEquiv {A C : ArtLocalAlg k}
    [Algebra S A.carrier] [IsScalarTower k S A.carrier]
    (g : A.carrier →ₐ[k] C.carrier) :
    { f : A.carrier ⊗[S] R →ₐ[k] C.carrier // f.comp pushLeft = g } ≃
      Fiber k (IsScalarTower.toAlgHom k S R) (IsScalarTower.toAlgHom k S A.carrier) C g where
  toFun f := ⟨f.1.comp pushRight, by
    apply AlgHom.ext
    intro s
    change f.1 (pushRight (k := k) (S := S) (A := A.carrier) (algebraMap S R s)) =
      g (algebraMap S A.carrier s)
    rw [push_compatible (k := k)]
    exact DFunLike.congr_fun f.2 _⟩
  invFun η :=
    have h : ∀ s : S, η.1 (algebraMap S R s) = g (algebraMap S A.carrier s) :=
      fun s => DFunLike.congr_fun η.2 s
    ⟨pushLift g η.1 h, pushLift_left g η.1 h⟩
  left_inv f := by
    apply Subtype.ext
    apply push_ext
    · exact (pushLift_left _ _ _).trans f.2.symm
    · exact pushLift_right _ _ _
  right_inv η := by
    apply Subtype.ext
    exact pushLift_right _ _ _

private theorem fibers_of_flat [Module.Flat S R]
    (hS : Function.Surjective ((residue S).comp (algebraMap k S)))
    (hR : Function.Surjective ((residue R).comp (algebraMap k R))) :
    HasFiniteFlatArtinianFibers (IsScalarTower.toAlgHom k S R) := by
  intro A ξ
  letI : Algebra S A.carrier := ξ.toRingHom.toAlgebra
  letI := pointTower ξ
  let B : ArtLocalAlg k := tensorPoint A hS hR
  let i : A.carrier →ₐ[k] B.carrier := pushLeft
  have hi : i.toRingHom = algebraMap A.carrier (A.carrier ⊗[S] R) := rfl
  refine ⟨B, i, ?_, ?_, ?_, ?_⟩
  · rw [hi, toAlgebra_algebraMap]
    infer_instance
  · rw [hi, toAlgebra_algebraMap]
    infer_instance
  · exact fun C g => tensorFiberEquiv g
  · intros
    rfl

private theorem flat_tensor_of_fibers
    (hS : Function.Surjective ((residue S).comp (algebraMap k S)))
    (hR : Function.Surjective ((residue R).comp (algebraMap k R)))
    (h : HasFiniteFlatArtinianFibers (IsScalarTower.toAlgHom k S R))
    (A : ArtLocalAlg k) [Algebra S A.carrier] [IsScalarTower k S A.carrier] :
    Module.Flat A.carrier (A.carrier ⊗[S] R) := by
  let ξ : S →ₐ[k] A.carrier := IsScalarTower.toAlgHom k S A.carrier
  let T : ArtLocalAlg k := tensorPoint A hS hR
  obtain ⟨B, i, _, hB, α, hα⟩ := h A ξ
  letI : Algebra A.carrier B.carrier := i.toRingHom.toAlgebra
  haveI : Module.Flat A.carrier B.carrier := hB
  let a : A.carrier →ₐ[k] T.carrier := pushLeft
  let r : R →ₐ[k] T.carrier := pushRight
  have natural {C D : ArtLocalAlg k} {g : A.carrier →ₐ[k] C.carrier}
      {g' : A.carrier →ₐ[k] D.carrier} (q : C.carrier →ₐ[k] D.carrier)
      (f : { f : B.carrier →ₐ[k] C.carrier // f.comp i = g }) (hq : q.comp g = g') :
      (α D g' ⟨q.comp f.1, by rw [AlgHom.comp_assoc, f.2, hq]⟩).1 =
        q.comp (α C g f).1 := by
    subst g'
    exact hα C D g q f
  let e : { f : B.carrier →ₐ[k] B.carrier // f.comp i = i } :=
    ⟨AlgHom.id k _, AlgHom.id_comp i⟩
  let j := (α B i e).1
  have hj : ∀ s : S, j (algebraMap S R s) = i (algebraMap S A.carrier s) :=
    fun s => DFunLike.congr_fun (α B i e).2 s
  let F : T.carrier →ₐ[k] B.carrier := pushLift i j hj
  have hFa : F.comp a = i := pushLift_left i j hj
  have hFr : F.comp r = j := pushLift_right i j hj
  let ρ : Fiber k (IsScalarTower.toAlgHom k S R) ξ T a :=
    ⟨r, AlgHom.ext (push_compatible (k := k))⟩
  let G := (α T a).symm ρ
  have hG : (α T a G).1 = r := congrArg Subtype.val ((α T a).apply_symm_apply ρ)
  have hGr : G.1.comp j = r := by
    rw [← natural G.1 e G.2]
    have he : (⟨G.1.comp e.1, by rw [AlgHom.comp_assoc, e.2, G.2]⟩ :
        { f : B.carrier →ₐ[k] T.carrier // f.comp i = a }) = G :=
      Subtype.ext (AlgHom.comp_id G.1)
    rw [he, hG]
  have hGF : G.1.comp F = AlgHom.id k T.carrier := by
    apply push_ext
    · change (G.1.comp F).comp a = a
      rw [AlgHom.comp_assoc, hFa, G.2]
    · change (G.1.comp F).comp r = r
      rw [AlgHom.comp_assoc, hFr, hGr]
  have hFG : F.comp G.1 = AlgHom.id k B.carrier := by
    let f : { f : B.carrier →ₐ[k] B.carrier // f.comp i = i } :=
      ⟨F.comp G.1, by rw [AlgHom.comp_assoc, G.2, hFa]⟩
    have hf : (α B i f).1 = j := by
      change (α B i f).1 = (α B i e).1
      rw [show (α B i f).1 = F.comp (α T a G).1 from natural F G hFa, hG, hFr]
    exact congrArg Subtype.val ((α B i).injective (Subtype.ext hf))
  let f : T.carrier →ₐ[A.carrier] B.carrier :=
    { toRingHom := F.toRingHom
      commutes' := fun x => DFunLike.congr_fun hFa x }
  refine Module.Flat.of_linearEquiv (AlgEquiv.ofBijective f ⟨?_, ?_⟩).toLinearEquiv
  · exact (show Function.LeftInverse G.1 f from DFunLike.congr_fun hGF).injective
  · exact (show Function.RightInverse G.1 f from DFunLike.congr_fun hFG).surjective

end Fibers

section Truncations

variable {S : Type u} [CommRing S] [IsLocalRing S]

private theorem quotientLocal {J : Ideal S} (hJ : J ≤ maximalIdeal S) :
    IsLocalRing (S ⧸ J) := by
  letI := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hJ)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective

private noncomputable abbrev truncation {k : Type u} [Field k] [Algebra k S] [IsNoetherianRing S]
    (hS : Function.Surjective ((residue S).comp (algebraMap k S))) (n : ℕ) :
    ArtLocalAlg k := by
  let J := maximalIdeal S ^ (n + 1)
  letI : IsLocalRing (S ⧸ J) := quotientLocal (Ideal.pow_le_self (Nat.succ_ne_zero n))
  letI : IsNoetherianRing (S ⧸ J) :=
    isNoetherianRing_of_surjective S _ (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  refine { carrier := S ⧸ J, isArtinianRing := ?_, residueSurjective := ?_ }
  · apply (isArtinianRing_iff_isNilpotent_maximalIdeal (S ⧸ J)).2
    refine ⟨n + 1, ?_⟩
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
      ← Ideal.map_pow]
    exact Ideal.map_quotient_self J
  · letI : IsLocalHom (Ideal.Quotient.mk J) :=
      .of_surjective _ Ideal.Quotient.mk_surjective
    intro x
    obtain ⟨y, hy⟩ := residue_surjective (R := S ⧸ J) x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := hS (residue S z)
    refine ⟨c, ?_⟩
    change residue (S ⧸ J) (Ideal.Quotient.mk J (algebraMap k S c)) = x
    rw [← ResidueField.map_residue,
      show residue S (algebraMap k S c) = residue S z from hc, ResidueField.map_residue, hy]

private theorem independent_residue_baseChange {M : Type u} [AddCommGroup M] [Module S M]
    {J : Ideal S} [IsLocalRing (S ⧸ J)] (hJ : J ≤ maximalIdeal S)
    {ι : Type u} (v : ι → M)
    (hv : LinearIndependent (ResidueField S) (fun i => (1 : ResidueField S) ⊗ₜ[S] v i)) :
    LinearIndependent (ResidueField (S ⧸ J))
      (fun i => (1 : ResidueField (S ⧸ J)) ⊗ₜ[S ⧸ J] ((1 : S ⧸ J) ⊗ₜ[S] v i)) := by
  let Q := S ⧸ J
  let K := ResidueField S
  let L := ResidueField Q
  let P := Q ⊗[S] M
  letI : Algebra Q K := (Ideal.Quotient.factor hJ).toAlgebra
  letI : IsScalarTower S Q K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hker : RingHom.ker (algebraMap Q K) = maximalIdeal Q :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ (Ideal.Quotient.factor_surjective hJ))
  let e : L →ₐ[Q] K := Ideal.Quotient.liftₐ (maximalIdeal Q) (Algebra.ofId Q K)
    (fun x hx => show x ∈ RingHom.ker (algebraMap Q K) by rwa [hker])
  let d := TensorProduct.AlgebraTensorModule.cancelBaseChange S Q K K M
  let F : L ⊗[Q] P →ₗ[Q] K ⊗[S] M :=
    (d.toLinearMap.restrictScalars Q).comp (TensorProduct.map e.toLinearMap LinearMap.id)
  have hF (c : L) (m : M) :
      F (c • ((1 : L) ⊗ₜ[Q] ((1 : Q) ⊗ₜ[S] m))) =
        e c • ((1 : K) ⊗ₜ[S] m) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change d ((TensorProduct.map e.toLinearMap LinearMap.id) (c ⊗ₜ[Q] ((1 : Q) ⊗ₜ[S] m))) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    dsimp only [d]
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  rw [linearIndependent_iff'] at hv ⊢
  intro s c hc i hi
  have hc' := congrArg F hc
  simp only [map_sum, map_zero] at hc'
  have hcK : ∑ j ∈ s, e (c j) • ((1 : K) ⊗ₜ[S] v j) = 0 := by
    calc
      _ = ∑ j ∈ s, F (c j • ((1 : L) ⊗ₜ[Q] ((1 : Q) ⊗ₜ[S] v j))) :=
        Finset.sum_congr rfl fun j _ => (hF (c j) (v j)).symm
      _ = 0 := hc'
  exact (map_eq_zero_iff e.toRingHom (RingHom.injective e.toRingHom)).mp
    (hv s (fun j => e (c j)) hcK i hi)

private theorem flat_of_flat_truncations [IsNoetherianRing S]
    {M : Type u} [AddCommGroup M] [Module S M] [Module.Finite S M]
    (hflat : ∀ n : ℕ, Module.Flat (S ⧸ maximalIdeal S ^ (n + 1))
      ((S ⧸ maximalIdeal S ^ (n + 1)) ⊗[S] M)) :
    Module.Flat S M := by
  classical
  let K := ResidueField S
  let b := Module.Basis.ofVectorSpace K (K ⊗[S] M)
  have hsurj : Function.Surjective (fun m : M => (1 : K) ⊗ₜ[S] m) :=
    TensorProduct.mk_surjective S M K (residue_surjective (R := S))
  choose v hv using fun i => hsurj (b i)
  have hspan := IsLocalRing.span_eq_top_of_tmul_eq_basis v b hv
  have hvK : LinearIndependent K (fun i => (1 : K) ⊗ₜ[S] v i) := by
    simpa only [hv] using b.linearIndependent
  have hvS : LinearIndependent S v := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hmem (n : ℕ) : c i ∈ maximalIdeal S ^ n := by
      cases n with
      | zero => simp
      | succ n =>
        let J := maximalIdeal S ^ (n + 1)
        let Q := S ⧸ J
        have hJ : J ≤ maximalIdeal S := Ideal.pow_le_self (Nat.succ_ne_zero n)
        letI : IsLocalRing Q := quotientLocal hJ
        letI : Module.Flat Q (Q ⊗[S] M) := hflat n
        let w := fun j => (1 : Q) ⊗ₜ[S] v j
        have hw : LinearIndependent Q w := Module.IsLocalRing.linearIndependent_of_flat w
          (independent_residue_baseChange hJ v hvK)
        rw [linearIndependent_iff'] at hw
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        apply hw s (fun j => Ideal.Quotient.mk J (c j)) _ i hi
        have hz := congrArg ((TensorProduct.mk S Q M) 1) hc
        simp only [map_sum, map_zero, map_smul] at hz
        calc
          _ = ∑ j ∈ s, c j • ((TensorProduct.mk S Q M) 1) (v j) :=
            Finset.sum_congr rfl fun j _ => IsScalarTower.algebraMap_smul Q (c j) (w j)
          _ = 0 := hz
    have hinf : c i ∈ ⨅ n : ℕ, maximalIdeal S ^ n := (Submodule.mem_iInf _).mpr hmem
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top] at hinf
    exact hinf
  letI : Module.Free S M := Module.Free.of_basis (Module.Basis.mk hvS hspan.ge)
  infer_instance

end Truncations

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_120273.main := by
  intro k _ S R _ _ _ _ _ _ _ _ _ _ _ hS hR
  constructor
  · intro h
    exact OMA.fibers_of_flat hS hR
  · intro h
    apply OMA.flat_of_flat_truncations
    intro n
    exact OMA.flat_tensor_of_fibers hS hR h (OMA.truncation hS n)
