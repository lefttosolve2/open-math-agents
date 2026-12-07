import OMAStatements.S_mo_254248
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MO254248

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace OMA.S_mo_254248
open scoped TensorProduct

private lemma isPullback_of_openImmersion {W X Y Z : Scheme.{0}}
    (fst : W ⟶ X) (snd : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion fst] [IsOpenImmersion g]
    (hcomm : fst ≫ f = snd ≫ g) (hrng : fst.opensRange = f ⁻¹ᵁ g.opensRange) :
    IsPullback fst snd f g := by
  have hpb := IsPullback.of_hasPullback f g
  have hprng : (pullback.fst f g).opensRange = f ⁻¹ᵁ g.opensRange := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨pullback.snd f g t, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← pullback.condition]
    · rintro ⟨y, hy⟩
      obtain ⟨t, ht, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
      exact ⟨t, ht⟩
  let e : W ≅ pullback f g :=
    IsOpenImmersion.isoOfRangeEq fst (pullback.fst f g) (congr_arg (fun U : X.Opens => (U : Set X)) (hrng.trans hprng.symm))
  have he1 : e.hom ≫ pullback.fst f g = fst := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have he2 : e.hom ≫ pullback.snd f g = snd := by
    rw [← cancel_mono g, Category.assoc, ← pullback.condition, ← Category.assoc, he1, hcomm]
  exact hpb.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [← he1]) (by simp [← he2]) (by simp) (by simp)

private lemma scheme_id_apply {X : Scheme.{0}} (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

private noncomputable def mkOpenCover {X : Scheme.{0}} (J : Type)
    (obj : J → Scheme.{0}) (f : ∀ j : J, obj j ⟶ X) [∀ j : J, IsOpenImmersion (f j)]
    (hcov : ∀ x : X, ∃ j : J, x ∈ Set.range (f j)) : X.OpenCover where
  I₀ := J
  X := obj
  f := f
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨hcov, inferInstance⟩

private noncomputable local instance instGradedPolyTwo (R : Type) [CommRing R] :
    GradedAlgebra (polyTwoGrading R) := MvPolynomial.gradedAlgebra

/-! ### Part 1: Units and automorphisms of Laurent polynomial rings over domains -/

private noncomputable def laurentUnitT (A : Type) [CommRing A] (m : ℤ) :
    (LaurentPolynomial A)ˣ where
  val := LaurentPolynomial.T m
  inv := LaurentPolynomial.T (-m)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

private lemma laurent_T_zpow {A : Type} [CommRing A] (ε m : ℤ) :
    ((laurentUnitT A ε ^ m : (LaurentPolynomial A)ˣ) : LaurentPolynomial A) =
      LaurentPolynomial.T (ε * m) := by
  induction m with
  | zero => simp [laurentUnitT]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change LaurentPolynomial.T _ * LaurentPolynomial.T ε = _
    rw [← LaurentPolynomial.T_add]; congr 1; ring
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change LaurentPolynomial.T _ * LaurentPolynomial.T (-ε) = _
    rw [← LaurentPolynomial.T_add]; congr 1; ring

private lemma laurent_apply_C_mul_T {A : Type} [CommRing A] (a : A) (m k : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T m).coeff k =
      if m = k then a else 0 := by
  change (AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single m 1).coeff k = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]

private lemma laurent_min_mul_ne_zero {A : Type} [CommRing A] [IsDomain A]
    {p q : LaurentPolynomial A}
    (hp : p.coeff.support.Nonempty) (hq : q.coeff.support.Nonempty) :
    (p * q).coeff (p.coeff.support.min' hp + q.coeff.support.min' hq) ≠ 0 := by
  set mp := p.coeff.support.min' hp
  set mq := q.coeff.support.min' hq
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single mp]
  · rw [Finsupp.sum, Finset.sum_eq_single mq]
    · simp only [↓reduceIte]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hp))
        (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hq))
    · intro b _ hne
      split_ifs with h
      · exact absurd (add_left_cancel h) hne
      · rfl
    · intro hnot; exact absurd (Finset.min'_mem _ hq) hnot
  · intro a ha hne
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    split_ifs with h
    · have ha' : mp < a := lt_of_le_of_ne (Finset.min'_le _ a ha) hne.symm
      have hb' : mq ≤ b := Finset.min'_le _ b hb
      omega
    · rfl
  · intro hnot; exact absurd (Finset.min'_mem _ hp) hnot

private lemma laurent_max_mul_ne_zero {A : Type} [CommRing A] [IsDomain A]
    {p q : LaurentPolynomial A}
    (hp : p.coeff.support.Nonempty) (hq : q.coeff.support.Nonempty) :
    (p * q).coeff (p.coeff.support.max' hp + q.coeff.support.max' hq) ≠ 0 := by
  set Mp := p.coeff.support.max' hp
  set Mq := q.coeff.support.max' hq
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single Mp]
  · rw [Finsupp.sum, Finset.sum_eq_single Mq]
    · simp only [↓reduceIte]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hp))
        (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hq))
    · intro b _ hne
      split_ifs with h
      · exact absurd (add_left_cancel h) hne
      · rfl
    · intro hnot; exact absurd (Finset.max'_mem _ hq) hnot
  · intro a ha hne
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    split_ifs with h
    · have ha' : a < Mp := lt_of_le_of_ne (Finset.le_max' _ a ha) hne
      have hb' : b ≤ Mq := Finset.le_max' _ b hb
      omega
    · rfl
  · intro hnot; exact absurd (Finset.max'_mem _ hp) hnot

private lemma laurent_unit_of_domain {A : Type} [CommRing A] [IsDomain A]
    (w : (LaurentPolynomial A)ˣ) :
    ∃ (a : Aˣ) (m : ℤ), w.val = LaurentPolynomial.C a.val * LaurentPolynomial.T m := by
  have hpnz : w.val.coeff ≠ 0 := fun h => w.ne_zero (AddMonoidAlgebra.coeff_inj.mp h)
  have hqnz : w.inv.coeff ≠ 0 := fun h => w⁻¹.ne_zero (AddMonoidAlgebra.coeff_inj.mp h)
  have hp : w.val.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hpnz
  have hq : w.inv.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hqnz
  have hone : ∀ k : ℤ, (1 : LaurentPolynomial A).coeff k ≠ 0 → k = 0 := by
    intro k hk
    change Finsupp.single (0 : ℤ) (1 : A) k ≠ 0 at hk
    by_contra h0
    exact hk (Finsupp.single_eq_of_ne h0)
  have hmin0 : w.val.coeff.support.min' hp + w.inv.coeff.support.min' hq = 0 :=
    hone _ (w.val_inv ▸ laurent_min_mul_ne_zero hp hq)
  have hmax0 : w.val.coeff.support.max' hp + w.inv.coeff.support.max' hq = 0 :=
    hone _ (w.val_inv ▸ laurent_max_mul_ne_zero hp hq)
  have hle1 : w.val.coeff.support.min' hp ≤ w.val.coeff.support.max' hp :=
    Finset.min'_le _ _ (Finset.max'_mem _ hp)
  have hle2 : w.inv.coeff.support.min' hq ≤ w.inv.coeff.support.max' hq :=
    Finset.min'_le _ _ (Finset.max'_mem _ hq)
  have heqp : w.val.coeff.support.min' hp = w.val.coeff.support.max' hp := by omega
  have heqq : w.inv.coeff.support.min' hq = w.inv.coeff.support.max' hq := by omega
  set m := w.val.coeff.support.min' hp
  have hvp : w.val = LaurentPolynomial.C (w.val.coeff m) * LaurentPolynomial.T m := by
    apply AddMonoidAlgebra.coeff_injective; ext k
    rw [laurent_apply_C_mul_T]
    split_ifs with h
    · subst h; rfl
    · by_contra hne
      have hk := Finsupp.mem_support_iff.mpr hne
      have h1 : m ≤ k := Finset.min'_le _ k hk
      have h2 : k ≤ m := heqp ▸ Finset.le_max' _ k hk
      omega
  have hvq : w.inv = LaurentPolynomial.C (w.inv.coeff (-m)) * LaurentPolynomial.T (-m) := by
    apply AddMonoidAlgebra.coeff_injective; ext k
    rw [laurent_apply_C_mul_T]
    split_ifs with h
    · subst h; rfl
    · by_contra hne
      have hk := Finsupp.mem_support_iff.mpr hne
      have h1 : w.inv.coeff.support.min' hq ≤ k := Finset.min'_le _ k hk
      have h2 : k ≤ w.inv.coeff.support.min' hq := heqq ▸ Finset.le_max' _ k hk
      omega
  have hab : w.val.coeff m * w.inv.coeff (-m) = 1 := by
    have h1 := w.val_inv
    rw [hvp, hvq, mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add,
      add_neg_cancel, LaurentPolynomial.T_zero, mul_one] at h1
    have h0 := congr_arg (fun f : LaurentPolynomial A => f.coeff 0) h1
    rw [← LaurentPolynomial.T_zero, ← mul_one (LaurentPolynomial.C (_ * _)),
      ← LaurentPolynomial.T_zero, laurent_apply_C_mul_T] at h0
    simpa using h0
  exact ⟨⟨w.val.coeff m, w.inv.coeff (-m), hab, mul_comm (w.val.coeff m) (w.inv.coeff (-m)) ▸ hab⟩, m, hvp⟩

private lemma laurent_monomial_inj {A : Type} [CommRing A] [Nontrivial A]
    {a₁ a₂ : A} (ha₁ : a₁ ≠ 0) {m₁ m₂ : ℤ}
    (h : LaurentPolynomial.C a₁ * LaurentPolynomial.T m₁ =
      LaurentPolynomial.C a₂ * LaurentPolynomial.T m₂) :
    a₁ = a₂ ∧ m₁ = m₂ := by
  have hk := congr_arg (fun f : LaurentPolynomial A => f.coeff m₁) h
  simp only [laurent_apply_C_mul_T, ↓reduceIte] at hk
  split_ifs at hk with hm
  · exact ⟨hk, hm.symm⟩
  · exact absurd hk ha₁

/-- Semilinear homomorphism `R[T, T⁻¹] →+* S[T, T⁻¹]` extending `ρ : R →+* S` and sending
`T ↦ u * T^ε`. -/
private noncomputable def laurentTwistHom {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (u : Sˣ) (ε : ℤ) :
    LaurentPolynomial R →+* LaurentPolynomial S :=
  AddMonoidAlgebra.liftNCRingHom (LaurentPolynomial.C.comp ρ)
    ((Units.coeHom (LaurentPolynomial S)).comp
      (zpowersHom (LaurentPolynomial S)ˣ (Units.map LaurentPolynomial.C.toMonoidHom u *
        laurentUnitT S ε)))
    fun _ _ => Commute.all _ _

private lemma laurentTwistHom_C {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (u : Sˣ) (ε : ℤ) (r : R) :
    laurentTwistHom ρ u ε (LaurentPolynomial.C r) = LaurentPolynomial.C (ρ r) := by
  change (AddMonoidAlgebra.liftNCRingHom _ _ _) (AddMonoidAlgebra.single 0 r) = _
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  simp

private lemma laurentTwistHom_T {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (u : Sˣ) (ε m : ℤ) :
    laurentTwistHom ρ u ε (LaurentPolynomial.T m) =
      LaurentPolynomial.C ((u ^ m).val) * LaurentPolynomial.T (ε * m) := by
  change (AddMonoidAlgebra.liftNCRingHom _ _ _) (AddMonoidAlgebra.single m 1) = _
  rw [AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  change (((Units.map LaurentPolynomial.C.toMonoidHom u * laurentUnitT S ε) ^ m :
    (LaurentPolynomial S)ˣ) : LaurentPolynomial S) = _
  rw [Commute.mul_zpow (Commute.all _ _), Units.val_mul, ← map_zpow, Units.coe_map,
    laurent_T_zpow]; rfl

private lemma laurent_hom_ext {R S : Type} [CommRing R] [CommRing S]
    {φ ψ : LaurentPolynomial R →+* S}
    (hC : ∀ r : R, φ (LaurentPolynomial.C r) = ψ (LaurentPolynomial.C r))
    (hT : φ (LaurentPolynomial.T 1) = ψ (LaurentPolynomial.T 1)) :
    φ = ψ := by
  refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext hC) (MonoidHom.ext fun x => ?_)
  set m : ℤ := Multiplicative.toAdd x
  have hx : x = Multiplicative.ofAdd m := rfl
  rw [hx]
  change φ (LaurentPolynomial.T m) = ψ (LaurentPolynomial.T m)
  have hTm1 : φ (LaurentPolynomial.T (-1)) = ψ (LaurentPolynomial.T (-1)) := by
    have h1 : φ (LaurentPolynomial.T 1) * φ (LaurentPolynomial.T (-1)) = 1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
    have h2 : ψ (LaurentPolynomial.T (-1)) * ψ (LaurentPolynomial.T 1) = 1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]
    calc φ (LaurentPolynomial.T (-1))
        = (ψ (LaurentPolynomial.T (-1)) * ψ (LaurentPolynomial.T 1)) *
            φ (LaurentPolynomial.T (-1)) := by rw [h2, one_mul]
      _ = ψ (LaurentPolynomial.T (-1)) *
            (φ (LaurentPolynomial.T 1) * φ (LaurentPolynomial.T (-1))) := by rw [← hT, mul_assoc]
      _ = ψ (LaurentPolynomial.T (-1)) := by rw [h1, mul_one]
  induction m with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ k ih =>
    rw [LaurentPolynomial.T_add, map_mul, map_mul, ih, hT]
  | pred k ih =>
    have hk : -(k : ℤ) - 1 = -(k : ℤ) + (-1) := by ring
    rw [hk, LaurentPolynomial.T_add, map_mul, map_mul, ih, hTm1]

private lemma laurentTwistHom_id (R : Type) [CommRing R] :
    laurentTwistHom (RingHom.id R) 1 1 = RingHom.id (LaurentPolynomial R) := by
  refine laurent_hom_ext (fun r => by simp [laurentTwistHom_C]) ?_
  simp [laurentTwistHom_T]

private lemma laurentTwistHom_comp {R S Q : Type} [CommRing R] [CommRing S] [CommRing Q]
    (ρ : R →+* S) (σ : S →+* Q) (u : Sˣ) (v : Qˣ) (ε δ : ℤ) :
    (laurentTwistHom σ v δ).comp (laurentTwistHom ρ u ε) =
      laurentTwistHom (σ.comp ρ) (Units.map σ.toMonoidHom u * v ^ ε) (δ * ε) := by
  refine laurent_hom_ext (fun r => by simp [laurentTwistHom_C]) ?_
  simp only [RingHom.comp_apply, laurentTwistHom_T, zpow_one, mul_one, map_mul,
    laurentTwistHom_C, Units.val_mul, Units.coe_map]
  rw [← mul_assoc]; rfl

private lemma laurent_aut_of_domain {A : Type} [CommRing A] [IsDomain A]
    (φ ψ : LaurentPolynomial A →+* LaurentPolynomial A)
    (hφC : ∀ a : A, φ (LaurentPolynomial.C a) = LaurentPolynomial.C a)
    (hψC : ∀ a : A, ψ (LaurentPolynomial.C a) = LaurentPolynomial.C a)
    (hcomp : ψ.comp φ = RingHom.id _) :
    ∃ (u : Aˣ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ φ = laurentTwistHom (RingHom.id A) u ε := by
  obtain ⟨u, m, hu⟩ := laurent_unit_of_domain (Units.map φ.toMonoidHom (laurentUnitT A 1))
  obtain ⟨v, n, hv⟩ := laurent_unit_of_domain (Units.map ψ.toMonoidHom (laurentUnitT A 1))
  have hφeq : φ = laurentTwistHom (RingHom.id A) u m := by
    refine laurent_hom_ext (fun a => by simp [hφC, laurentTwistHom_C]) ?_
    simpa [laurentTwistHom_T, laurentUnitT] using hu
  have hψeq : ψ = laurentTwistHom (RingHom.id A) v n := by
    refine laurent_hom_ext (fun a => by simp [hψC, laurentTwistHom_C]) ?_
    simpa [laurentTwistHom_T, laurentUnitT] using hv
  have h1 : (laurentTwistHom (RingHom.id A) v n).comp (laurentTwistHom (RingHom.id A) u m) =
      RingHom.id _ := by rwa [← hφeq, ← hψeq]
  rw [laurentTwistHom_comp] at h1
  have hT := DFunLike.congr_fun h1 (LaurentPolynomial.T 1)
  simp only [laurentTwistHom_T, zpow_one, mul_one, RingHom.id_apply] at hT
  have hT' : LaurentPolynomial.C ((Units.map (RingHom.id A).toMonoidHom u * v ^ m).val) *
      LaurentPolynomial.T (n * m) = LaurentPolynomial.C 1 * LaurentPolynomial.T 1 := by
    simpa using hT
  have hnm : n * m = 1 := (laurent_monomial_inj (Units.ne_zero _) hT').2
  have hm : m = 1 ∨ m = -1 :=
    (Int.eq_one_or_neg_one_of_mul_eq_one' hnm).imp And.right And.right
  exact ⟨u, m, hm, hφeq⟩

/-! ### Part 2: Base change of `Spec ℂ[T, T⁻¹]` and `Spec R[t]` -/

private noncomputable def specRingEquivIso {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) : Spec (.of S) ≅ Spec (.of R) where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← Spec.map_id]; congr 1; ext x; exact e.apply_symm_apply x
  inv_hom_id := by
    rw [← Spec.map_comp, ← Spec.map_id]; congr 1; ext x; exact e.symm_apply_apply x

private noncomputable def tensorLaurentEquiv (K R : Type) [CommRing K] [CommRing R] [Algebra K R] :
    (R ⊗[K] LaurentPolynomial K) ≃ₐ[R] LaurentPolynomial R := by
  let fK : LaurentPolynomial K →ₐ[K] LaurentPolynomial R :=
    { toRingHom := laurentTwistHom (algebraMap K R) 1 1
      commutes' := fun k => laurentTwistHom_C (algebraMap K R) 1 1 k }
  let fwd : (R ⊗[K] LaurentPolynomial K) →ₐ[R] LaurentPolynomial R :=
    Algebra.TensorProduct.lift (Algebra.ofId R (LaurentPolynomial R)) fK
      fun _ _ => Commute.all _ _
  let bwdHom : LaurentPolynomial R →+* (R ⊗[K] LaurentPolynomial K) :=
    AddMonoidAlgebra.liftNCRingHom
      (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := R) (B := LaurentPolynomial K))
      ((Units.coeHom (R ⊗[K] LaurentPolynomial K)).comp
        (zpowersHom (R ⊗[K] LaurentPolynomial K)ˣ
          (Units.map (Algebra.TensorProduct.includeRight (R := K) (A := R)
            (B := LaurentPolynomial K)).toRingHom.toMonoidHom (laurentUnitT K 1))))
      fun _ _ => Commute.all _ _
  have hbwdC : ∀ r : R, bwdHom (LaurentPolynomial.C r) = r ⊗ₜ[K] 1 := fun r => by
    change bwdHom (AddMonoidAlgebra.single 0 r) = _
    dsimp only [bwdHom]
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp
  have hbwdT1 : bwdHom (LaurentPolynomial.T 1) = 1 ⊗ₜ[K] LaurentPolynomial.T 1 := by
    dsimp only [bwdHom, LaurentPolynomial.T]
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp [laurentUnitT]
  let bwd : LaurentPolynomial R →ₐ[R] (R ⊗[K] LaurentPolynomial K) :=
    { toRingHom := bwdHom, commutes' := hbwdC }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.coe_ringHom_injective
    refine laurent_hom_ext (fun r => ?_) ?_
    · change fwd (bwdHom (LaurentPolynomial.C r)) = LaurentPolynomial.C r
      rw [hbwdC, Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
    · change fwd (bwdHom (LaurentPolynomial.T 1)) = LaurentPolynomial.T 1
      rw [hbwdT1, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      change laurentTwistHom (algebraMap K R) 1 1 (LaurentPolynomial.T 1) = _
      simp [laurentTwistHom_T]
  · refine Algebra.TensorProduct.ext (AlgHom.ext fun r => ?_) ?_
    · change bwdHom (fwd (r ⊗ₜ[K] 1)) = r ⊗ₜ[K] 1
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; exact hbwdC r
    · have hrr : RingHom.comp (bwdHom.comp fwd.toRingHom)
            (Algebra.TensorProduct.includeRight (R := K) (A := R)
              (B := LaurentPolynomial K)).toRingHom =
          (Algebra.TensorProduct.includeRight (R := K) (A := R)
            (B := LaurentPolynomial K)).toRingHom := by
        refine laurent_hom_ext (R := K) (S := TensorProduct K R (LaurentPolynomial K))
          (fun k => ?_) ?_
        · change bwdHom (fwd (1 ⊗ₜ[K] LaurentPolynomial.C k)) = 1 ⊗ₜ[K] LaurentPolynomial.C k
          rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
          change bwdHom (laurentTwistHom (algebraMap K R) 1 1 (LaurentPolynomial.C k)) = _
          rw [laurentTwistHom_C, hbwdC]
          have hL : algebraMap K R k = k • (1 : R) := Algebra.algebraMap_eq_smul_one k
          have hR : (LaurentPolynomial.C k : LaurentPolynomial K) =
              k • (1 : LaurentPolynomial K) := by
            change AddMonoidAlgebra.single 0 k = k • AddMonoidAlgebra.single 0 (1 : K)
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hL, hR, TensorProduct.smul_tmul]
        · change bwdHom (fwd (1 ⊗ₜ[K] LaurentPolynomial.T 1)) = 1 ⊗ₜ[K] LaurentPolynomial.T 1
          rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
          change bwdHom (laurentTwistHom (algebraMap K R) 1 1 (LaurentPolynomial.T 1)) = _
          rw [laurentTwistHom_T]; simp [hbwdT1]
      exact AlgHom.ext fun q => DFunLike.congr_fun hrr q

private lemma tensorLaurentEquiv_tmul (K R : Type) [CommRing K] [CommRing R] [Algebra K R]
    (r : R) (p : LaurentPolynomial K) :
    tensorLaurentEquiv K R (r ⊗ₜ[K] p) =
      LaurentPolynomial.C r * laurentTwistHom (algebraMap K R) 1 1 p := by
  simp [tensorLaurentEquiv]; rfl

private lemma tensorLaurentEquiv_symm_C (K R : Type) [CommRing K] [CommRing R] [Algebra K R]
    (r : R) :
    (tensorLaurentEquiv K R).symm (LaurentPolynomial.C r) = r ⊗ₜ[K] 1 :=
  (tensorLaurentEquiv K R).symm.commutes r

private noncomputable def pullbackCStarIso {R : Type} [CommRing R] (pR : Spec (.of R) ⟶ baseC) :
    pullback pR puncturedLineToC ≅ Spec (.of (LaurentPolynomial R)) :=
  letI : Algebra ℂ R := ((Spec.homEquiv pR).hom).toAlgebra
  have hpR : pR = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) :=
    (Spec.homEquiv.symm_apply_apply pR).symm
  pullback.congrHom hpR rfl ≪≫
    pullbackSpecIso ℂ R (LaurentPolynomial ℂ) ≪≫
    specRingEquivIso (tensorLaurentEquiv ℂ R).symm.toRingEquiv

private lemma pullbackCStarIso_hom_fst {R : Type} [CommRing R] (pR : Spec (.of R) ⟶ baseC) :
    (pullbackCStarIso pR).hom ≫
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.C (R := R))) =
      pullback.fst pR puncturedLineToC := by
  let _ : Algebra ℂ R := ((Spec.homEquiv pR).hom).toAlgebra
  have hpR : pR = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) :=
    (Spec.homEquiv.symm_apply_apply pR).symm
  have hc2 : Spec.map (CommRingCat.ofHom (tensorLaurentEquiv ℂ R).symm.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.C (R := R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[ℂ] LaurentPolynomial ℂ))) := by
    rw [← Spec.map_comp]; congr 1; ext r; exact tensorLaurentEquiv_symm_C ℂ R r
  change ((pullback.congrHom hpR rfl).hom ≫
      (pullbackSpecIso ℂ R (LaurentPolynomial ℂ)).hom ≫
      Spec.map (CommRingCat.ofHom (tensorLaurentEquiv ℂ R).symm.toRingEquiv.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.C (R := R))) = _
  rw [Category.assoc, Category.assoc, hc2, pullbackSpecIso_hom_fst', pullback.congrHom_hom,
    pullback.lift_fst, Category.comp_id]; rfl

private lemma isPullback_specLaurent {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (laurentTwistHom ρ 1 1)))
      (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C (R := S))))
      (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C (R := R))))
      (Spec.map (CommRingCat.ofHom ρ)) := by
  let _ : Algebra R S := ρ.toAlgebra
  let e : Spec (.of (LaurentPolynomial S)) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R)))) :=
    specRingEquivIso (tensorLaurentEquiv R S).toRingEquiv ≪≫
      (pullbackSpecIso R S (LaurentPolynomial R)).symm
  have hfst : e.hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.C (R := S))) := by
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, specRingEquivIso]
    rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp]
    refine congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun s => ?_))
    change tensorLaurentEquiv R S (s ⊗ₜ[R] 1) = LaurentPolynomial.C s
    simp [tensorLaurentEquiv_tmul]
  have hsnd : e.hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (laurentTwistHom ρ 1 1)) := by
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, specRingEquivIso]
    rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
    refine congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun p => ?_))
    change tensorLaurentEquiv R S (1 ⊗ₜ[R] p) = laurentTwistHom ρ 1 1 p
    simp [tensorLaurentEquiv_tmul]; rfl
  exact (IsPullback.of_hasPullback
    (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R))))).flip.of_iso
    e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [← hsnd]) (by simp [← hfst]) (by simp; rfl) (by simp)

private noncomputable def tensorPolyEquiv (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    (S ⊗[R] Polynomial R) ≃ₐ[S] Polynomial S := by
  let fR : Polynomial R →ₐ[R] Polynomial S :=
    Polynomial.aeval (Polynomial.X : Polynomial S)
  let fwd : (S ⊗[R] Polynomial R) →ₐ[S] Polynomial S :=
    Algebra.TensorProduct.lift (Algebra.ofId S (Polynomial S)) fR fun _ _ => Commute.all _ _
  let bwd : Polynomial S →ₐ[S] (S ⊗[R] Polynomial R) :=
    Polynomial.aeval ((1 : S) ⊗ₜ[R] (Polynomial.X : Polynomial R))
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · exact Polynomial.algHom_ext (by simp [fwd, bwd, fR])
  · refine Algebra.TensorProduct.ext (AlgHom.ext fun s => by simp [fwd, bwd]) ?_
    exact Polynomial.algHom_ext (by simp [fwd, bwd, fR])

private lemma isPullback_specPoly {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ρ)))
      (Spec.map (CommRingCat.ofHom (Polynomial.C (R := S))))
      (Spec.map (CommRingCat.ofHom (Polynomial.C (R := R))))
      (Spec.map (CommRingCat.ofHom ρ)) := by
  let _ : Algebra R S := ρ.toAlgebra
  let e : Spec (.of (Polynomial S)) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))) :=
    specRingEquivIso (tensorPolyEquiv R S).toRingEquiv ≪≫
      (pullbackSpecIso R S (Polynomial R)).symm
  have hfst : e.hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Polynomial.C (R := S))) := by
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, specRingEquivIso]
    rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp]
    refine congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun s => (tensorPolyEquiv R S).commutes s))
  have hsnd : e.hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ρ)) := by
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, specRingEquivIso]
    rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
    refine congr_arg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext' (RingHom.ext fun r => ?_) ?_))
    · simp [tensorPolyEquiv]; rfl
    · simp [tensorPolyEquiv]
  exact (IsPullback.of_hasPullback
    (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))))).flip.of_iso
    e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [← hsnd]) (by simp [← hfst]) (by simp) (by simp)

/-! ### Part 3: Graded semilinear maps and standard affine charts on `ℙ¹_R` -/

private noncomputable def semilinearRingHom {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (M : Matrix (Fin 2) (Fin 2) S) :
    MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) S :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp ρ)
    fun a => ∑ b : Fin 2, MvPolynomial.C (M a b) * MvPolynomial.X b

private lemma semilinearRingHom_mem {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (M : Matrix (Fin 2) (Fin 2) S) {n : ℕ} {p : MvPolynomial (Fin 2) R}
    (hp : p ∈ polyTwoGrading R n) :
    semilinearRingHom ρ M p ∈ polyTwoGrading S n := by
  change (semilinearRingHom ρ M p).IsHomogeneous n
  change p.IsHomogeneous n at hp
  rw [MvPolynomial.as_sum p, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hdn : ∑ i : Fin 2, d i = n := by
    rw [← hp (MvPolynomial.mem_support_iff.mp hd)]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hC : semilinearRingHom ρ M (MvPolynomial.C (MvPolynomial.coeff d p)) =
      MvPolynomial.C (ρ (MvPolynomial.coeff d p)) := by
    simp [semilinearRingHom]
  rw [hC]
  have hprod : (∏ a ∈ d.support,
      (semilinearRingHom ρ M (MvPolynomial.X a)) ^ d a).IsHomogeneous
      (∑ a ∈ d.support, d a) := by
    have h1 : ∀ a : Fin 2, (semilinearRingHom ρ M (MvPolynomial.X a)).IsHomogeneous 1 := by
      intro a
      simp only [semilinearRingHom, MvPolynomial.eval₂Hom_X']
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => ?_
      simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (M a b)).mul
        (MvPolynomial.isHomogeneous_X S b)
    classical
    induction d.support using Finset.induction_on with
    | empty => simp [MvPolynomial.isHomogeneous_one]
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has]
      simpa [smul_eq_mul, mul_one] using ((h1 a).pow (d a)).mul ih
  have hsum : ∑ a ∈ d.support, d a = n := by
    rw [← hdn]
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    simpa using ha
  rw [hsum] at hprod
  have hres := (MvPolynomial.isHomogeneous_C (Fin 2) (ρ (MvPolynomial.coeff d p))).mul hprod
  rw [zero_add] at hres
  simpa only [map_pow] using hres

private noncomputable def gradedSemilinear {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (M : Matrix (Fin 2) (Fin 2) S) :
    polyTwoGrading R →+*ᵍ polyTwoGrading S where
  toRingHom := semilinearRingHom ρ M
  map_mem hp := semilinearRingHom_mem ρ M hp

private lemma isGradedSemilinear_gradedSemilinear {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (M : Matrix (Fin 2) (Fin 2) S) :
    IsGradedSemilinearMap ρ M (gradedSemilinear ρ M) :=
  ⟨fun r => by simp [gradedSemilinear, semilinearRingHom],
   fun a => by simp [gradedSemilinear, semilinearRingHom]⟩

private lemma gradedSemilinear_id (R : Type) [CommRing R] :
    gradedSemilinear (RingHom.id R) (1 : Matrix (Fin 2) (Fin 2) R) =
      GradedRingHom.id (polyTwoGrading R) := by
  have heq : (gradedSemilinear (RingHom.id R) (1 : Matrix (Fin 2) (Fin 2) R)).toRingHom =
      (GradedRingHom.id (polyTwoGrading R)).toRingHom :=
    MvPolynomial.ringHom_ext
      (fun r => by
        change semilinearRingHom _ _ (MvPolynomial.C r) = MvPolynomial.C r
        simp [semilinearRingHom])
      (fun a => by
        change semilinearRingHom _ _ (MvPolynomial.X a) = MvPolynomial.X a
        simp [semilinearRingHom, Matrix.one_apply])
  exact DFunLike.ext _ _ fun p => DFunLike.congr_fun heq p

private lemma gradedSemilinear_comp {R S Q : Type} [CommRing R] [CommRing S] [CommRing Q]
    (ρ : R →+* S) (σ : S →+* Q) (M : Matrix (Fin 2) (Fin 2) S) (N : Matrix (Fin 2) (Fin 2) Q) :
    (gradedSemilinear σ N).comp (gradedSemilinear ρ M) =
      gradedSemilinear (σ.comp ρ) (M.map σ * N) := by
  have heq : ((gradedSemilinear σ N).toRingHom).comp (gradedSemilinear ρ M).toRingHom =
      (gradedSemilinear (σ.comp ρ) (M.map σ * N)).toRingHom :=
    MvPolynomial.ringHom_ext
      (fun r => by
        change semilinearRingHom σ N (semilinearRingHom ρ M (MvPolynomial.C r)) =
          semilinearRingHom (σ.comp ρ) (M.map σ * N) (MvPolynomial.C r)
        simp [semilinearRingHom])
      (fun a => by
        change semilinearRingHom σ N (semilinearRingHom ρ M (MvPolynomial.X a)) =
          semilinearRingHom (σ.comp ρ) (M.map σ * N) (MvPolynomial.X a)
        simp only [semilinearRingHom, MvPolynomial.eval₂Hom_X', map_mul,
          MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Matrix.mul_apply, Matrix.map_apply,
          Fin.sum_univ_two, map_add]
        ring)
  exact DFunLike.ext _ _ fun p => DFunLike.congr_fun heq p

private noncomputable def diagMat {S : Type} [CommRing S] (u : S) : Matrix (Fin 2) (Fin 2) S :=
  Matrix.diagonal ![u, 1]

private lemma diagMat_one (S : Type) [CommRing S] :
    diagMat (1 : S) = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [diagMat]

private lemma diagMat_mul {S : Type} [CommRing S] (u v : S) :
    diagMat u * diagMat v = diagMat (u * v) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [diagMat]

private lemma diagMat_map {S Q : Type} [CommRing S] [CommRing Q] (σ : S →+* Q) (u : S) :
    (diagMat u).map σ = diagMat (σ u) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [diagMat]

private lemma gradedSemilinear_diag_X0 {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (u : S) :
    gradedSemilinear ρ (diagMat u) (MvPolynomial.X 0) =
      MvPolynomial.C u * MvPolynomial.X 0 := by
  simp [gradedSemilinear, semilinearRingHom, diagMat, Fin.sum_univ_two]

private lemma gradedSemilinear_diag_X1 {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (u : S) :
    gradedSemilinear ρ (diagMat u) (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [gradedSemilinear, semilinearRingHom, diagMat, Fin.sum_univ_two]

private lemma irrelevant_le_span_X (S : Type) [CommRing S] :
    (HomogeneousIdeal.irrelevant (polyTwoGrading S)).toIdeal ≤
      Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)} := by
  intro p hp
  have hc0 : MvPolynomial.coeff 0 p = 0 := by
    have h0 : (DirectSum.decompose (polyTwoGrading S) p 0 : MvPolynomial (Fin 2) S) = 0 := by
      change p ∈ HomogeneousIdeal.irrelevant (polyTwoGrading S) at hp
      rw [HomogeneousIdeal.mem_irrelevant_iff] at hp
      exact hp
    have hdeg_hom : ∀ (d : Fin 2 →₀ ℕ) (c : S),
        MvPolynomial.monomial d c ∈ polyTwoGrading S (Finsupp.degree d) := fun d c =>
      MvPolynomial.isHomogeneous_monomial c
        (by simp [Finsupp.degree])
    have hcomp : ∀ q : MvPolynomial (Fin 2) S,
        (DirectSum.decompose (polyTwoGrading S) q 0 : MvPolynomial (Fin 2) S) =
          MvPolynomial.homogeneousComponent 0 q := fun q => by
      induction q using MvPolynomial.induction_on' with
      | add u v hu hv =>
        rw [DirectSum.decompose_add, map_add]
        exact congr_arg₂ (· + ·) hu hv
      | monomial d c =>
        by_cases hd0 : Finsupp.degree d = 0
        · have hmh : MvPolynomial.homogeneousComponent 0 (MvPolynomial.monomial d c) =
              MvPolynomial.monomial d c := by
            ext e; simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
            by_cases hde : d = e
            · subst hde; simp [hd0]
            · simp [hde]
          rw [hmh]
          exact DirectSum.decompose_of_mem_same (polyTwoGrading S) (hd0 ▸ hdeg_hom d c)
        · have hmh : MvPolynomial.homogeneousComponent 0 (MvPolynomial.monomial d c) = 0 := by
            ext e; simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial,
              MvPolynomial.coeff_zero]
            by_cases hde : d = e
            · subst hde; simp [hd0]
            · simp [hde]
          rw [hmh]
          exact DirectSum.decompose_of_mem_ne (polyTwoGrading S) (hdeg_hom d c) hd0
    rw [hcomp p] at h0
    simpa [MvPolynomial.coeff_homogeneousComponent] using congr_arg (MvPolynomial.coeff 0) h0
  rw [MvPolynomial.as_sum p]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hd0 : d ≠ 0 := fun h0 => MvPolynomial.mem_support_iff.mp hd (h0 ▸ hc0)
  have hex : ∃ a : Fin 2, 0 < d a := by
    by_contra hall; push Not at hall
    apply hd0; ext a; exact Nat.eq_zero_of_le_zero (hall a)
  obtain ⟨a, ha⟩ := hex
  rw [MvPolynomial.monomial_eq]
  refine Ideal.mul_mem_left _ _ ?_
  rw [Finsupp.prod]
  have hamem : a ∈ d.support := Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp ha)
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem
    (fun b : Fin 2 => (MvPolynomial.X b : MvPolynomial (Fin 2) S) ^ d b) hamem
  rw [hr]
  refine Ideal.mul_mem_right _ _ ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ha)
  rw [hk]
  rw [pow_succ]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
  fin_cases a <;> simp

private lemma irrelevant_le_diag {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (u : Sˣ) :
    HomogeneousIdeal.irrelevant (polyTwoGrading S) ≤
      (HomogeneousIdeal.irrelevant (polyTwoGrading R)).map (gradedSemilinear ρ (diagMat u.val)) := by
  change (HomogeneousIdeal.irrelevant (polyTwoGrading S)).toIdeal ≤
    Ideal.map (gradedSemilinear ρ (diagMat u.val)).toRingHom
      (HomogeneousIdeal.irrelevant (polyTwoGrading R)).toIdeal
  refine (irrelevant_le_span_X S).trans (Ideal.span_le.mpr ?_)
  have hXmem : ∀ a : Fin 2, MvPolynomial.X a ∈
      (HomogeneousIdeal.irrelevant (polyTwoGrading R)).toIdeal := fun a => by
    change MvPolynomial.X a ∈ HomogeneousIdeal.irrelevant (polyTwoGrading R)
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    exact DirectSum.decompose_of_mem_ne (polyTwoGrading R)
      (MvPolynomial.isHomogeneous_X R a) (by norm_num)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · have h0 := Ideal.mem_map_of_mem (gradedSemilinear ρ (diagMat u.val)).toRingHom (hXmem 0)
    change gradedSemilinear ρ (diagMat u.val) (MvPolynomial.X 0) ∈ _ at h0
    rw [gradedSemilinear_diag_X0] at h0
    have h0' := Ideal.mul_mem_left _ (MvPolynomial.C u.inv) h0
    rwa [← mul_assoc, ← map_mul, u.inv_val, map_one, one_mul] at h0'
  · have h1 := Ideal.mem_map_of_mem (gradedSemilinear ρ (diagMat u.val)).toRingHom (hXmem 1)
    change gradedSemilinear ρ (diagMat u.val) (MvPolynomial.X 1) ∈ _ at h1
    rwa [gradedSemilinear_diag_X1] at h1

private noncomputable def projDiagMap {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (u : Sˣ) : projLine S ⟶ projLine R :=
  Proj.map (gradedSemilinear ρ (diagMat u.val)) (irrelevant_le_diag ρ u)

private lemma projMap_congr {R S : Type} [CommRing R] [CommRing S]
    {φ₁ φ₂ : polyTwoGrading R →+*ᵍ polyTwoGrading S} (h : φ₁ = φ₂)
    (h₁ : HomogeneousIdeal.irrelevant (polyTwoGrading S) ≤
      (HomogeneousIdeal.irrelevant (polyTwoGrading R)).map φ₁)
    (h₂ : HomogeneousIdeal.irrelevant (polyTwoGrading S) ≤
      (HomogeneousIdeal.irrelevant (polyTwoGrading R)).map φ₂) :
    Proj.map φ₁ h₁ = Proj.map φ₂ h₂ := by
  cases h; rfl

private lemma projDiagMap_id (R : Type) [CommRing R] :
    projDiagMap (RingHom.id R) (1 : Rˣ) = 𝟙 (projLine R) := by
  have h1 : gradedSemilinear (RingHom.id R) (diagMat (1 : Rˣ).val) =
      GradedRingHom.id (polyTwoGrading R) := by
    rw [Units.val_one, diagMat_one, gradedSemilinear_id]
  exact (projMap_congr h1 _ _).trans Proj.map_id

private lemma projDiagMap_comp {R S Q : Type} [CommRing R] [CommRing S] [CommRing Q]
    (ρ : R →+* S) (σ : S →+* Q) (u : Sˣ) (v : Qˣ) :
    projDiagMap σ v ≫ projDiagMap ρ u =
      projDiagMap (σ.comp ρ) (Units.map σ.toMonoidHom u * v) := by
  dsimp only [projDiagMap]
  rw [← Proj.map_comp]
  refine projMap_congr ?_ _ _
  rw [gradedSemilinear_comp, diagMat_map, diagMat_mul]; rfl

private lemma val_fromZero_eq {R : Type} [CommRing R]
    (x : Submonoid (MvPolynomial (Fin 2) R)) (r : R) :
    (HomogeneousLocalization.fromZeroRingHom (polyTwoGrading R) x
      (algebraMap R (polyTwoGrading R 0) r)).val =
      algebraMap (MvPolynomial (Fin 2) R) (Localization x) (MvPolynomial.C r) := by
  change Localization.mk ((algebraMap R (polyTwoGrading R 0) r).1) 1 = _
  rw [Localization.mk_one_eq_algebraMap]
  rfl

private noncomputable def hlValRingHom {R : Type} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    HomogeneousLocalization.Away (polyTwoGrading R) f →+* Localization.Away f where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' _ _ := HomogeneousLocalization.val_mul _ _
  map_zero' := HomogeneousLocalization.val_zero
  map_add' _ _ := HomogeneousLocalization.val_add _ _

/-! ### Standard affine charts `D_+(X₁) ≅ Spec R[t]`, `D_+(X₀) ≅ Spec R[s]`,
`D_+(X₀ X₁) ≅ Spec R[t, t⁻¹]` on `projLine R` -/

private lemma isLoc_lift_mk_eq {A B : Type} [CommRing A] [CommRing B] {f : A}
    (g : A →+* B) (hg : ∀ s : Submonoid.powers f, IsUnit (g s.1))
    (a : A) (n : ℕ) (b : B) (hb : g a = g f ^ n * b) :
    IsLocalization.lift (M := Submonoid.powers f) hg
      (Localization.mk a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)) = b := by
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simpa only [map_pow, mul_comm b] using hb

private noncomputable def polyToAway (R : Type) [CommRing R] (k : Fin 2) :
    Polynomial R →+* HomogeneousLocalization.Away (polyTwoGrading R) (MvPolynomial.X k) :=
  letI : GradedAlgebra (polyTwoGrading R) := MvPolynomial.gradedAlgebra
  Polynomial.eval₂RingHom
    ((HomogeneousLocalization.fromZeroRingHom (polyTwoGrading R) _).comp
      (algebraMap R (polyTwoGrading R 0)))
    (HomogeneousLocalization.Away.mk (polyTwoGrading R)
      (show MvPolynomial.X k ∈ polyTwoGrading R 1 from MvPolynomial.isHomogeneous_X R k) 1 (MvPolynomial.X (1 - k))
      (by simpa using MvPolynomial.isHomogeneous_X R (1 - k)))

private noncomputable def awayToPoly (R : Type) [CommRing R] (k : Fin 2) :
    HomogeneousLocalization.Away (polyTwoGrading R) (MvPolynomial.X k) →+* Polynomial R := by
  let _ : GradedAlgebra (polyTwoGrading R) := MvPolynomial.gradedAlgebra
  let ev : MvPolynomial (Fin 2) R →+* Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C (fun a => if a = k then 1 else Polynomial.X)
  have hunit : ∀ s : Submonoid.powers (MvPolynomial.X k), IsUnit (ev s.1) := by
    rintro ⟨_, n, rfl⟩
    simp [ev]
  exact (IsLocalization.lift hunit).comp (hlValRingHom _)

private lemma polyToAway_left_inv (R : Type) [CommRing R] (k : Fin 2) :
    (awayToPoly R k).comp (polyToAway R k) = RingHom.id (Polynomial R) := by
  let _ : GradedAlgebra (polyTwoGrading R) := MvPolynomial.gradedAlgebra
  refine Polynomial.ringHom_ext' (RingHom.ext fun r => ?_) ?_
  · dsimp only [RingHom.comp_apply, RingHom.id_apply, polyToAway, awayToPoly]
    change IsLocalization.lift _ ((polyToAway R k (Polynomial.C r)).val) = _
    have hv : (polyToAway R k (Polynomial.C r)).val =
        algebraMap (MvPolynomial (Fin 2) R) _ (MvPolynomial.C r) := by
      dsimp only [polyToAway]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
        val_fromZero_eq]
    rw [hv, IsLocalization.lift_eq]; simp
  · dsimp only [RingHom.comp_apply, RingHom.id_apply, awayToPoly]
    change IsLocalization.lift _ ((polyToAway R k Polynomial.X).val) = _
    have hv : (polyToAway R k Polynomial.X).val =
        Localization.mk (MvPolynomial.X (1 - k))
          (⟨(MvPolynomial.X k) ^ 1, 1, rfl⟩ : Submonoid.powers (MvPolynomial.X k)) := by
      dsimp only [polyToAway]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]; rfl
    have hne : (1 - k : Fin 2) ≠ k := by fin_cases k <;> omega
    rw [hv]; refine isLoc_lift_mk_eq _ _ _ 1 _ ?_
    simp [hne]

private lemma polyToAway_right_inv (R : Type) [CommRing R] (k : Fin 2) :
    (polyToAway R k).comp (awayToPoly R k) = RingHom.id _ := by
  let _ : GradedAlgebra (polyTwoGrading R) := MvPolynomial.gradedAlgebra
  refine RingHom.ext fun z => ?_
  obtain ⟨n, a, ha, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (polyTwoGrading R)
      (f := MvPolynomial.X k) (d := 1) (show MvPolynomial.X k ∈ polyTwoGrading R 1 from MvPolynomial.isHomogeneous_X R k) z
  have hev : awayToPoly R k (HomogeneousLocalization.Away.mk (polyTwoGrading R)
      (show MvPolynomial.X k ∈ polyTwoGrading R 1 from MvPolynomial.isHomogeneous_X R k) n a ha) =
      MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = k then 1 else Polynomial.X) a := by
    dsimp only [awayToPoly, RingHom.comp_apply]
    change IsLocalization.lift _ (HomogeneousLocalization.Away.mk (polyTwoGrading R) (show MvPolynomial.X k ∈ polyTwoGrading R 1 from MvPolynomial.isHomogeneous_X R k) n a ha).val = _
    rw [HomogeneousLocalization.Away.val_mk]
    refine isLoc_lift_mk_eq _ _ _ n _ ?_
    simp
  dsimp only [RingHom.comp_apply, RingHom.id_apply]
  rw [hev]
  have ha' : a.IsHomogeneous n := by simpa [smul_eq_mul] using ha
  apply HomogeneousLocalization.val_injective
  conv_lhs => rw [MvPolynomial.as_sum a]
  simp only [map_sum]
  change (hlValRingHom _) (∑ _ ∈ _, _) = _
  rw [map_sum]; dsimp only [hlValRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [HomogeneousLocalization.Away.val_mk]
  conv_rhs => rw [MvPolynomial.as_sum a]
  rw [Localization.mk_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d k + d (1 - k) = n := by
    have hh := ha' (MvPolynomial.mem_support_iff.mp hd)
    fin_cases k <;> simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype, Fin.sum_univ_two, add_comm] using hh
  have hmon : MvPolynomial.monomial d (a.coeff d) =
      MvPolynomial.C (a.coeff d) * MvPolynomial.X k ^ d k *
        MvPolynomial.X (1 - k) ^ d (1 - k) := by
    rw [MvPolynomial.monomial_eq, mul_assoc]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    fin_cases k <;> simp [Fin.prod_univ_two, mul_comm]
  rw [hmon]
  have hpC : ∀ c : R, (polyToAway R k (Polynomial.C c)).val =
      Localization.mk (MvPolynomial.C c) 1 := fun c => by
    dsimp only [polyToAway]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
      val_fromZero_eq, Localization.mk_one_eq_algebraMap]
  have hpX : (polyToAway R k Polynomial.X).val =
      Localization.mk (MvPolynomial.X (1 - k))
        (⟨(MvPolynomial.X k) ^ 1, 1, rfl⟩ : Submonoid.powers (MvPolynomial.X k)) := by
    dsimp only [polyToAway]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]; rfl
  have hne : (1 - k : Fin 2) ≠ k := by fin_cases k <;> omega
  simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    ↓reduceIte, hne, one_pow, mul_one, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_pow, hpC, hpX]
  have hmkp : ∀ (M : Submonoid (MvPolynomial (Fin 2) R)) (x : MvPolynomial (Fin 2) R)
      (t : M) (m : ℕ), Localization.mk x t ^ m = Localization.mk (x ^ m) (t ^ m) :=
    fun _ x t m => by
      induction m with
      | zero => simp [Localization.mk_one]
      | succ l ih => rw [pow_succ, ih, Localization.mk_mul, ← pow_succ, ← pow_succ]
  have hmkm : ∀ (M : Submonoid (MvPolynomial (Fin 2) R)) (x y : MvPolynomial (Fin 2) R)
      (t₁ t₂ : M), Localization.mk x t₁ * Localization.mk y t₂ =
        Localization.mk (x * y) (t₁ * t₂) :=
    fun _ x y t₁ t₂ => Localization.mk_mul x y t₁ t₂
  rw [hmkp, hmkm, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, pow_one, ← hdn]
  ring

private noncomputable def awayPolyRingEquiv (R : Type) [CommRing R] (k : Fin 2) :
    HomogeneousLocalization.Away (polyTwoGrading R) (MvPolynomial.X k) ≃+* Polynomial R :=
  letI : GradedAlgebra (polyTwoGrading R) := MvPolynomial.gradedAlgebra
  RingEquiv.ofRingHom (awayToPoly R k) (polyToAway R k)
    (polyToAway_left_inv R k) (polyToAway_right_inv R k)

private noncomputable def laurentToAway (R : Type) [CommRing R] :
    LaurentPolynomial R →+* HomogeneousLocalization.Away (polyTwoGrading R)
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) := by
  let _ : GradedAlgebra (polyTwoGrading R) := MvPolynomial.gradedAlgebra
  have h01 : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) ∈ polyTwoGrading R 2 :=
    (MvPolynomial.isHomogeneous_X R 0).mul (MvPolynomial.isHomogeneous_X R 1)
  let tPos : HomogeneousLocalization.Away (polyTwoGrading R)
      (MvPolynomial.X 0 * MvPolynomial.X 1) :=
    HomogeneousLocalization.Away.mk (polyTwoGrading R) h01 1
      (MvPolynomial.X 0 ^ 2) (by simpa using (MvPolynomial.isHomogeneous_X R 0).pow 2)
  let tNeg : HomogeneousLocalization.Away (polyTwoGrading R)
      (MvPolynomial.X 0 * MvPolynomial.X 1) :=
    HomogeneousLocalization.Away.mk (polyTwoGrading R) h01 1
      (MvPolynomial.X 1 ^ 2) (by simpa using (MvPolynomial.isHomogeneous_X R 1).pow 2)
  have hmul : tPos * tNeg = 1 := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
    dsimp only [tPos, tNeg]
    rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩
  let uT : (HomogeneousLocalization.Away (polyTwoGrading R)
      (MvPolynomial.X 0 * MvPolynomial.X 1))ˣ :=
    ⟨tPos, tNeg, hmul, mul_comm tPos tNeg ▸ hmul⟩
  exact AddMonoidAlgebra.liftNCRingHom
    ((HomogeneousLocalization.fromZeroRingHom (polyTwoGrading R) _).comp
      (algebraMap R (polyTwoGrading R 0)))
    ((Units.coeHom _).comp (zpowersHom _ uT))
    fun _ _ => Commute.all _ _

private noncomputable def awayToLaurent (R : Type) [CommRing R] :
    HomogeneousLocalization.Away (polyTwoGrading R)
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) →+* LaurentPolynomial R := by
  let _ : GradedAlgebra (polyTwoGrading R) := MvPolynomial.gradedAlgebra
  let ev : MvPolynomial (Fin 2) R →+* LaurentPolynomial R :=
    MvPolynomial.eval₂Hom LaurentPolynomial.C
      (fun a => if a = 0 then LaurentPolynomial.T 1 else 1)
  have hunit : ∀ s : Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1),
      IsUnit (ev s.1) := by
    rintro ⟨_, n, rfl⟩
    have h10 : (1 : Fin 2) ≠ 0 := by omega
    simp only [ev, map_pow, map_mul, MvPolynomial.eval₂Hom_X', ↓reduceIte, h10, mul_one]
    exact (laurentUnitT R 1).isUnit.pow n
  exact (IsLocalization.lift hunit).comp (hlValRingHom _)

private lemma laurentToAway_T1_val (R : Type) [CommRing R] :
    (laurentToAway R (LaurentPolynomial.T 1)).val =
      Localization.mk (MvPolynomial.X (0 : Fin 2) ^ 2)
        (⟨(MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) ^ 1, 1, rfl⟩ :
          Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))) := by
  have h1 : laurentToAway R (LaurentPolynomial.T 1) =
      HomogeneousLocalization.Away.mk (polyTwoGrading R)
        ((MvPolynomial.isHomogeneous_X R 0).mul (MvPolynomial.isHomogeneous_X R 1))
        1 (MvPolynomial.X 0 ^ 2) (by simpa using (MvPolynomial.isHomogeneous_X R 0).pow 2) := by
    change laurentToAway R (AddMonoidAlgebra.single 1 1) = _
    unfold laurentToAway
    dsimp only
    have hzp : ∀ {G : Type} [CommRing G] (v : Gˣ),
        ((Units.coeHom G).comp (zpowersHom Gˣ v)) (Multiplicative.ofAdd (1 : ℤ)) = v.val :=
      fun v => by simp
    rw [AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul, hzp]
  rw [h1]; rfl

private lemma laurentToAway_Tm1_val (R : Type) [CommRing R] :
    (laurentToAway R (LaurentPolynomial.T (-1))).val =
      Localization.mk (MvPolynomial.X (1 : Fin 2) ^ 2)
        (⟨(MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) ^ 1, 1, rfl⟩ :
          Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))) := by
  have h1 : laurentToAway R (LaurentPolynomial.T (-1)) =
      HomogeneousLocalization.Away.mk (polyTwoGrading R)
        ((MvPolynomial.isHomogeneous_X R 0).mul (MvPolynomial.isHomogeneous_X R 1))
        1 (MvPolynomial.X 1 ^ 2) (by simpa using (MvPolynomial.isHomogeneous_X R 1).pow 2) := by
    change laurentToAway R (AddMonoidAlgebra.single (-1) 1) = _
    unfold laurentToAway
    dsimp only
    have hzp : ∀ {G : Type} [CommRing G] (v : Gˣ),
        ((Units.coeHom G).comp (zpowersHom Gˣ v)) (Multiplicative.ofAdd (-1 : ℤ)) = v.inv :=
      fun v => by simp
    rw [AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul, hzp]
  rw [h1]; rfl

private lemma laurentToAway_left_inv (R : Type) [CommRing R] :
    (awayToLaurent R).comp (laurentToAway R) = RingHom.id (LaurentPolynomial R) := by
  refine laurent_hom_ext (fun r => ?_) ?_
  · have h1 : (laurentToAway R (LaurentPolynomial.C r)).val =
        algebraMap (MvPolynomial (Fin 2) R) _ (MvPolynomial.C r) := by
      change (laurentToAway R (AddMonoidAlgebra.single 0 r)).val = _
      dsimp only [laurentToAway]
      rw [AddMonoidAlgebra.liftNCRingHom_single]
      change (HomogeneousLocalization.fromZeroRingHom (polyTwoGrading R) _ _ * 1).val = _
      rw [mul_one]
      exact val_fromZero_eq (Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1)) r
    dsimp only [RingHom.comp_apply, RingHom.id_apply, awayToLaurent]
    change IsLocalization.lift _ (laurentToAway R (LaurentPolynomial.C r)).val = _
    rw [h1, IsLocalization.lift_eq]; simp
  · have h1 : (laurentToAway R (LaurentPolynomial.T 1)).val =
        Localization.mk (MvPolynomial.X (0 : Fin 2) ^ 2)
          (⟨(MvPolynomial.X 0 * MvPolynomial.X 1) ^ 1, 1, rfl⟩ :
            Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1)) := by
      exact laurentToAway_T1_val R
    dsimp only [RingHom.comp_apply, RingHom.id_apply, awayToLaurent]
    change IsLocalization.lift _ (laurentToAway R (LaurentPolynomial.T 1)).val = _
    rw [h1]; refine isLoc_lift_mk_eq _ _ _ 1 _ ?_
    have h10 : (1 : Fin 2) ≠ 0 := by omega
    simp [h10, sq, ← LaurentPolynomial.T_add]

private lemma awayToLaurent_mk (R : Type) [CommRing R]
    (h01 : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) ∈ polyTwoGrading R 2)
    (n : ℕ) (a : MvPolynomial (Fin 2) R) (ha : a ∈ polyTwoGrading R (n • 2)) :
    awayToLaurent R (HomogeneousLocalization.Away.mk (polyTwoGrading R) h01 n a ha) =
      MvPolynomial.eval₂Hom LaurentPolynomial.C
        (fun i : Fin 2 => if i = 0 then LaurentPolynomial.T 1 else 1) a *
        LaurentPolynomial.T (-(n : ℤ)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by omega
  have hTn : ∀ m : ℕ, (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) ^ m =
      LaurentPolynomial.T (m : ℤ) := fun m => by
    induction m with
    | zero => simp
    | succ l ih => rw [pow_succ, ih, ← LaurentPolynomial.T_add]; push_cast; rfl
  dsimp only [awayToLaurent, RingHom.comp_apply]
  change IsLocalization.lift _ (HomogeneousLocalization.Away.mk (polyTwoGrading R) h01 n a ha).val = _
  rw [HomogeneousLocalization.Away.val_mk]
  refine isLoc_lift_mk_eq _ _ _ n _ ?_
  simp only [map_mul, MvPolynomial.eval₂Hom_X', ↓reduceIte, h10, mul_one, hTn n]
  rw [mul_comm (LaurentPolynomial.T (n : ℤ)), mul_assoc, ← LaurentPolynomial.T_add,
    neg_add_cancel, LaurentPolynomial.T_zero, mul_one]

private lemma laurentToAway_C_val (R : Type) [CommRing R] (r : R) :
    (laurentToAway R (LaurentPolynomial.C r)).val =
      algebraMap (MvPolynomial (Fin 2) R) _ (MvPolynomial.C r) := by
  change (laurentToAway R (AddMonoidAlgebra.single 0 r)).val = _
  dsimp only [laurentToAway]
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  change (HomogeneousLocalization.fromZeroRingHom (polyTwoGrading R) _ _ * 1).val = _
  rw [mul_one]
  exact val_fromZero_eq (Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1)) r

private lemma laurentToAway_T_mul (R : Type) [CommRing R] (k : ℤ) :
    (laurentToAway R (LaurentPolynomial.T k)).val *
      algebraMap (MvPolynomial (Fin 2) R) _
        ((MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) ^ k.natAbs) =
    if 0 ≤ k then
      algebraMap (MvPolynomial (Fin 2) R) _ (MvPolynomial.X 0 ^ (2 * k.natAbs))
    else
      algebraMap (MvPolynomial (Fin 2) R) _ (MvPolynomial.X 1 ^ (2 * k.natAbs)) := by
  set f01 : MvPolynomial (Fin 2) R := MvPolynomial.X 0 * MvPolynomial.X 1
  have h01 : f01 ∈ polyTwoGrading R 2 :=
    (MvPolynomial.isHomogeneous_X R 0).mul (MvPolynomial.isHomogeneous_X R 1)
  have hstep : ∀ (x : MvPolynomial (Fin 2) R),
      Localization.mk x (⟨f01 ^ 1, 1, rfl⟩ : Submonoid.powers f01) *
        algebraMap (MvPolynomial (Fin 2) R) (Localization.Away f01) f01 =
      algebraMap (MvPolynomial (Fin 2) R) (Localization.Away f01) x := fun x => by
    rw [← Localization.mk_one_eq_algebraMap (M := Submonoid.powers f01), Localization.mk_mul,
      ← Localization.mk_one_eq_algebraMap (M := Submonoid.powers f01), Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  have hT1 : (laurentToAway R (LaurentPolynomial.T 1)).val *
      algebraMap (MvPolynomial (Fin 2) R) _ f01 =
      algebraMap (MvPolynomial (Fin 2) R) _ (MvPolynomial.X 0 ^ 2) := by
    have hv : (laurentToAway R (LaurentPolynomial.T 1)).val =
        Localization.mk (MvPolynomial.X 0 ^ 2) (⟨f01 ^ 1, 1, rfl⟩ : Submonoid.powers f01) := by
      exact laurentToAway_T1_val R
    rw [hv]; exact hstep _
  have hTm1 : (laurentToAway R (LaurentPolynomial.T (-1))).val *
      algebraMap (MvPolynomial (Fin 2) R) _ f01 =
      algebraMap (MvPolynomial (Fin 2) R) _ (MvPolynomial.X 1 ^ 2) := by
    have hv : (laurentToAway R (LaurentPolynomial.T (-1))).val =
        Localization.mk (MvPolynomial.X 1 ^ 2) (⟨f01 ^ 1, 1, rfl⟩ : Submonoid.powers f01) := by
      exact laurentToAway_Tm1_val R
    rw [hv]; exact hstep _
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast]
    induction m with
    | zero => simp [LaurentPolynomial.T_zero]
    | succ l ih =>
      change (laurentToAway R (LaurentPolynomial.T ((l : ℤ) + 1))).val *
        algebraMap (MvPolynomial (Fin 2) R) _ (f01 ^ (l + 1)) = _
      rw [LaurentPolynomial.T_add, map_mul, HomogeneousLocalization.val_mul,
        pow_succ, map_mul, mul_mul_mul_comm, ih, hT1, ← map_mul, ← pow_add]
      exact congr_arg _ (congr_arg _ (by ring))
  | negSucc m =>
    have hneg : ¬ (0 ≤ Int.negSucc m) := by omega
    simp only [hneg, ↓reduceIte, Int.natAbs_negSucc]
    have haux : ∀ n : ℕ,
        (laurentToAway R (LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)))).val *
          algebraMap (MvPolynomial (Fin 2) R) _ (f01 ^ (n + 1)) =
        algebraMap (MvPolynomial (Fin 2) R) _ (MvPolynomial.X 1 ^ (2 * (n + 1))) := fun n => by
      induction n with
      | zero => simpa using hTm1
      | succ l ih =>
        have heq : (-((l + 1 + 1 : ℕ) : ℤ)) = (-((l + 1 : ℕ) : ℤ)) + (-1) := by omega
        rw [heq, LaurentPolynomial.T_add, map_mul, HomogeneousLocalization.val_mul,
          pow_succ f01 (l + 1), map_mul, mul_mul_mul_comm, ih, hTm1, ← map_mul, ← pow_add]
        exact congr_arg _ (congr_arg _ (by ring))
    exact haux m

private lemma laurentToAway_right_inv (R : Type) [CommRing R] :
    (laurentToAway R).comp (awayToLaurent R) = RingHom.id _ := by
  have h01 : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) ∈ polyTwoGrading R 2 :=
    (MvPolynomial.isHomogeneous_X R 0).mul (MvPolynomial.isHomogeneous_X R 1)
  have h10 : (1 : Fin 2) ≠ 0 := by omega
  have hTpow : ∀ m : ℕ, (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) ^ m =
      LaurentPolynomial.T (m : ℤ) := fun m => by
    induction m with
    | zero => simp
    | succ l ih => rw [pow_succ, ih, ← LaurentPolynomial.T_add]; push_cast; rfl
  refine RingHom.ext fun z => ?_
  obtain ⟨n, a, ha, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (polyTwoGrading R)
      (f := MvPolynomial.X 0 * MvPolynomial.X 1) (d := 2) h01 z
  dsimp only [RingHom.comp_apply, RingHom.id_apply]
  rw [awayToLaurent_mk]
  have ha' : a.IsHomogeneous (n * 2) := by simpa [smul_eq_mul] using ha
  apply HomogeneousLocalization.val_injective
  conv_lhs => rw [MvPolynomial.as_sum a]
  simp only [map_sum, Finset.sum_mul]
  change (hlValRingHom _) (∑ _ ∈ _, _) = _
  rw [map_sum]; dsimp only [hlValRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [HomogeneousLocalization.Away.val_mk]
  conv_rhs => rw [MvPolynomial.as_sum a]
  rw [Localization.mk_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d 0 + d 1 = n * 2 := by
    have hh := ha' (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
      Fin.sum_univ_two] using hh
  have hmon : MvPolynomial.monomial d (a.coeff d) =
      MvPolynomial.C (a.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
    rw [MvPolynomial.monomial_eq, mul_assoc]; congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp [Fin.prod_univ_two]
  set k : ℤ := (d 0 : ℤ) - n
  have hev : MvPolynomial.eval₂Hom LaurentPolynomial.C
      (fun i : Fin 2 => if i = 0 then LaurentPolynomial.T 1 else 1)
      (MvPolynomial.monomial d (a.coeff d)) * LaurentPolynomial.T (-(n : ℤ)) =
      LaurentPolynomial.C (a.coeff d) * LaurentPolynomial.T k := by
    rw [hmon]
    simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      ↓reduceIte, h10, one_pow, mul_one, hTpow, mul_assoc, ← LaurentPolynomial.T_add,
      k, sub_eq_add_neg]
  rw [hev, map_mul, HomogeneousLocalization.val_mul, laurentToAway_C_val]
  let f01 : MvPolynomial (Fin 2) R := MvPolynomial.X 0 * MvPolynomial.X 1
  let sk : Submonoid.powers f01 := ⟨f01 ^ k.natAbs, k.natAbs, rfl⟩
  apply (IsLocalization.map_units
    (M := Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)))
    (Localization.Away (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)))
    sk).mul_right_cancel
  rw [mul_assoc, laurentToAway_T_mul]
  split_ifs with h0
  · rw [← map_mul, ← Localization.mk_one_eq_algebraMap
        (M := Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1)),
      ← Localization.mk_one_eq_algebraMap
        (M := Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1)),
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    dsimp only [sk, f01]
    simp only [OneMemClass.coe_one, one_mul, mul_one, hmon, mul_pow]
    have h1 : 2 * k.natAbs + n = d 0 + k.natAbs := by omega
    have h2 : n = d 1 + k.natAbs := by omega
    calc MvPolynomial.X (0 : Fin 2) ^ n * MvPolynomial.X 1 ^ n *
          (MvPolynomial.C (a.coeff d) * MvPolynomial.X 0 ^ (2 * k.natAbs))
        = MvPolynomial.C (a.coeff d) * MvPolynomial.X 0 ^ (2 * k.natAbs + n) *
            MvPolynomial.X 1 ^ n := by ring
      _ = MvPolynomial.C (a.coeff d) * MvPolynomial.X 0 ^ (d 0 + k.natAbs) *
            MvPolynomial.X 1 ^ (d 1 + k.natAbs) := by rw [h1, h2]
      _ = MvPolynomial.C (a.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 *
            (MvPolynomial.X 0 ^ k.natAbs * MvPolynomial.X 1 ^ k.natAbs) := by ring
  · rw [← map_mul, ← Localization.mk_one_eq_algebraMap
        (M := Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1)),
      ← Localization.mk_one_eq_algebraMap
        (M := Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1)),
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    dsimp only [sk, f01]
    simp only [OneMemClass.coe_one, one_mul, mul_one, hmon, mul_pow]
    have h1 : n = d 0 + k.natAbs := by omega
    have h2 : 2 * k.natAbs + n = d 1 + k.natAbs := by omega
    calc MvPolynomial.X (0 : Fin 2) ^ n * MvPolynomial.X 1 ^ n *
          (MvPolynomial.C (a.coeff d) * MvPolynomial.X 1 ^ (2 * k.natAbs))
        = MvPolynomial.C (a.coeff d) * MvPolynomial.X 0 ^ n *
            MvPolynomial.X 1 ^ (2 * k.natAbs + n) := by ring
      _ = MvPolynomial.C (a.coeff d) * MvPolynomial.X 0 ^ (d 0 + k.natAbs) *
            MvPolynomial.X 1 ^ (d 1 + k.natAbs) := by rw [h2, h1]
      _ = MvPolynomial.C (a.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 *
            (MvPolynomial.X 0 ^ k.natAbs * MvPolynomial.X 1 ^ k.natAbs) := by ring

private noncomputable def awayLaurentRingEquiv (R : Type) [CommRing R] :
    HomogeneousLocalization.Away (polyTwoGrading R)
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) ≃+* LaurentPolynomial R :=
  letI : GradedAlgebra (polyTwoGrading R) := MvPolynomial.gradedAlgebra
  RingEquiv.ofRingHom (awayToLaurent R) (laurentToAway R)
    (laurentToAway_left_inv R) (laurentToAway_right_inv R)

/-! ### Part 3b: Naturality, base change, sections, and punctured locus of `ℙ¹_R` -/

private lemma projChart_mem_X (R : Type) [CommRing R] (k : Fin 2) :
    MvPolynomial.X k ∈ polyTwoGrading R 1 :=
  MvPolynomial.isHomogeneous_X R k

private lemma projChart_mem_X01 (R : Type) [CommRing R] :
    MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 ∈ polyTwoGrading R 2 :=
  (MvPolynomial.isHomogeneous_X R 0).mul (MvPolynomial.isHomogeneous_X R 1)

private noncomputable def projChartι (R : Type) [CommRing R] (k : Fin 2) :
    Spec (.of (Polynomial R)) ⟶ projLine R :=
  (specRingEquivIso (awayPolyRingEquiv R k)).hom ≫
    Proj.awayι (polyTwoGrading R) (MvPolynomial.X k) (projChart_mem_X R k) (by norm_num)

private instance isOpenImmersion_projChartι (R : Type) [CommRing R] (k : Fin 2) :
    IsOpenImmersion (projChartι R k) := by
  dsimp only [projChartι]; infer_instance

private lemma opensRange_projChartι (R : Type) [CommRing R] (k : Fin 2) :
    (projChartι R k).opensRange = Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X k) := by
  dsimp only [projChartι]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

private lemma projChartι_toSpec (R : Type) [CommRing R] (k : Fin 2) :
    projChartι R k ≫ projLineToSpec R = Spec.map (CommRingCat.ofHom Polynomial.C) := by
  have hhom : (specRingEquivIso (awayPolyRingEquiv R k)).hom =
      Spec.map (CommRingCat.ofHom (awayToPoly R k)) := rfl
  dsimp only [projChartι, projLineToSpec]
  rw [hhom, Category.assoc, Proj.awayι_toSpecZero_assoc (polyTwoGrading R) (MvPolynomial.X k)
    (projChart_mem_X R k) (by norm_num), ← Spec.map_comp, ← Spec.map_comp]
  refine congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => ?_))
  change awayToPoly R k (HomogeneousLocalization.fromZeroRingHom (polyTwoGrading R) _
      (algebraMap R (polyTwoGrading R 0) r)) = Polynomial.C r
  have hc : HomogeneousLocalization.fromZeroRingHom (polyTwoGrading R)
      (Submonoid.powers (MvPolynomial.X k)) (algebraMap R (polyTwoGrading R 0) r) =
      polyToAway R k (Polynomial.C r) := by
    dsimp only [polyToAway]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl
  rw [hc]; exact DFunLike.congr_fun (polyToAway_left_inv R k) (Polynomial.C r)

private lemma iSup_projChart_eq_top (R : Type) [CommRing R] :
    ⨆ k : Fin 2, Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X k) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top (𝒜 := polyTwoGrading R) (fun k : Fin 2 => MvPolynomial.X k) ?_
  refine (irrelevant_le_span_X R).trans (Ideal.span_le.mpr ?_)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact Ideal.subset_span ⟨0, rfl⟩
  · exact Ideal.subset_span ⟨1, rfl⟩

private noncomputable def projChartCover (R : Type) [CommRing R] : (projLine R).OpenCover :=
  mkOpenCover (Fin 2) (fun _ => Spec (.of (Polynomial R)))
    (projChartι R) fun x => by
      have hx : x ∈ (⨆ k : Fin 2, Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X k)) := by
        rw [iSup_projChart_eq_top]; trivial
      obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hx
      rw [← opensRange_projChartι] at hk
      exact ⟨k, hk⟩

private lemma projChartι_projDiagMap {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (u : Sˣ) (k : Fin 2) :
    let c : S := if k = 1 then u.val else u.inv
    projChartι S k ≫ projDiagMap ρ u =
      Spec.map (CommRingCat.ofHom
        (Polynomial.eval₂RingHom (Polynomial.C.comp ρ) (Polynomial.C c * Polynomial.X))) ≫
        projChartι R k := by
  intro c
  have hmem : gradedSemilinear ρ (diagMat u.val) (MvPolynomial.X k) ∈ polyTwoGrading S 1 :=
    (gradedSemilinear ρ (diagMat u.val)).map_mem (projChart_mem_X R k)
  set d : S := if k = 0 then u.inv else 1
  have hd_mem : MvPolynomial.C d ∈ polyTwoGrading S 0 := MvPolynomial.isHomogeneous_C (Fin 2) d
  have hfac : MvPolynomial.X k =
      gradedSemilinear ρ (diagMat u.val) (MvPolynomial.X k) * MvPolynomial.C d := by
    fin_cases k
    · have hd0 : d = u.inv := if_pos rfl
      change MvPolynomial.X 0 = gradedSemilinear ρ (diagMat u.val) (MvPolynomial.X 0) * MvPolynomial.C d
      rw [hd0, gradedSemilinear_diag_X0, mul_comm _ (MvPolynomial.C u.inv),
        ← mul_assoc, ← map_mul, u.inv_val, map_one, one_mul]
    · change MvPolynomial.X 1 = gradedSemilinear ρ (diagMat u.val) (MvPolynomial.X 1) * MvPolynomial.C d
      simp [d, gradedSemilinear_diag_X1]
  have haw : Proj.awayι (polyTwoGrading S) (MvPolynomial.X k) (projChart_mem_X S k) (by norm_num) =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.awayMap (polyTwoGrading S) hd_mem hfac)) ≫
      Proj.awayι (polyTwoGrading S) (gradedSemilinear ρ (diagMat u.val) (MvPolynomial.X k))
        hmem (by norm_num) := by
    simpa using (Proj.SpecMap_awayMap_awayι (polyTwoGrading S) hmem (by norm_num) hd_mem hfac).symm
  have hhomS : (specRingEquivIso (awayPolyRingEquiv S k)).hom =
      Spec.map (CommRingCat.ofHom (awayToPoly S k)) := rfl
  have hhomR : (specRingEquivIso (awayPolyRingEquiv R k)).hom =
      Spec.map (CommRingCat.ofHom (awayToPoly R k)) := rfl
  dsimp only [projChartι, projDiagMap]
  rw [hhomS, hhomR, haw, Category.assoc, Category.assoc,
    Proj.awayι_comp_map (gradedSemilinear ρ (diagMat u.val)) (irrelevant_le_diag ρ u)
      (by norm_num : 0 < 1) (MvPolynomial.X k) (projChart_mem_X R k),
    ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  rw [← Category.assoc (Spec.map _), ← Spec.map_comp]
  refine congr_arg (· ≫ _) (congr_arg Spec.map (CommRingCat.hom_ext ?_))
  set ψ : Polynomial R →+* Polynomial S :=
    Polynomial.eval₂RingHom (Polynomial.C.comp ρ) (Polynomial.C c * Polynomial.X)
  set α : HomogeneousLocalization.Away (polyTwoGrading R) (MvPolynomial.X k) →+*
      HomogeneousLocalization.Away (polyTwoGrading S) (MvPolynomial.X k) :=
    (HomogeneousLocalization.awayMap (polyTwoGrading S) hd_mem hfac).comp
      (HomogeneousLocalization.Away.map (gradedSemilinear ρ (diagMat u.val)) (MvPolynomial.X k))
  suffices hcomm : α.comp (polyToAway R k) = (polyToAway S k).comp ψ by
    apply RingHom.ext; intro x
    have hx : polyToAway R k (awayToPoly R k x) = x :=
      DFunLike.congr_fun (polyToAway_right_inv R k) x
    have h1 := congr_arg (awayToPoly S k) (DFunLike.congr_fun hcomm (awayToPoly R k x))
    dsimp only [RingHom.comp_apply] at h1
    have h2 : awayToPoly S k (polyToAway S k (ψ (awayToPoly R k x))) = ψ (awayToPoly R k x) :=
      DFunLike.congr_fun (polyToAway_left_inv S k) (ψ (awayToPoly R k x))
    rw [hx, h2] at h1
    exact h1
  refine Polynomial.ringHom_ext' (RingHom.ext fun r => ?_) ?_
  · apply HomogeneousLocalization.val_injective
    dsimp only [RingHom.comp_apply, α, ψ]
    have hC0 : polyToAway R k (Polynomial.C r) =
        HomogeneousLocalization.Away.mk (polyTwoGrading R) (projChart_mem_X R k) 0
          (MvPolynomial.C r) (by rw [zero_smul]; exact MvPolynomial.isHomogeneous_C (Fin 2) r) := by
      apply HomogeneousLocalization.val_injective
      dsimp only [polyToAway]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
        val_fromZero_eq, HomogeneousLocalization.Away.val_mk, ← Localization.mk_one_eq_algebraMap]; rfl
    rw [hC0, HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
      HomogeneousLocalization.Away.val_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      RingHom.comp_apply]
    dsimp only [polyToAway]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
      val_fromZero_eq,
      ← Localization.mk_one_eq_algebraMap]
    simp only [gradedSemilinear, semilinearRingHom, GradedRingHom.coe_mk,
      MvPolynomial.eval₂Hom_C, pow_zero, RingHom.comp_apply, mul_one]; rfl
  · apply HomogeneousLocalization.val_injective
    dsimp only [RingHom.comp_apply, α, ψ]
    have hX0 : polyToAway R k Polynomial.X =
        HomogeneousLocalization.Away.mk (polyTwoGrading R) (projChart_mem_X R k) 1
          (MvPolynomial.X (1 - k)) (by simpa using projChart_mem_X R (1 - k)) := by
      dsimp only [polyToAway]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [hX0, HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
      HomogeneousLocalization.Away.val_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      map_mul, HomogeneousLocalization.val_mul]
    have hpC : (polyToAway S k (Polynomial.C c)).val = Localization.mk (MvPolynomial.C c) 1 := by
      dsimp only [polyToAway]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
        val_fromZero_eq,
        Localization.mk_one_eq_algebraMap]
    have hpX : (polyToAway S k Polynomial.X).val =
        Localization.mk (MvPolynomial.X (1 - k))
          (⟨(MvPolynomial.X k) ^ 1, 1, rfl⟩ : Submonoid.powers (MvPolynomial.X k)) := by
      dsimp only [polyToAway]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]; rfl
    rw [hpC, hpX, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, pow_one]
    fin_cases k
    · have hd0 : d = u.inv := if_pos rfl
      have hc0 : c = u.inv := if_neg (fun h : (0 : Fin 2) = 1 => nomatch h)
      change MvPolynomial.X 0 * (gradedSemilinear ρ (diagMat u.val) (MvPolynomial.X 1) *
          MvPolynomial.C d) = MvPolynomial.X 0 * (MvPolynomial.C c * MvPolynomial.X 1)
      rw [hd0, hc0, gradedSemilinear_diag_X1]; ring
    · have hd1 : d = 1 := if_neg (fun h : (1 : Fin 2) = 0 => nomatch h)
      have hc1 : c = u.val := if_pos rfl
      change MvPolynomial.X 1 * (gradedSemilinear ρ (diagMat u.val) (MvPolynomial.X 0) *
          MvPolynomial.C d) = MvPolynomial.X 1 * (MvPolynomial.C c * MvPolynomial.X 0)
      rw [hd1, hc1, gradedSemilinear_diag_X0, map_one]; ring

private lemma projDiagMap_toSpec {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (u : Sˣ) :
    projDiagMap ρ u ≫ projLineToSpec R = projLineToSpec S ≫ Spec.map (CommRingCat.ofHom ρ) := by
  refine (projChartCover S).hom_ext _ _ fun k => ?_
  change projChartι S k ≫ projDiagMap ρ u ≫ projLineToSpec R =
    projChartι S k ≫ projLineToSpec S ≫ Spec.map (CommRingCat.ofHom ρ)
  rw [← Category.assoc, projChartι_projDiagMap ρ u k, Category.assoc, projChartι_toSpec R k,
    ← Category.assoc, projChartι_toSpec S k, ← Spec.map_comp, ← Spec.map_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => by simp))

private lemma projBaseChange_preimage_basicOpen {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (k : Fin 2) :
    projDiagMap ρ 1 ⁻¹ᵁ Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X k) =
      Proj.basicOpen (polyTwoGrading S) (MvPolynomial.X k) := by
  have hk : gradedSemilinear ρ (diagMat (1 : Sˣ).val) (MvPolynomial.X k) = MvPolynomial.X k := by
    fin_cases k
    · simp [gradedSemilinear_diag_X0]
    · simp [gradedSemilinear_diag_X1]
  ext p
  change p ∈ Proj.basicOpen (polyTwoGrading S)
      (gradedSemilinear ρ (diagMat (1 : Sˣ).val) (MvPolynomial.X k)) ↔
    p ∈ Proj.basicOpen (polyTwoGrading S) (MvPolynomial.X k)
  rw [hk]

private lemma isPullback_projBaseChange {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) :
    IsPullback (projDiagMap ρ 1) (projLineToSpec S)
      (projLineToSpec R) (Spec.map (CommRingCat.ofHom ρ)) := by
  refine Scheme.isPullback_of_openCover (projDiagMap ρ 1) (projLineToSpec S)
    (projLineToSpec R) (Spec.map (CommRingCat.ofHom ρ)) (projChartCover R) fun k => ?_
  change Fin 2 at k
  have hcomm : projChartι S k ≫ projDiagMap ρ 1 =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ρ)) ≫ projChartι R k := by
    rw [projChartι_projDiagMap ρ 1 k]
    refine congr_arg (· ≫ _) (congr_arg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext' (RingHom.ext fun r => ?_) ?_)))
    · simp
    · simp [Polynomial.eval₂_X]
  have := isOpenImmersion_projChartι S k
  have := isOpenImmersion_projChartι R k
  have hpb_chart : IsPullback (projChartι S k)
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ρ)))
      (projDiagMap ρ 1) (projChartι R k) := by
    refine isPullback_of_openImmersion (projChartι S k)
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ρ)))
      (projDiagMap ρ 1) (projChartι R k) hcomm ?_
    rw [opensRange_projChartι, opensRange_projChartι, projBaseChange_preimage_basicOpen]
  let e : Spec (.of (Polynomial S)) ≅
      pullback (projDiagMap ρ 1) (projChartι R k) := hpb_chart.isoPullback
  have h1 : e.inv ≫ projChartι S k = pullback.fst (projDiagMap ρ 1) (projChartι R k) := by simp [e]
  have h2 : e.inv ≫ Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ρ)) =
      pullback.snd (projDiagMap ρ 1) (projChartι R k) := by simp [e]
  refine (isPullback_specPoly ρ).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ (by simp)
  · exact (Category.comp_id _).trans ((Iso.eq_inv_comp e).mp h2.symm).symm
  · have h1' : projChartι S k = e.hom ≫ pullback.fst (projDiagMap ρ 1) (projChartι R k) :=
      ((Iso.eq_inv_comp e).mp h1.symm).symm
    change Spec.map (CommRingCat.ofHom Polynomial.C) ≫ 𝟙 _ =
      e.hom ≫ pullback.fst (projDiagMap ρ 1) (projChartι R k) ≫ projLineToSpec S
    rw [Category.comp_id, ← Category.assoc, ← h1', projChartι_toSpec S k]
  · dsimp only [projChartCover, mkOpenCover]
    simp [projChartι_toSpec R k]

/-! ### Punctured chart `D_+(X₀ X₁) ≅ Spec R[T, T⁻¹]` and sections `s₀, s_∞` -/

private noncomputable def projPunctι (R : Type) [CommRing R] :
    Spec (.of (LaurentPolynomial R)) ⟶ projLine R :=
  (specRingEquivIso (awayLaurentRingEquiv R)).hom ≫
    Proj.awayι (polyTwoGrading R) (MvPolynomial.X 0 * MvPolynomial.X 1)
      (projChart_mem_X01 R) (by norm_num)

private instance isOpenImmersion_projPunctι (R : Type) [CommRing R] :
    IsOpenImmersion (projPunctι R) := by
  dsimp only [projPunctι]; infer_instance

private lemma opensRange_projPunctι (R : Type) [CommRing R] :
    (projPunctι R).opensRange =
      Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  dsimp only [projPunctι]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

private lemma projPunctι_toSpec (R : Type) [CommRing R] :
    projPunctι R ≫ projLineToSpec R = Spec.map (CommRingCat.ofHom LaurentPolynomial.C) := by
  have hhom : (specRingEquivIso (awayLaurentRingEquiv R)).hom =
      Spec.map (CommRingCat.ofHom (awayToLaurent R)) := rfl
  dsimp only [projPunctι, projLineToSpec]
  rw [hhom, Category.assoc, Proj.awayι_toSpecZero_assoc (polyTwoGrading R)
    (MvPolynomial.X 0 * MvPolynomial.X 1) (projChart_mem_X01 R) (by norm_num),
    ← Spec.map_comp, ← Spec.map_comp]
  refine congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => ?_))
  change awayToLaurent R (HomogeneousLocalization.fromZeroRingHom (polyTwoGrading R) _
      (algebraMap R (polyTwoGrading R 0) r)) = LaurentPolynomial.C r
  have hc : HomogeneousLocalization.fromZeroRingHom (polyTwoGrading R)
      (Submonoid.powers (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) R))
      (algebraMap R (polyTwoGrading R 0) r) = laurentToAway R (LaurentPolynomial.C r) := by
    change _ = laurentToAway R (AddMonoidAlgebra.single 0 r)
    dsimp only [laurentToAway]
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    have hz0 : ∀ {G : Type} [CommRing G] (v : Gˣ),
        ((Units.coeHom G).comp (zpowersHom Gˣ v)) (Multiplicative.ofAdd (0 : ℤ)) = 1 :=
      fun v => by simp
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, hz0, HomogeneousLocalization.val_one, mul_one]; rfl
  rw [hc]; exact DFunLike.congr_fun (laurentToAway_left_inv R) (LaurentPolynomial.C r)

private lemma projPunctι_projDiagMap {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (u : Sˣ) :
    projPunctι S ≫ projDiagMap ρ u =
      Spec.map (CommRingCat.ofHom (laurentTwistHom ρ u 1)) ≫ projPunctι R := by
  set fR : MvPolynomial (Fin 2) R := MvPolynomial.X 0 * MvPolynomial.X 1
  set fS : MvPolynomial (Fin 2) S := MvPolynomial.X 0 * MvPolynomial.X 1
  set g := gradedSemilinear ρ (diagMat u.val)
  have hgf : g fR = MvPolynomial.C u.val * fS := by
    change g (MvPolynomial.X 0 * MvPolynomial.X 1) = _
    rw [map_mul, gradedSemilinear_diag_X0, gradedSemilinear_diag_X1, mul_assoc]
  have hmem : g fR ∈ polyTwoGrading S 2 := g.map_mem (projChart_mem_X01 R)
  have hdu : MvPolynomial.C u.inv ∈ polyTwoGrading S 0 := MvPolynomial.isHomogeneous_C (Fin 2) u.inv
  have hfac : fS = g fR * MvPolynomial.C u.inv := by
    rw [hgf, mul_comm _ (MvPolynomial.C u.inv), ← mul_assoc, ← map_mul, u.inv_val, map_one, one_mul]
  have haw : Proj.awayι (polyTwoGrading S) fS (projChart_mem_X01 S) (by norm_num) =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.awayMap (polyTwoGrading S) hdu hfac)) ≫
      Proj.awayι (polyTwoGrading S) (g fR) hmem (by norm_num) := by
    simpa using (Proj.SpecMap_awayMap_awayι (polyTwoGrading S) hmem (by norm_num) hdu hfac).symm
  have hhomS : (specRingEquivIso (awayLaurentRingEquiv S)).hom =
      Spec.map (CommRingCat.ofHom (awayToLaurent S)) := rfl
  have hhomR : (specRingEquivIso (awayLaurentRingEquiv R)).hom =
      Spec.map (CommRingCat.ofHom (awayToLaurent R)) := rfl
  dsimp only [projPunctι, projDiagMap]
  rw [hhomS, hhomR, haw, Category.assoc, Category.assoc,
    Proj.awayι_comp_map g (irrelevant_le_diag ρ u)
      (by norm_num : 0 < 2) fR (projChart_mem_X01 R),
    ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  rw [← Category.assoc (Spec.map _), ← Spec.map_comp]
  refine congr_arg (· ≫ _) (congr_arg Spec.map (CommRingCat.hom_ext ?_))
  set ψ : LaurentPolynomial R →+* LaurentPolynomial S := laurentTwistHom ρ u 1
  set α : HomogeneousLocalization.Away (polyTwoGrading R) fR →+*
      HomogeneousLocalization.Away (polyTwoGrading S) fS :=
    (HomogeneousLocalization.awayMap (polyTwoGrading S) hdu hfac).comp
      (HomogeneousLocalization.Away.map g fR)
  suffices hcomm : α.comp (laurentToAway R) = (laurentToAway S).comp ψ by
    apply RingHom.ext; intro x
    have hx : laurentToAway R (awayToLaurent R x) = x :=
      DFunLike.congr_fun (laurentToAway_right_inv R) x
    have h1 := congr_arg (awayToLaurent S) (DFunLike.congr_fun hcomm (awayToLaurent R x))
    dsimp only [RingHom.comp_apply] at h1
    have h2 : awayToLaurent S (laurentToAway S (ψ (awayToLaurent R x))) =
        ψ (awayToLaurent R x) :=
      DFunLike.congr_fun (laurentToAway_left_inv S) (ψ (awayToLaurent R x))
    rw [hx, h2] at h1
    exact h1
  refine laurent_hom_ext (fun r => ?_) ?_
  · apply HomogeneousLocalization.val_injective
    dsimp only [RingHom.comp_apply, α, ψ]
    have hr : laurentToAway R (LaurentPolynomial.C r) =
        HomogeneousLocalization.Away.mk (polyTwoGrading R) (projChart_mem_X01 R) 0
          (MvPolynomial.C r) (by rw [zero_smul]; exact MvPolynomial.isHomogeneous_C (Fin 2) r) := by
      apply HomogeneousLocalization.val_injective
      rw [laurentToAway_C_val, HomogeneousLocalization.Away.val_mk,
        ← Localization.mk_one_eq_algebraMap]; rfl
    rw [hr, HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
      HomogeneousLocalization.Away.val_mk, laurentTwistHom_C, laurentToAway_C_val,
      ← Localization.mk_one_eq_algebraMap]
    simp only [g, gradedSemilinear, semilinearRingHom, GradedRingHom.coe_mk,
      MvPolynomial.eval₂Hom_C, pow_zero, RingHom.comp_apply, mul_one]; rfl
  · apply HomogeneousLocalization.val_injective
    dsimp only [RingHom.comp_apply, α, ψ]
    have hT : laurentToAway R (LaurentPolynomial.T 1) =
        HomogeneousLocalization.Away.mk (polyTwoGrading R) (projChart_mem_X01 R) 1
          (MvPolynomial.X 0 ^ 2) (by simpa using (MvPolynomial.isHomogeneous_X R 0).pow 2) := by
      apply HomogeneousLocalization.val_injective
      exact laurentToAway_T1_val R
    have hTS : (laurentToAway S (LaurentPolynomial.T 1)).val =
        Localization.mk (MvPolynomial.X 0 ^ 2) (⟨fS ^ 1, 1, rfl⟩ : Submonoid.powers fS) := by
      exact laurentToAway_T1_val S
    rw [hT, HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
      HomogeneousLocalization.Away.val_mk, laurentTwistHom_T]
    simp only [zpow_one, mul_one, map_mul, HomogeneousLocalization.val_mul, laurentToAway_C_val,
      hTS, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, pow_one, map_pow, g, gradedSemilinear_diag_X0]
    have hmul : MvPolynomial.C u.val * MvPolynomial.C u.inv = (1 : MvPolynomial (Fin 2) S) := by
      rw [← map_mul, u.val_inv, map_one]
    calc fS * ((MvPolynomial.C u.val * MvPolynomial.X (0 : Fin 2)) ^ 2 * MvPolynomial.C u.inv)
        = (MvPolynomial.C u.val * MvPolynomial.C u.inv) *
            (fS * (MvPolynomial.C u.val * MvPolynomial.X (0 : Fin 2) ^ 2)) := by ring
      _ = fS * (MvPolynomial.C u.val * MvPolynomial.X (0 : Fin 2) ^ 2) := by rw [hmul, one_mul]

private noncomputable def evalZeroHom (R : Type) [CommRing R] : Polynomial R →+* R :=
  Polynomial.eval₂RingHom (RingHom.id R) 0

private noncomputable def projSec (R : Type) [CommRing R] (k : Fin 2) :
    Spec (.of R) ⟶ projLine R :=
  Spec.map (CommRingCat.ofHom (evalZeroHom R)) ≫ projChartι R k

private lemma projSec_toSpec (R : Type) [CommRing R] (k : Fin 2) :
    projSec R k ≫ projLineToSpec R = 𝟙 (Spec (.of R)) := by
  dsimp only [projSec]
  rw [Category.assoc, projChartι_toSpec, ← Spec.map_comp, ← Spec.map_id]
  exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => by
    simp [evalZeroHom]))

private lemma projSec_projDiagMap {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (u : Sˣ) (k : Fin 2) :
    projSec S k ≫ projDiagMap ρ u = Spec.map (CommRingCat.ofHom ρ) ≫ projSec R k := by
  dsimp only [projSec]
  rw [Category.assoc, projChartι_projDiagMap ρ u k, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  refine congr_arg (· ≫ _) (congr_arg Spec.map (CommRingCat.hom_ext
    (Polynomial.ringHom_ext' (RingHom.ext fun r => ?_) ?_)))
  · simp [evalZeroHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  · simp [evalZeroHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private lemma projSec_disjoint (R : Type) [CommRing R] :
    Disjoint (Set.range (projSec R 0)) (Set.range (projSec R 1)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨q, rfl⟩ ⟨q', hq⟩
  have hmem0 : projSec R 1 q' ∈ Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X 1) := by
    rw [← opensRange_projChartι]; exact ⟨Spec.map (CommRingCat.ofHom (evalZeroHom R)) q', rfl⟩
  have hmem0' : projSec R 0 q ∈ Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X 1) := hq ▸ hmem0
  have hnot : projSec R 0 q ∉ Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X 1) := by
    dsimp only [projSec, projChartι]
    set p : Spec (.of (Polynomial R)) := Spec.map (CommRingCat.ofHom (evalZeroHom R)) q
    set p' : Spec (.of (HomogeneousLocalization.Away (polyTwoGrading R) (MvPolynomial.X 0))) :=
      (specRingEquivIso (awayPolyRingEquiv R 0)).hom p
    have hX : Polynomial.X ∈ p.asIdeal := by
      change evalZeroHom R Polynomial.X ∈ q.asIdeal
      simp [evalZeroHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have ht : polyToAway R 0 Polynomial.X ∈ p'.asIdeal := by
      have hxp : p'.asIdeal = Ideal.comap (awayToPoly R 0) p.asIdeal := rfl
      rw [hxp, Ideal.mem_comap,
        show awayToPoly R 0 (polyToAway R 0 Polynomial.X) = Polynomial.X from
          DFunLike.congr_fun (polyToAway_left_inv R 0) Polynomial.X]
      exact hX
    intro hmem
    have hpre : p' ∈ Proj.awayι (polyTwoGrading R) (MvPolynomial.X 0)
        (projChart_mem_X R 0) (by norm_num) ⁻¹ᵁ
        Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X 1) := hmem
    rw [Proj.awayι_preimage_basicOpen (polyTwoGrading R) (projChart_mem_X R 0) (by norm_num) (projChart_mem_X R 1) (by norm_num)] at hpre
    have heq : HomogeneousLocalization.Away.isLocalizationElem
        (projChart_mem_X R 0) (projChart_mem_X R 1) = polyToAway R 0 Polynomial.X := by
      apply HomogeneousLocalization.val_injective
      dsimp only [polyToAway]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, HomogeneousLocalization.Away.val_mk]
      change Localization.mk _ _ = Localization.mk _ _
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [pow_one]⟩
    exact hpre (heq ▸ ht)
  exact hnot hmem0'

private lemma range_projSec_eq (R : Type) [CommRing R] (k : Fin 2) :
    Set.range (projSec R k) =
      (Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X (1 - k)) : Set (projLine R))ᶜ := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩ hx
    set p : Spec (.of (Polynomial R)) := Spec.map (CommRingCat.ofHom (evalZeroHom R)) q
    set p' : Spec (.of (HomogeneousLocalization.Away (polyTwoGrading R) (MvPolynomial.X k))) :=
      (specRingEquivIso (awayPolyRingEquiv R k)).hom p
    have hX : polyToAway R k Polynomial.X ∈ p'.asIdeal := by
      have h1 : Polynomial.X ∈ p.asIdeal := by
        change evalZeroHom R Polynomial.X ∈ q.asIdeal
        simp [evalZeroHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      have hxp : p'.asIdeal = Ideal.comap (awayToPoly R k) p.asIdeal := rfl
      rw [hxp, Ideal.mem_comap,
        show awayToPoly R k (polyToAway R k Polynomial.X) = Polynomial.X from
          DFunLike.congr_fun (polyToAway_left_inv R k) Polynomial.X]
      exact h1
    have hpre : p' ∈ Proj.awayι (polyTwoGrading R) (MvPolynomial.X k)
        (projChart_mem_X R k) (by norm_num) ⁻¹ᵁ
        Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X (1 - k)) := by
      exact hx
    rw [Proj.awayι_preimage_basicOpen (polyTwoGrading R) (projChart_mem_X R k) (by norm_num) (projChart_mem_X R (1 - k)) (by norm_num)] at hpre
    have heq : HomogeneousLocalization.Away.isLocalizationElem
        (projChart_mem_X R k) (projChart_mem_X R (1 - k)) = polyToAway R k Polynomial.X := by
      apply HomogeneousLocalization.val_injective
      dsimp only [polyToAway]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, HomogeneousLocalization.Away.val_mk]
      change Localization.mk _ _ = Localization.mk _ _
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [pow_one]⟩
    exact hpre (heq ▸ hX)
  · intro hx
    have hxk : x ∈ Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X k) := by
      have htop : x ∈ (⨆ j : Fin 2, Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X j)) := by
        rw [iSup_projChart_eq_top]; trivial
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp htop
      by_cases hjk : j = k
      · rwa [← hjk]
      · have hj1 : j = 1 - k := by fin_cases j <;> fin_cases k <;> omega
        exact absurd (hj1 ▸ hj) hx
    rw [← opensRange_projChartι] at hxk
    obtain ⟨p, rfl⟩ := hxk
    set p' : Spec (.of (HomogeneousLocalization.Away (polyTwoGrading R) (MvPolynomial.X k))) :=
      (specRingEquivIso (awayPolyRingEquiv R k)).hom p
    have hX : Polynomial.X ∈ p.asIdeal := by
      have hnot : p' ∉ Proj.awayι (polyTwoGrading R) (MvPolynomial.X k)
          (projChart_mem_X R k) (by norm_num) ⁻¹ᵁ
          Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X (1 - k)) := by
        exact hx
      rw [Proj.awayι_preimage_basicOpen (polyTwoGrading R) (projChart_mem_X R k) (by norm_num) (projChart_mem_X R (1 - k)) (by norm_num)] at hnot
      have heq : HomogeneousLocalization.Away.isLocalizationElem
          (projChart_mem_X R k) (projChart_mem_X R (1 - k)) = polyToAway R k Polynomial.X := by
        apply HomogeneousLocalization.val_injective
        dsimp only [HomogeneousLocalization.Away.isLocalizationElem, polyToAway]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]; simp
      change ¬ (_ ∉ p'.asIdeal) at hnot
      push Not at hnot
      rw [heq] at hnot
      have hxp : p'.asIdeal = Ideal.comap (awayToPoly R k) p.asIdeal := rfl
      rw [hxp, Ideal.mem_comap,
        show awayToPoly R k (polyToAway R k Polynomial.X) = Polynomial.X from
          DFunLike.congr_fun (polyToAway_left_inv R k) Polynomial.X] at hnot
      exact hnot
    let q : Spec (.of R) := Spec.map (CommRingCat.ofHom Polynomial.C) p
    refine ⟨q, ?_⟩
    have hpq : Spec.map (CommRingCat.ofHom (evalZeroHom R)) q = p := by
      apply PrimeSpectrum.ext; ext f
      change Polynomial.C (evalZeroHom R f) ∈ p.asIdeal ↔ f ∈ p.asIdeal
      have hdiv : Polynomial.X ∣ f - Polynomial.C (evalZeroHom R f) := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero]
        have hfev : evalZeroHom R f = f.coeff 0 := by
          induction f using Polynomial.induction_on' with
          | add u v hu hv => simp [map_add, hu, hv]
          | monomial n r =>
            cases n <;> simp [evalZeroHom, Polynomial.coe_eval₂RingHom,
              Polynomial.eval₂_monomial, Polynomial.coeff_monomial]
        rw [hfev, sub_self]
      obtain ⟨g, hg⟩ := hdiv
      have hmem : f - Polynomial.C (evalZeroHom R f) ∈ p.asIdeal :=
        hg ▸ p.asIdeal.mul_mem_right g hX
      constructor
      · intro hc; simpa using p.asIdeal.add_mem hmem hc
      · intro hf; simpa using p.asIdeal.sub_mem hf hmem
    change projChartι R k (Spec.map (CommRingCat.ofHom (evalZeroHom R)) q) = projChartι R k p
    rw [hpq]

private lemma compl_projSec_eq_punct (R : Type) [CommRing R] :
    (Set.range (projSec R 0) ∪ Set.range (projSec R 1))ᶜ =
      (Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X 0 * MvPolynomial.X 1) :
        Set (projLine R)) := by
  rw [range_projSec_eq, range_projSec_eq, Set.compl_union, compl_compl, compl_compl,
    Proj.basicOpen_mul]
  exact Set.inter_comm
    (Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X 1) : Set (projLine R))
    (Proj.basicOpen (polyTwoGrading R) (MvPolynomial.X 0) : Set (projLine R))

/-! ### Part 4: Rank-two vector bundle `E = L ⊕ 𝒪_Y` from a `Γ(Y, U_i ⊓ U_j)ˣ` 1-cocycle -/

private structure UnitCocycle (Y : Scheme.{0}) where
  ι : Type
  U : ι → Y.Opens
  hcov : ⨆ i : ι, U i = ⊤
  u : ∀ i j : ι, Γ(Y, U i ⊓ U j)ˣ
  u_self : ∀ (i : ι) (W : Y.Opens) (hW : W ≤ U i ⊓ U i),
    Y.presheaf.map (homOfLE hW).op (u i i).val = 1
  u_cocycle : ∀ (i j k : ι) (W : Y.Opens)
    (hij : W ≤ U i ⊓ U j) (hjk : W ≤ U j ⊓ U k) (hik : W ≤ U i ⊓ U k),
    Y.presheaf.map (homOfLE hij).op (u i j).val *
      Y.presheaf.map (homOfLE hjk).op (u j k).val =
      Y.presheaf.map (homOfLE hik).op (u i k).val

private def cocycleType {Y : Scheme.{0}} (C : UnitCocycle Y) (V : Y.Opens) : Type :=
  {s : ∀ i : C.ι, Γ(Y, V ⊓ C.U i) // ∀ i j : C.ι,
    Y.presheaf.map (homOfLE (show V ⊓ (C.U i ⊓ C.U j) ≤ V ⊓ C.U i from
      inf_le_inf_left V inf_le_left)).op (s i) =
    Y.presheaf.map (homOfLE (inf_le_right : V ⊓ (C.U i ⊓ C.U j) ≤ C.U i ⊓ C.U j)).op
      (C.u i j).val *
    Y.presheaf.map (homOfLE (show V ⊓ (C.U i ⊓ C.U j) ≤ V ⊓ C.U j from
      inf_le_inf_left V inf_le_right)).op (s j)}

private instance {Y : Scheme.{0}} (C : UnitCocycle Y) (V : Y.Opens) :
    AddCommGroup (cocycleType C V) where
  zero := ⟨0, fun _ _ => by simp⟩
  add a b := ⟨a.1 + b.1, fun i j => by simp [Pi.add_apply, map_add, a.2 i j, b.2 i j, mul_add]⟩
  neg a := ⟨-a.1, fun i j => by simp [Pi.neg_apply, map_neg, a.2 i j]⟩
  sub a b := ⟨a.1 - b.1, fun i j => by simp [Pi.sub_apply, map_sub, a.2 i j, b.2 i j, mul_sub]⟩
  nsmul n a := ⟨n • a.1, fun i j => by
    simp only [Pi.smul_apply, map_nsmul, a.2 i j, mul_smul_comm]⟩
  zsmul n a := ⟨n • a.1, fun i j => by
    simp only [Pi.smul_apply, map_zsmul, a.2 i j, mul_smul_comm]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_nsmul _)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  zsmul_zero' _ := Subtype.ext (zero_zsmul _)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)

private instance {Y : Scheme.{0}} (C : UnitCocycle Y) (V : Y.Opens) :
    Module Γ(Y, V) (cocycleType C V) where
  smul r a := ⟨fun i => Y.presheaf.map (homOfLE (inf_le_left : V ⊓ C.U i ≤ V)).op r * a.1 i,
    fun i j => by
      simp only [map_mul, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp,
        homOfLE_comp, a.2 i j]; ring⟩
  one_smul a := Subtype.ext (funext fun i => by change _ * a.1 i = a.1 i; rw [map_one, one_mul])
  mul_smul _ _ a := Subtype.ext (funext fun i => by change _ * a.1 i = _ * (_ * a.1 i); rw [map_mul, mul_assoc])
  smul_zero _ := Subtype.ext (funext fun _ => mul_zero _)
  smul_add _ _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  add_smul r s a := Subtype.ext (funext fun i => by
    change _ * a.1 i = _ * a.1 i + _ * a.1 i; rw [map_add, add_mul])
  zero_smul _ := Subtype.ext (funext fun _ => by change _ * _ = 0; rw [map_zero, zero_mul])

private def bundleCarrier {Y : Scheme.{0}} (C : UnitCocycle Y) (V : Y.Opens) : Type :=
  cocycleType C V × Γ(Y, V)

private instance {Y : Scheme.{0}} (C : UnitCocycle Y) (V : Y.Opens) :
    AddCommGroup (bundleCarrier C V) :=
  inferInstanceAs (AddCommGroup (cocycleType C V × Γ(Y, V)))

private instance instBundleMod {Y : Scheme.{0}} (C : UnitCocycle Y) (V : Y.Opens) :
    Module Γ(Y, V) (bundleCarrier C V) :=
  inferInstanceAs (Module Γ(Y, V) (cocycleType C V × Γ(Y, V)))

private def cocycleRes {Y : Scheme.{0}} (C : UnitCocycle Y) {V₁ V₂ : Y.Opens} (h : V₂ ≤ V₁)
    (s : cocycleType C V₁) : cocycleType C V₂ :=
  ⟨fun i => Y.presheaf.map (homOfLE (inf_le_inf_right (C.U i) h)).op (s.1 i), fun i j => by
    have hsub : V₂ ⊓ (C.U i ⊓ C.U j) ≤ V₁ ⊓ (C.U i ⊓ C.U j) := inf_le_inf_right _ h
    have := congr_arg (Y.presheaf.map (homOfLE hsub).op) (s.2 i j)
    simpa only [map_mul, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp] using this⟩

private noncomputable def bundleAbPresheaf {Y : Scheme.{0}} (C : UnitCocycle Y) :
    TopCat.Presheaf AddCommGrpCat.{0} Y where
  obj V := AddCommGrpCat.of (bundleCarrier C V.unop)
  map {V₁ V₂} f := AddCommGrpCat.ofHom
    { toFun := fun x => (cocycleRes C (leOfHom f.unop) x.1, Y.presheaf.map f x.2)
      map_zero' := Prod.ext (Subtype.ext (funext fun _ => map_zero _)) (map_zero _)
      map_add' := fun _ _ => Prod.ext (Subtype.ext (funext fun _ => map_add _ _ _)) (map_add _ _ _) }
  map_id V := AddCommGrpCat.ext fun x =>
    Prod.ext (Subtype.ext (funext fun i => by
      change Y.presheaf.map (𝟙 _) (x.1.1 i) = x.1.1 i; rw [Y.presheaf.map_id]; rfl))
      (by rw [Y.presheaf.map_id]; rfl)
  map_comp f g := AddCommGrpCat.ext fun x =>
    Prod.ext (Subtype.ext (funext fun i => by
      change Y.presheaf.map _ (x.1.1 i) = Y.presheaf.map _ (Y.presheaf.map _ (x.1.1 i))
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl))
      (by rw [Functor.map_comp]; rfl)

private noncomputable def bundlePresheaf {Y : Scheme.{0}} (C : UnitCocycle Y) :
    PresheafOfModules.{0} Y.ringCatSheaf.obj :=
  letI : ∀ X : (Y.Opens)ᵒᵖ, Module (Y.ringCatSheaf.obj.obj X) ((bundleAbPresheaf C).obj X) :=
    fun X => inferInstanceAs (Module Γ(Y, X.unop) (bundleCarrier C X.unop))
  have hmc : ∀ {U V W : Y.Opens} (g : W ⟶ V) (h : V ⟶ U) (s : Γ(Y, U)),
      Y.presheaf.map g.op (Y.presheaf.map h.op s) = Y.presheaf.map (g ≫ h).op s :=
    fun g h s => by rw [op_comp, Functor.map_comp]; rfl
  PresheafOfModules.ofPresheaf (bundleAbPresheaf C) fun ⦃V₁ V₂⦄ f r x =>
    Prod.ext (Subtype.ext (funext fun i => by
      change Y.presheaf.map (homOfLE (inf_le_inf_right (C.U i) (leOfHom f.unop))).op
          (Y.presheaf.map (homOfLE inf_le_left).op r * x.1.1 i) =
        Y.presheaf.map (homOfLE inf_le_left).op (Y.presheaf.map f.unop.op r) *
          Y.presheaf.map (homOfLE (inf_le_inf_right (C.U i) (leOfHom f.unop))).op (x.1.1 i)
      have hL := hmc (homOfLE (inf_le_inf_right (C.U i) (leOfHom f.unop)))
        (homOfLE (inf_le_left : V₁.unop ⊓ C.U i ≤ V₁.unop)) r
      have hR := hmc (homOfLE (inf_le_left : V₂.unop ⊓ C.U i ≤ V₂.unop)) f.unop r
      exact (map_mul _ _ _).trans (congr_arg₂ (· * ·) (hL.trans hR.symm) rfl)))
      (map_mul (Y.presheaf.map f).hom r x.2)

private lemma presheaf_map_comp_apply (Y : Scheme.{0}) {U V W : Y.Opens}
    (f : W ⟶ V) (g : V ⟶ U) (s : Γ(Y, U)) :
    Y.presheaf.map f.op (Y.presheaf.map g.op s) = Y.presheaf.map (f ≫ g).op s := by
  rw [op_comp, Functor.map_comp]; rfl

private lemma presheaf_map_id_apply (Y : Scheme.{0}) {U : Y.Opens}
    (f : U ⟶ U) (s : Γ(Y, U)) :
    Y.presheaf.map f.op s = s := by
  rw [Subsingleton.elim f (𝟙 U), op_id, Y.presheaf.map_id]; rfl

private lemma isSheaf_bundlePresheaf {Y : Scheme.{0}} (C : UnitCocycle Y) :
    TopCat.Presheaf.IsSheaf (bundlePresheaf C).presheaf := by
  have hY : TopCat.Presheaf.IsSheafUniqueGluing (Y.presheaf ⋙ forget CommRingCat) :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mp
      ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommRingCat) Y.presheaf).mp Y.sheaf.property)
  refine (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat) _).mpr
    ((TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mpr fun ιV V sf hcompat => ?_)
  set Vtot : Y.Opens := iSup V
  have hgl1 : ∀ i : C.ι, ∃! g : Γ(Y, Vtot ⊓ C.U i), ∀ a : ιV,
      Y.presheaf.map (homOfLE (inf_le_inf_right (C.U i) (le_iSup V a))).op g =
        (sf a).1.1 i := by
    intro i
    have hsup : (⨆ a : ιV, V a ⊓ C.U i) = Vtot ⊓ C.U i := by
      ext y; simp [Vtot]
    obtain ⟨g0, hg0, huniq0⟩ := hY (fun a => V a ⊓ C.U i) (fun a => (sf a).1.1 i) fun a b => by
      have hc := congr_arg (fun z : bundleCarrier C (V a ⊓ V b) => z.1.1 i) (hcompat a b)
      dsimp only [bundlePresheaf, cocycleRes] at hc
      have heq : (V a ⊓ C.U i) ⊓ (V b ⊓ C.U i) = (V a ⊓ V b) ⊓ C.U i := by
        ext y; simp; tauto
      have h1 : Y.presheaf.map (homOfLE (inf_le_left : (V a ⊓ C.U i) ⊓ (V b ⊓ C.U i) ≤ _)).op
          ((sf a).1.1 i) =
          Y.presheaf.map (eqToHom heq).op
            (Y.presheaf.map (homOfLE (inf_le_inf_right (C.U i) inf_le_left)).op
              ((sf a).1.1 i)) := (presheaf_map_comp_apply Y _ _ _).symm
      have h2 : Y.presheaf.map (homOfLE (inf_le_right : (V a ⊓ C.U i) ⊓ (V b ⊓ C.U i) ≤ _)).op
          ((sf b).1.1 i) =
          Y.presheaf.map (eqToHom heq).op
            (Y.presheaf.map (homOfLE (inf_le_inf_right (C.U i) inf_le_right)).op
              ((sf b).1.1 i)) := (presheaf_map_comp_apply Y _ _ _).symm
      exact h1.trans ((congr_arg _ hc).trans h2.symm)
    refine ⟨Y.presheaf.map (eqToHom hsup.symm).op g0, fun a => ?_, fun g' hg' => ?_⟩
    · rw [presheaf_map_comp_apply]; exact hg0 a
    · have := huniq0 (Y.presheaf.map (eqToHom hsup).op g') fun a => by
        change Y.presheaf.map (Opens.leSupr (fun b => V b ⊓ C.U i) a).op
          (Y.presheaf.map (eqToHom hsup).op g') = (sf a).1.1 i
        rw [presheaf_map_comp_apply]; exact hg' a
      have := congr_arg (Y.presheaf.map (eqToHom hsup.symm).op) this
      rwa [presheaf_map_comp_apply, presheaf_map_id_apply] at this
  have hcoc : ∀ i j : C.ι,
      Y.presheaf.map (homOfLE (inf_le_inf_left Vtot inf_le_left :
        Vtot ⊓ (C.U i ⊓ C.U j) ≤ Vtot ⊓ C.U i)).op (hgl1 i).choose =
      Y.presheaf.map (homOfLE (inf_le_right : Vtot ⊓ (C.U i ⊓ C.U j) ≤ C.U i ⊓ C.U j)).op
        (C.u i j).val *
      Y.presheaf.map (homOfLE (inf_le_inf_left Vtot inf_le_right :
        Vtot ⊓ (C.U i ⊓ C.U j) ≤ Vtot ⊓ C.U j)).op (hgl1 j).choose := by
    intro i j
    set W : ιV → Y.Opens := fun a => V a ⊓ (C.U i ⊓ C.U j)
    have hsup : iSup W = Vtot ⊓ (C.U i ⊓ C.U j) := by
      ext y; simp [W, Vtot]
    obtain ⟨_, _, huniqW⟩ := hY W (fun a =>
      Y.presheaf.map (homOfLE (inf_le_inf_left (V a) inf_le_left)).op ((sf a).1.1 i)) fun a b => by
      have hc := congr_arg (fun z : bundleCarrier C (V a ⊓ V b) => z.1.1 i) (hcompat a b)
      dsimp only [bundlePresheaf, cocycleRes] at hc
      have hsub1 : W a ⊓ W b ≤ (V a ⊓ V b) ⊓ C.U i :=
        fun y hy => ⟨⟨hy.1.1, hy.2.1⟩, hy.1.2.1⟩
      have hc' : Y.presheaf.map (homOfLE (inf_le_inf_right (C.U i)
            (inf_le_left : V a ⊓ V b ≤ V a))).op ((sf a).1.1 i) =
          Y.presheaf.map (homOfLE (inf_le_inf_right (C.U i)
            (inf_le_right : V a ⊓ V b ≤ V b))).op ((sf b).1.1 i) := hc
      have h' := congr_arg (Y.presheaf.map (homOfLE hsub1).op) hc'
      rw [presheaf_map_comp_apply, presheaf_map_comp_apply] at h'
      change Y.presheaf.map (Opens.infLELeft (W a) (W b)).op
          (Y.presheaf.map (homOfLE _).op ((sf a).1.1 i)) =
        Y.presheaf.map (Opens.infLERight (W a) (W b)).op
          (Y.presheaf.map (homOfLE _).op ((sf b).1.1 i))
      rw [presheaf_map_comp_apply, presheaf_map_comp_apply]
      exact h'
    set lhs := Y.presheaf.map (homOfLE (inf_le_inf_left Vtot inf_le_left :
      Vtot ⊓ (C.U i ⊓ C.U j) ≤ Vtot ⊓ C.U i)).op (hgl1 i).choose
    set rhs := Y.presheaf.map (homOfLE (inf_le_right :
        Vtot ⊓ (C.U i ⊓ C.U j) ≤ C.U i ⊓ C.U j)).op (C.u i j).val *
      Y.presheaf.map (homOfLE (inf_le_inf_left Vtot inf_le_right :
        Vtot ⊓ (C.U i ⊓ C.U j) ≤ Vtot ⊓ C.U j)).op (hgl1 j).choose
    have hl : Y.presheaf.map (eqToHom hsup).op lhs =
        Y.presheaf.map (eqToHom hsup).op rhs := by
      refine (huniqW _ fun a => ?_).trans (huniqW _ fun a => ?_).symm
      · change Y.presheaf.map (Opens.leSupr W a).op (Y.presheaf.map (eqToHom hsup).op lhs) = _
        dsimp only [lhs]
        rw [presheaf_map_comp_apply, presheaf_map_comp_apply]
        have hi := congr_arg (Y.presheaf.map (homOfLE (inf_le_inf_left (V a) inf_le_left :
            W a ≤ V a ⊓ C.U i)).op) ((hgl1 i).choose_spec.1 a)
        rwa [presheaf_map_comp_apply] at hi
      · change Y.presheaf.map (Opens.leSupr W a).op (Y.presheaf.map (eqToHom hsup).op rhs) = _
        dsimp only [rhs]
        rw [map_mul, map_mul, presheaf_map_comp_apply, presheaf_map_comp_apply,
          presheaf_map_comp_apply, presheaf_map_comp_apply]
        have hsf : Y.presheaf.map (homOfLE (inf_le_inf_left (V a) inf_le_left :
              W a ≤ V a ⊓ C.U i)).op ((sf a).1.1 i) = _ := (sf a).1.2 i j
        rw [hsf]
        have hj := congr_arg (Y.presheaf.map (homOfLE (inf_le_inf_left (V a) inf_le_right :
            W a ≤ V a ⊓ C.U j)).op) ((hgl1 j).choose_spec.1 a)
        rw [presheaf_map_comp_apply] at hj
        exact congr_arg₂ (· * ·) rfl hj
    have := congr_arg (Y.presheaf.map (eqToHom hsup.symm).op) hl
    rwa [presheaf_map_comp_apply Y (eqToHom hsup.symm) (eqToHom hsup),
      presheaf_map_comp_apply Y (eqToHom hsup.symm) (eqToHom hsup),
      presheaf_map_id_apply, presheaf_map_id_apply] at this
  obtain ⟨g2, hg2, huniq2⟩ := hY V (fun a => (sf a).2) fun a b =>
    congr_arg Prod.snd (hcompat a b)
  refine ⟨(⟨fun i => (hgl1 i).choose, hcoc⟩, g2), fun a => ?_, fun g' hg' => ?_⟩
  · exact Prod.ext (Subtype.ext (funext fun i => (hgl1 i).choose_spec.1 a)) (hg2 a)
  · refine Prod.ext (Subtype.ext (funext fun i => (hgl1 i).choose_spec.2 (g'.1.1 i) fun a =>
      congr_arg (fun z : bundleCarrier C (V a) => z.1.1 i) (hg' a)))
      (huniq2 g'.2 fun a => congr_arg Prod.snd (hg' a))

private noncomputable def cocycleBundle {Y : Scheme.{0}} (C : UnitCocycle Y) : Y.Modules where
  val := bundlePresheaf C
  isSheaf := isSheaf_bundlePresheaf C

private noncomputable def cocycleBasis0 {Y : Scheme.{0}} (C : UnitCocycle Y) (k : C.ι)
    (W : Y.Opens) (hWk : W ≤ C.U k) : cocycleType C W :=
  ⟨fun i => Y.presheaf.map (homOfLE (show W ⊓ C.U i ≤ C.U i ⊓ C.U k from
      fun _ hy => ⟨hy.2, hWk hy.1⟩)).op (C.u i k).val,
    fun i j => by
      have h1 : W ⊓ (C.U i ⊓ C.U j) ≤ C.U i ⊓ C.U j := inf_le_right
      have h2 : W ⊓ (C.U i ⊓ C.U j) ≤ C.U j ⊓ C.U k := fun _ hy => ⟨hy.2.2, hWk hy.1⟩
      have h3 : W ⊓ (C.U i ⊓ C.U j) ≤ C.U i ⊓ C.U k := fun _ hy => ⟨hy.2.1, hWk hy.1⟩
      symm
      simpa only [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
        using C.u_cocycle i j k (W ⊓ (C.U i ⊓ C.U j)) h1 h2 h3⟩

private lemma cocycleBundle_img_le {Y : Scheme.{0}} (C : UnitCocycle Y) (k : C.ι)
    (V : (C.U k).toScheme.Opens) : (C.U k).ι ''ᵁ V ≤ C.U k := by
  rintro _ ⟨z, _, rfl⟩; exact z.2

private noncomputable def cocycleBundleInv {Y : Scheme.{0}} (C : UnitCocycle Y) (k : C.ι) :
    SheafOfModules.free (R := (C.U k).toScheme.ringCatSheaf) (Fin 2) ⟶
      (cocycleBundle C).restrict (C.U k).ι :=
  let Uk := C.U k
  let EK := (cocycleBundle C).restrict Uk.ι
  let sec0 : EK.sections :=
    { val := fun V => ((cocycleBundle C).restrictAppIso Uk.ι V.unop).inv
        (show bundleCarrier C (Uk.ι ''ᵁ V.unop) from
          (cocycleBasis0 C k (Uk.ι ''ᵁ V.unop) (cocycleBundle_img_le C k V.unop), 0))
      property := fun {V₁ V₂} _ => by
        apply (ConcreteCategory.bijective_of_isIso
          ((cocycleBundle C).restrictAppIso Uk.ι V₂.unop).hom).1
        refine Prod.ext (Subtype.ext (funext fun i => ?_)) (map_zero _)
        dsimp only [cocycleBasis0]
        exact presheaf_map_comp_apply Y _ _ _ }
  let sec1 : EK.sections :=
    { val := fun V => ((cocycleBundle C).restrictAppIso Uk.ι V.unop).inv
        (show bundleCarrier C (Uk.ι ''ᵁ V.unop) from (0, 1))
      property := fun {V₁ V₂} _ => by
        apply (ConcreteCategory.bijective_of_isIso
          ((cocycleBundle C).restrictAppIso Uk.ι V₂.unop).hom).1
        exact Prod.ext (Subtype.ext (funext fun _ => map_zero _)) (map_one _) }
  (SheafOfModules.freeHomEquiv EK).symm ![sec0, sec1]

private lemma cocycleBundleInv_app {Y : Scheme.{0}} (C : UnitCocycle Y) (k : C.ι)
    (a : Fin 2) (V : (C.U k).toScheme.Opens) :
    ((cocycleBundle C).restrictAppIso (C.U k).ι V).hom
      ((Scheme.Modules.Hom.app (SheafOfModules.ιFree a ≫ cocycleBundleInv C k) V)
        (1 : Γ((C.U k).toScheme, V))) =
    (show bundleCarrier C ((C.U k).ι ''ᵁ V) from
      if a = 0 then (cocycleBasis0 C k ((C.U k).ι ''ᵁ V) (cocycleBundle_img_le C k V), 0)
      else (0, 1)) := by
  set EK := (cocycleBundle C).restrict (C.U k).ι
  have hsec : SheafOfModules.ιFree a ≫ cocycleBundleInv C k =
      (SheafOfModules.unitHomEquiv EK).symm
        (SheafOfModules.freeHomEquiv EK (cocycleBundleInv C k) a) :=
    (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply (cocycleBundleInv C k) a).symm
  have happ : (Scheme.Modules.Hom.app (SheafOfModules.ιFree a ≫ cocycleBundleInv C k) V)
      (1 : Γ((C.U k).toScheme, V)) =
      (SheafOfModules.freeHomEquiv EK (cocycleBundleInv C k) a).val (op V) := by
    have h0 := congr_arg
      (fun φ : SheafOfModules.unit (C.U k).toScheme.ringCatSheaf ⟶ EK =>
        (Scheme.Modules.Hom.app φ V) (1 : Γ((C.U k).toScheme, V))) hsec
    have h1 := SheafOfModules.unitHomEquiv_apply_coe EK
      ((SheafOfModules.unitHomEquiv EK).symm
        (SheafOfModules.freeHomEquiv EK (cocycleBundleInv C k) a)) (op V)
    rw [Equiv.apply_symm_apply] at h1
    exact h0.trans h1.symm
  rw [happ]
  dsimp only [cocycleBundleInv, EK]
  rw [Equiv.apply_symm_apply]
  fin_cases a
  · exact ConcreteCategory.congr_hom ((cocycleBundle C).restrictAppIso (C.U k).ι V).inv_hom_id _
  · exact ConcreteCategory.congr_hom ((cocycleBundle C).restrictAppIso (C.U k).ι V).inv_hom_id _

private noncomputable def cocycleCoord0 {Y : Scheme.{0}} (C : UnitCocycle Y) (k : C.ι)
    (V : (C.U k).toScheme.Opens) (x : Γ((cocycleBundle C).restrict (C.U k).ι, V)) :
    Γ((C.U k).toScheme, V) :=
  ((C.U k).ι.appIso V).hom
    (Y.presheaf.map (homOfLE (le_inf le_rfl (cocycleBundle_img_le C k V))).op
      ((((cocycleBundle C).restrictAppIso (C.U k).ι V).hom x).1.1 k))

private noncomputable def cocycleCoord1 {Y : Scheme.{0}} (C : UnitCocycle Y) (k : C.ι)
    (V : (C.U k).toScheme.Opens) (x : Γ((cocycleBundle C).restrict (C.U k).ι, V)) :
    Γ((C.U k).toScheme, V) :=
  ((C.U k).ι.appIso V).hom ((((cocycleBundle C).restrictAppIso (C.U k).ι V).hom x).2)

private lemma cocycleCoord_add {Y : Scheme.{0}} (C : UnitCocycle Y) (k : C.ι)
    (V : (C.U k).toScheme.Opens) (x y : Γ((cocycleBundle C).restrict (C.U k).ι, V)) :
    cocycleCoord0 C k V (x + y) = cocycleCoord0 C k V x + cocycleCoord0 C k V y ∧
    cocycleCoord1 C k V (x + y) = cocycleCoord1 C k V x + cocycleCoord1 C k V y := by
  constructor
  · dsimp only [cocycleCoord0]
    rw [map_add]
    change ((C.U k).ι.appIso V).hom (Y.presheaf.map _ (_ + _)) = _
    rw [map_add, map_add]
  · dsimp only [cocycleCoord1]
    rw [map_add]
    exact map_add ((C.U k).ι.appIso V).hom.hom _ _

private lemma cocycleCoord_smul {Y : Scheme.{0}} (C : UnitCocycle Y) (k : C.ι)
    (V : (C.U k).toScheme.Opens) (r : Γ((C.U k).toScheme, V))
    (x : Γ((cocycleBundle C).restrict (C.U k).ι, V)) :
    cocycleCoord0 C k V (r • x) = r * cocycleCoord0 C k V x ∧
    cocycleCoord1 C k V (r • x) = r * cocycleCoord1 C k V x := by
  have hsm : ((cocycleBundle C).restrictAppIso (C.U k).ι V).hom (r • x) =
      (((C.U k).ι.appIso V).inv r) • ((cocycleBundle C).restrictAppIso (C.U k).ι V).hom x :=
    Scheme.Modules.smul_restrictAppIso_hom_apply (C.U k).ι (cocycleBundle C) V r x
  have hri : ((C.U k).ι.appIso V).hom (((C.U k).ι.appIso V).inv r) = r :=
    ConcreteCategory.congr_hom ((C.U k).ι.appIso V).inv_hom_id r
  constructor
  · dsimp only [cocycleCoord0]
    rw [hsm]
    change ((C.U k).ι.appIso V).hom (Y.presheaf.map _
      (Y.presheaf.map _ (((C.U k).ι.appIso V).inv r) * _)) = _
    rw [map_mul, map_mul, presheaf_map_comp_apply, presheaf_map_id_apply, hri]
  · dsimp only [cocycleCoord1]
    rw [hsm]
    change ((C.U k).ι.appIso V).hom ((((C.U k).ι.appIso V).inv r) * _) = _
    rw [map_mul, hri]

private noncomputable def cocycleBundleFwd {Y : Scheme.{0}} (C : UnitCocycle Y) (k : C.ι) :
    (cocycleBundle C).restrict (C.U k).ι ⟶
      SheafOfModules.free (R := (C.U k).toScheme.ringCatSheaf) (Fin 2) where
  val :=
    { app := fun V =>
        let EK := (cocycleBundle C).restrict (C.U k).ι
        let F := SheafOfModules.free (R := (C.U k).toScheme.ringCatSheaf) (Fin 2)
        let ι0 := (SheafOfModules.ιFree (R := (C.U k).toScheme.ringCatSheaf) (0 : Fin 2)).val.app V
        let ι1 := (SheafOfModules.ιFree (R := (C.U k).toScheme.ringCatSheaf) (1 : Fin 2)).val.app V
        ModuleCat.ofHom (X := EK.val.obj V) (Y := F.val.obj V)
          { toFun := fun x =>
              ι0 (cocycleCoord0 C k V.unop x) + ι1 (cocycleCoord1 C k V.unop x)
            map_add' := fun x y => by
              have h0 := (congr_arg ι0 (cocycleCoord_add C k V.unop x y).1).trans
                (map_add ι0.hom _ _)
              have h1 := (congr_arg ι1 (cocycleCoord_add C k V.unop x y).2).trans
                (map_add ι1.hom _ _)
              exact (congr_arg₂ (· + ·) h0 h1).trans (by abel)
            map_smul' := fun r x => by
              have h0 := (congr_arg ι0 (cocycleCoord_smul C k V.unop r x).1).trans
                (ι0.hom.map_smul r _)
              have h1 := (congr_arg ι1 (cocycleCoord_smul C k V.unop r x).2).trans
                (ι1.hom.map_smul r _)
              exact (congr_arg₂ (· + ·) h0 h1).trans (smul_add r _ _).symm }
      naturality := fun {V₁ V₂} f => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        let F := SheafOfModules.free (R := (C.U k).toScheme.ringCatSheaf) (Fin 2)
        let EK := (cocycleBundle C).restrict (C.U k).ι
        let ιa : ∀ (a : Fin 2) (W : ((C.U k).toScheme.Opens)ᵒᵖ),
            (SheafOfModules.unit (C.U k).toScheme.ringCatSheaf).val.obj W ⟶ F.val.obj W :=
          fun a W => (SheafOfModules.ιFree (R := (C.U k).toScheme.ringCatSheaf) a).val.app W
        have hnat_e : ∀ (a : Fin 2) (s : Γ((C.U k).toScheme, V₁.unop)),
            F.val.map f (ιa a V₁ s) = ιa a V₂ ((C.U k).toScheme.presheaf.map f s) := fun a s =>
          (ConcreteCategory.congr_hom
            ((SheafOfModules.ιFree (R := (C.U k).toScheme.ringCatSheaf) a).val.naturality f)
            s).symm
        have happ_nat : ∀ s : Γ(Y, (C.U k).ι ''ᵁ V₁.unop),
            (C.U k).toScheme.presheaf.map f (((C.U k).ι.appIso V₁.unop).hom s) =
              ((C.U k).ι.appIso V₂.unop).hom
                (Y.presheaf.map (homOfLE
                  ((C.U k).ι.image_mono (leOfHom f.unop))).op s) := fun s =>
          ConcreteCategory.congr_hom ((C.U k).ι.appIso_hom_naturality f).symm s
        have hgoal : F.val.map f (ιa 0 V₁ (cocycleCoord0 C k V₁.unop x) +
              ιa 1 V₁ (cocycleCoord1 C k V₁.unop x)) =
            ιa 0 V₂ (cocycleCoord0 C k V₂.unop (EK.val.map f x)) +
              ιa 1 V₂ (cocycleCoord1 C k V₂.unop (EK.val.map f x)) := by
          refine (map_add (F.val.map f).hom _ _).trans ?_
          rw [hnat_e, hnat_e]
          congr 1
          · congr 1
            dsimp only [cocycleCoord0]
            rw [happ_nat]
            congr 1
            have hres_eq :
                (((cocycleBundle C).restrictAppIso (C.U k).ι V₂.unop).hom (EK.val.map f x)).1.1 k =
                  Y.presheaf.map (homOfLE (inf_le_inf_right (C.U k)
                    ((C.U k).ι.image_mono (leOfHom f.unop)))).op
                    ((((cocycleBundle C).restrictAppIso (C.U k).ι V₁.unop).hom x).1.1 k) := rfl
            rw [hres_eq, presheaf_map_comp_apply, presheaf_map_comp_apply,
              homOfLE_comp, homOfLE_comp]
          · congr 1
            dsimp only [cocycleCoord1]
            rw [happ_nat]; rfl
        exact hgoal.symm }

private noncomputable def cocycleBundleTriv {Y : Scheme.{0}} (C : UnitCocycle Y) (k : C.ι) :
    (cocycleBundle C).restrict (C.U k).ι ≅
      SheafOfModules.free (R := (C.U k).toScheme.ringCatSheaf) (Fin 2) where
  hom := cocycleBundleFwd C k
  inv := cocycleBundleInv C k
  hom_inv_id := by
    set Uk := C.U k
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ?_)
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply (ConcreteCategory.bijective_of_isIso
      ((cocycleBundle C).restrictAppIso Uk.ι V.unop).hom).1
    have happ : (Scheme.Modules.Hom.app (cocycleBundleFwd C k ≫ cocycleBundleInv C k) V.unop) x =
        cocycleCoord0 C k V.unop x •
          (Scheme.Modules.Hom.app (SheafOfModules.ιFree 0 ≫ cocycleBundleInv C k) V.unop)
            (1 : Γ(Uk.toScheme, V.unop)) +
        cocycleCoord1 C k V.unop x •
          (Scheme.Modules.Hom.app (SheafOfModules.ιFree 1 ≫ cocycleBundleInv C k) V.unop)
            (1 : Γ(Uk.toScheme, V.unop)) := by
      have h1 : ∀ (a : Fin 2) (r : Γ(Uk.toScheme, V.unop)),
          (cocycleBundleInv C k).val.app V
            ((SheafOfModules.ιFree a).val.app V r) =
          r • (Scheme.Modules.Hom.app (SheafOfModules.ιFree a ≫ cocycleBundleInv C k) V.unop)
            (1 : Γ(Uk.toScheme, V.unop)) := fun a r => by
        have hr : r = r • (1 : Γ(Uk.toScheme, V.unop)) := (mul_one r).symm
        change (Scheme.Modules.Hom.app (SheafOfModules.ιFree a ≫ cocycleBundleInv C k) V.unop) r = _
        conv_lhs => rw [hr]
        exact Scheme.Modules.Hom.app_smul (SheafOfModules.ιFree a ≫ cocycleBundleInv C k) (U := V.unop) r (1 : Γ(Uk.toScheme, V.unop))
      change (cocycleBundleInv C k).val.app V
        ((SheafOfModules.ιFree (R := Uk.toScheme.ringCatSheaf) (0 : Fin 2)).val.app V
            (cocycleCoord0 C k V.unop x) +
         (SheafOfModules.ιFree (R := Uk.toScheme.ringCatSheaf) (1 : Fin 2)).val.app V
            (cocycleCoord1 C k V.unop x)) = _
      exact (map_add ((cocycleBundleInv C k).val.app V).hom _ _).trans (congr_arg₂ (· + ·) (h1 0 _) (h1 1 _))
    change ((cocycleBundle C).restrictAppIso Uk.ι V.unop).hom
        ((Scheme.Modules.Hom.app (cocycleBundleFwd C k ≫ cocycleBundleInv C k) V.unop) x) =
      ((cocycleBundle C).restrictAppIso Uk.ι V.unop).hom x
    rw [happ, map_add,
      Scheme.Modules.smul_restrictAppIso_hom_apply Uk.ι (cocycleBundle C) V.unop,
      Scheme.Modules.smul_restrictAppIso_hom_apply Uk.ι (cocycleBundle C) V.unop,
      cocycleBundleInv_app C k 0 V.unop, cocycleBundleInv_app C k 1 V.unop]
    let z0 : bundleCarrier C (Uk.ι ''ᵁ V.unop) :=
      ((cocycleBundle C).restrictAppIso Uk.ι V.unop).hom x
    have hci0 : (Uk.ι.appIso V.unop).inv (cocycleCoord0 C k V.unop x) =
        Y.presheaf.map (homOfLE (le_inf le_rfl (cocycleBundle_img_le C k V.unop))).op
          (z0.1.1 k) :=
      ConcreteCategory.congr_hom (Uk.ι.appIso V.unop).hom_inv_id _
    have hci1 : (Uk.ι.appIso V.unop).inv (cocycleCoord1 C k V.unop x) = z0.2 :=
      ConcreteCategory.congr_hom (Uk.ι.appIso V.unop).hom_inv_id _
    have h0 : (Uk.ι.appIso V.unop).inv (cocycleCoord0 C k V.unop x) •
        (show bundleCarrier C (Uk.ι ''ᵁ V.unop) from
          (cocycleBasis0 C k (Uk.ι ''ᵁ V.unop) (cocycleBundle_img_le C k V.unop), 0)) =
        (z0.1, 0) := by
      let WV := Uk.ι ''ᵁ V.unop
      have hsub : (Uk.ι.appIso V.unop).inv (cocycleCoord0 C k V.unop x) •
          cocycleBasis0 C k WV (cocycleBundle_img_le C k V.unop) = z0.1 := by
        refine Subtype.ext (funext fun i => ?_)
        have hWV_le : WV ⊓ C.U i ≤ WV ⊓ (C.U i ⊓ Uk) :=
          le_inf inf_le_left (le_inf inf_le_right
            (inf_le_left.trans (cocycleBundle_img_le C k V.unop)))
        have hzk := congr_arg (Y.presheaf.map (homOfLE hWV_le).op) (z0.1.2 i k)
        rw [presheaf_map_comp_apply, presheaf_map_id_apply, map_mul,
          presheaf_map_comp_apply, presheaf_map_comp_apply] at hzk
        show Y.presheaf.map (homOfLE (inf_le_left : WV ⊓ C.U i ≤ WV)).op
            ((Uk.ι.appIso V.unop).inv (cocycleCoord0 C k V.unop x)) *
          Y.presheaf.map (homOfLE (le_inf inf_le_right
            (inf_le_left.trans (cocycleBundle_img_le C k V.unop)))).op (C.u i k).val = z0.1.1 i
        rw [hci0, hzk, presheaf_map_comp_apply, mul_comm,
          homOfLE_comp, homOfLE_comp, homOfLE_comp]
      exact Prod.ext hsub (by show _ * (0 : Γ(Y, WV)) = 0; rw [mul_zero])
    have h1 : (Uk.ι.appIso V.unop).inv (cocycleCoord1 C k V.unop x) •
        (show bundleCarrier C (Uk.ι ''ᵁ V.unop) from (0, 1)) = (0, z0.2) := by
      rw [hci1]; exact Prod.ext (smul_zero _) (mul_one z0.2)
    have hne10 : (1 : Fin 2) ≠ 0 := fun h => nomatch h
    simp only [↓reduceIte, hne10]
    exact (congr_arg₂ (· + ·) h0 h1).trans (Prod.ext (add_zero z0.1) (zero_add z0.2))
  inv_hom_id := by
    set Uk := C.U k
    set F := SheafOfModules.free (R := Uk.toScheme.ringCatSheaf) (Fin 2)
    apply (SheafOfModules.freeHomEquiv F).injective
    ext a : 1
    apply (SheafOfModules.unitHomEquiv F).symm.injective
    refine (F.unitHomEquiv_symm_freeHomEquiv_apply
        (cocycleBundleInv C k ≫ cocycleBundleFwd C k) a).trans
      (Eq.trans ?_ (F.unitHomEquiv_symm_freeHomEquiv_apply (𝟙 F) a).symm)
    change (SheafOfModules.ιFree a ≫ cocycleBundleInv C k) ≫ cocycleBundleFwd C k =
      SheafOfModules.ιFree a
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ?_)
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
    change Γ(Uk.toScheme, V.unop) at r
    have hr : r = r • (1 : Γ(Uk.toScheme, V.unop)) := (mul_one r).symm
    let lhsHom : SheafOfModules.unit Uk.toScheme.ringCatSheaf ⟶ F :=
      (SheafOfModules.ιFree a ≫ cocycleBundleInv C k) ≫ cocycleBundleFwd C k
    let rhsHom : SheafOfModules.unit Uk.toScheme.ringCatSheaf ⟶ F :=
      SheafOfModules.ιFree a
    change Scheme.Modules.Hom.app lhsHom V.unop r = Scheme.Modules.Hom.app rhsHom V.unop r
    conv_lhs => rw [hr]
    conv_rhs => rw [hr]
    refine (Scheme.Modules.Hom.app_smul lhsHom (U := V.unop) r
        (1 : Γ(Uk.toScheme, V.unop))).trans
      (Eq.trans ?_ (Scheme.Modules.Hom.app_smul rhsHom (U := V.unop) r
        (1 : Γ(Uk.toScheme, V.unop))).symm)
    congr 1
    set w := (Scheme.Modules.Hom.app (SheafOfModules.ιFree a ≫ cocycleBundleInv C k) V.unop)
      (1 : Γ(Uk.toScheme, V.unop))
    have hw := cocycleBundleInv_app C k a V.unop
    change (SheafOfModules.ιFree (R := Uk.toScheme.ringCatSheaf) (0 : Fin 2)).val.app V
          (cocycleCoord0 C k V.unop w) +
        (SheafOfModules.ιFree (R := Uk.toScheme.ringCatSheaf) (1 : Fin 2)).val.app V
          (cocycleCoord1 C k V.unop w) =
      (SheafOfModules.ιFree (R := Uk.toScheme.ringCatSheaf) a).val.app V
        (1 : Γ(Uk.toScheme, V.unop))
    fin_cases a
    · have hc0 : cocycleCoord0 C k V.unop w = 1 := by
        dsimp only [cocycleCoord0]; rw [hw]
        change (Uk.ι.appIso V.unop).hom
          (Y.presheaf.map (homOfLE (le_inf le_rfl (cocycleBundle_img_le C k V.unop))).op
            (Y.presheaf.map (homOfLE (le_inf inf_le_right
              (inf_le_left.trans (cocycleBundle_img_le C k V.unop)))).op (C.u k k).val)) = 1
        rw [presheaf_map_comp_apply, homOfLE_comp, C.u_self k, map_one]
      have hc1 : cocycleCoord1 C k V.unop w = 0 := by
        dsimp only [cocycleCoord1]; rw [hw]
        exact map_zero (Uk.ι.appIso V.unop).hom.hom
      rw [hc0, hc1]
      exact (congr_arg (_ + ·)
        (map_zero ((SheafOfModules.ιFree (R := Uk.toScheme.ringCatSheaf)
          (1 : Fin 2)).val.app V).hom)).trans (add_zero _)
    · have hc0 : cocycleCoord0 C k V.unop w = 0 := by
        dsimp only [cocycleCoord0]; rw [hw]
        change (Uk.ι.appIso V.unop).hom (Y.presheaf.map _ 0) = 0
        rw [map_zero, map_zero]
      have hc1 : cocycleCoord1 C k V.unop w = 1 := by
        dsimp only [cocycleCoord1]; rw [hw]
        exact map_one (Uk.ι.appIso V.unop).hom.hom
      rw [hc0, hc1]
      exact (congr_arg (· + _)
        (map_zero ((SheafOfModules.ιFree (R := Uk.toScheme.ringCatSheaf)
          (0 : Fin 2)).val.app V).hom)).trans (zero_add _)

private lemma cocycleBundle_isLocallyFree {Y : Scheme.{0}} (C : UnitCocycle Y) :
    IsLocallyFreeOfRank 2 (cocycleBundle C) := fun y => by
  have hy : y ∈ ⨆ i : C.ι, C.U i := C.hcov ▸ trivial
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hy
  exact ⟨C.U k, hk, ⟨cocycleBundleTriv C k⟩⟩

private lemma cocycleBundle_frame {Y : Scheme.{0}} (C : UnitCocycle Y) (k : C.ι)
    {W : Y.Opens} (hWk : W ≤ C.U k) (hWk' : W ≤ (C.U k).ι ''ᵁ ⊤) (a : Fin 2) :
    restrictedFrameSection (cocycleBundleTriv C k) hWk' a =
      (show bundleCarrier C W from
        if a = 0 then (cocycleBasis0 C k W hWk, 0) else (0, 1)) := by
  have htop := cocycleBundleInv_app C k a ⊤
  have hstep : restrictedFrameSection (cocycleBundleTriv C k) hWk' a =
      (bundleAbPresheaf C).map (homOfLE hWk').op
        (show bundleCarrier C ((C.U k).ι ''ᵁ ⊤) from
          if a = 0 then (cocycleBasis0 C k ((C.U k).ι ''ᵁ ⊤) (cocycleBundle_img_le C k ⊤), 0)
          else (0, 1)) :=
    congr_arg ((bundleAbPresheaf C).map (homOfLE hWk').op) htop
  rw [hstep]
  fin_cases a
  · refine Prod.ext (Subtype.ext (funext fun i => ?_)) (map_zero _)
    dsimp only [cocycleBasis0]
    exact presheaf_map_comp_apply Y _ _ _
  · exact Prod.ext (Subtype.ext (funext fun _ => map_zero _)) (map_one _)

private lemma cocycleBundle_transition_eq {Y : Scheme.{0}} (C : UnitCocycle Y)
    (i j : C.ι) (W : Y.Opens) (hWi : W ≤ C.U i) (hWj : W ≤ C.U j)
    (hWi' : W ≤ (C.U i).ι ''ᵁ ⊤) (hWj' : W ≤ (C.U j).ι ''ᵁ ⊤)
    (M : Matrix (Fin 2) (Fin 2) Γ(Y, W))
    (hM : IsTransitionMatrix (cocycleBundleTriv C i) (cocycleBundleTriv C j) hWi' hWj' M) :
    M = diagMat (Y.presheaf.map (homOfLE (le_inf hWi hWj)).op (C.u i j).val) := by
  have h10 : (1 : Fin 2) ≠ 0 := by omega
  have hwi : W ≤ W ⊓ C.U i := le_inf le_rfl hWi
  have h0 := hM 0
  have h1 := hM 1
  rw [Fin.sum_univ_two, cocycleBundle_frame C j hWj hWj',
    cocycleBundle_frame C i hWi hWi', cocycleBundle_frame C i hWi hWi'] at h0 h1
  simp only [↓reduceIte, h10] at h0 h1
  have hM01 : M 0 1 = 0 := by
    have hs : (0 : Γ(Y, W)) = M 0 0 * 0 + M 0 1 * 1 :=
      congr_arg (fun z : bundleCarrier C W => z.2) h0
    rw [mul_zero, zero_add, mul_one] at hs; exact hs.symm
  have hM11 : M 1 1 = 1 := by
    have hs : (1 : Γ(Y, W)) = M 1 0 * 0 + M 1 1 * 1 :=
      congr_arg (fun z : bundleCarrier C W => z.2) h1
    rw [mul_zero, zero_add, mul_one] at hs; exact hs.symm
  have hM00 : M 0 0 = Y.presheaf.map (homOfLE (le_inf hWi hWj)).op (C.u i j).val := by
    have hs : (cocycleBasis0 C j W hWj).1 i =
        Y.presheaf.map (homOfLE (inf_le_left : W ⊓ C.U i ≤ W)).op (M 0 0) *
          (cocycleBasis0 C i W hWi).1 i +
        Y.presheaf.map (homOfLE (inf_le_left : W ⊓ C.U i ≤ W)).op (M 0 1) * 0 :=
      congr_arg (fun z : bundleCarrier C W => z.1.1 i) h0
    have ht := congr_arg (Y.presheaf.map (homOfLE hwi).op) hs
    dsimp only [cocycleBasis0] at ht
    have hu1 : Y.presheaf.map (homOfLE (hWi.trans (le_inf le_rfl le_rfl))).op
        (C.u i i).val = 1 := C.u_self i W _
    rw [mul_zero, add_zero, map_mul, presheaf_map_comp_apply, presheaf_map_comp_apply,
      presheaf_map_comp_apply, presheaf_map_id_apply] at ht
    exact (ht.trans (by rw [homOfLE_comp, hu1, mul_one])).symm
  have hM10 : M 1 0 = 0 := by
    have hs : (0 : Γ(Y, W ⊓ C.U i)) =
        Y.presheaf.map (homOfLE (inf_le_left : W ⊓ C.U i ≤ W)).op (M 1 0) *
          (cocycleBasis0 C i W hWi).1 i +
        Y.presheaf.map (homOfLE (inf_le_left : W ⊓ C.U i ≤ W)).op (M 1 1) * 0 :=
      congr_arg (fun z : bundleCarrier C W => z.1.1 i) h1
    have ht := congr_arg (Y.presheaf.map (homOfLE hwi).op) hs
    dsimp only [cocycleBasis0] at ht
    have hu1 : Y.presheaf.map (homOfLE (hWi.trans (le_inf le_rfl le_rfl))).op
        (C.u i i).val = 1 := C.u_self i W _
    rw [mul_zero, add_zero, map_zero, map_mul, presheaf_map_comp_apply,
      presheaf_map_comp_apply, presheaf_map_id_apply] at ht
    exact (ht.trans (by rw [homOfLE_comp, hu1, mul_one])).symm
  ext a b
  fin_cases a <;> fin_cases b <;> simp [diagMat, hM00, hM01, hM10, hM11]

/-! ### Part 5: Affine open immersions, cocycle extraction, and gluing `ℙ(E)` -/

private lemma affineOpen_isoSpec_hom {Y : Scheme.{0}} {U : Y.Opens} (hU : IsAffineOpen U) :
    hU.isoSpec.hom = U.toScheme.toSpecΓ ≫ Spec.map U.topIso.inv := rfl

private lemma affineOpen_specMap_res {Y : Scheme.{0}} {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) :
    hV.isoSpec.inv ≫ Y.homOfLE hVU =
      Spec.map (Y.presheaf.map (homOfLE hVU).op) ≫ hU.isoSpec.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  change Y.homOfLE hVU ≫ U.toScheme.toSpecΓ ≫ Spec.map U.topIso.inv =
    (V.toScheme.toSpecΓ ≫ Spec.map V.topIso.inv) ≫ Spec.map (Y.presheaf.map (homOfLE hVU).op)
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  simp only [Scheme.Opens.topIso_inv, Scheme.homOfLE_appTop]
  exact ((Y.presheaf.map_comp _ _).symm.trans
    (congr_arg Y.presheaf.map (congr_arg Quiver.Hom.op (Subsingleton.elim _ _)))).trans
    (Y.presheaf.map_comp _ _)

private lemma isOpenImmersion_specMap_res {Y : Scheme.{0}} {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) :
    IsOpenImmersion (Spec.map (Y.presheaf.map (homOfLE hVU).op)) := by
  have heq : Spec.map (Y.presheaf.map (homOfLE hVU).op) =
      hV.isoSpec.inv ≫ Y.homOfLE hVU ≫ hU.isoSpec.hom := by
    rw [← Category.assoc, affineOpen_specMap_res hU hV hVU, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [heq]; infer_instance

private lemma isOpenImmersion_projRes {Y : Scheme.{0}} {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) :
    IsOpenImmersion (projDiagMap (Y.presheaf.map (homOfLE hVU).op).hom 1) := by
  have : IsOpenImmersion (Spec.map (Y.presheaf.map (homOfLE hVU).op)) :=
    isOpenImmersion_specMap_res hU hV hVU
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_projBaseChange (Y.presheaf.map (homOfLE hVU).op).hom).flip inferInstance

private lemma opensRange_projRes {Y : Scheme.{0}} {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) :
    letI := isOpenImmersion_projRes hU hV hVU
    (projDiagMap (Y.presheaf.map (homOfLE hVU).op).hom 1).opensRange =
      (projLineToSpec Γ(Y, U) ≫ hU.isoSpec.inv ≫ U.ι) ⁻¹ᵁ V := by
  let _ := isOpenImmersion_projRes hU hV hVU
  have : IsOpenImmersion (Spec.map (Y.presheaf.map (homOfLE hVU).op)) :=
    isOpenImmersion_specMap_res hU hV hVU
  have hpb := isPullback_projBaseChange (Y.presheaf.map (homOfLE hVU).op).hom
  ext x
  change x ∈ Set.range (projDiagMap (Y.presheaf.map (homOfLE hVU).op).hom 1) ↔
    (hU.isoSpec.inv ≫ U.ι) (projLineToSpec Γ(Y, U) x) ∈ V
  have hrng : Set.range (projDiagMap (Y.presheaf.map (homOfLE hVU).op).hom 1) =
      projLineToSpec Γ(Y, U) ⁻¹' Set.range (Spec.map (Y.presheaf.map (homOfLE hVU).op)) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨projLineToSpec Γ(Y, V) w, ?_⟩
      change (Spec.map _ ) (projLineToSpec _ w) = projLineToSpec _ (projDiagMap _ 1 w)
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, projDiagMap_toSpec]; rfl
    · rintro ⟨s, hs⟩
      obtain ⟨t, ht1, _⟩ := Scheme.Pullback.exists_preimage_pullback z s hs.symm
      exact ⟨hpb.isoPullback.inv t, by rw [← ht1]; exact congr_arg (fun m => m t) hpb.isoPullback_inv_fst⟩
  rw [hrng, Set.mem_preimage]
  have hsp : Set.range (Spec.map (Y.presheaf.map (homOfLE hVU).op)) =
      (hU.isoSpec.inv ≫ U.ι) ⁻¹' (V : Set Y) := by
    have heq : Spec.map (Y.presheaf.map (homOfLE hVU).op) =
        hV.isoSpec.inv ≫ Y.homOfLE hVU ≫ hU.isoSpec.hom := by
      rw [← Category.assoc, affineOpen_specMap_res hU hV hVU, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    ext q
    constructor
    · rintro ⟨w, rfl⟩
      rw [heq]
      have hhi : hU.isoSpec.inv (hU.isoSpec.hom (Y.homOfLE hVU (hV.isoSpec.inv w))) = Y.homOfLE hVU (hV.isoSpec.inv w) :=
        by rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id, scheme_id_apply]
      change U.ι (hU.isoSpec.inv (hU.isoSpec.hom (Y.homOfLE hVU (hV.isoSpec.inv w)))) ∈ V
      rw [hhi]
      change (Y.homOfLE hVU ≫ U.ι) (hV.isoSpec.inv w) ∈ V
      rw [Scheme.homOfLE_ι]
      exact (hV.isoSpec.inv w).2
    · intro hq
      have hqV : (hU.isoSpec.inv ≫ U.ι) q ∈ V := hq
      let v : V.toScheme := ⟨(hU.isoSpec.inv ≫ U.ι) q, hqV⟩
      refine ⟨hV.isoSpec.hom v, ?_⟩
      rw [heq]
      apply (U.ι.isOpenEmbedding.injective.comp hU.isoSpec.inv.isOpenEmbedding.injective)
      change U.ι (hU.isoSpec.inv _) = U.ι (hU.isoSpec.inv q)
      simp only [Scheme.Hom.comp_apply]
      have h1 : hU.isoSpec.inv (hU.isoSpec.hom (Y.homOfLE hVU (hV.isoSpec.inv (hV.isoSpec.hom v)))) =
          Y.homOfLE hVU v := by
        have hV1 : hV.isoSpec.inv (hV.isoSpec.hom v) = v :=
          congr_arg (fun m => m v) hV.isoSpec.hom_inv_id
        rw [hV1]
        exact congr_arg (fun m => m (Y.homOfLE hVU v)) hU.isoSpec.hom_inv_id
      rw [h1]
      change (Y.homOfLE hVU ≫ U.ι) v = (hU.isoSpec.inv ≫ U.ι) q
      rw [Scheme.homOfLE_ι]; rfl
  rw [hsp]; rfl

private lemma isDomain_sections_of_integral (Y : Scheme.{0}) [IsIntegral Y]
    {U : Y.Opens} (_hU : IsAffineOpen U) (hne : U.1.Nonempty) :
    IsDomain Γ(Y, U) := by
  have : Nonempty U := hne.to_subtype
  infer_instance

private noncomputable def oRes (Y : Scheme.{0}) {V₁ V₂ : Y.Opens} (h : V₂ ≤ V₁) :
    Γ(Y, V₁) →+* Γ(Y, V₂) :=
  (Y.presheaf.map (homOfLE h).op).hom

private lemma oRes_comp (Y : Scheme.{0}) {U₁ U₂ U₃ : Y.Opens}
    (h₂₃ : U₃ ≤ U₂) (h₁₂ : U₂ ≤ U₁) :
    (oRes Y h₂₃).comp (oRes Y h₁₂) = oRes Y (h₂₃.trans h₁₂) :=
  RingHom.ext fun r => presheaf_map_comp_apply Y (homOfLE h₂₃) (homOfLE h₁₂) r

private lemma oRes_apply_comp (Y : Scheme.{0}) {U₁ U₂ U₃ : Y.Opens}
    (h₂₃ : U₃ ≤ U₂) (h₁₂ : U₂ ≤ U₁) (r : Γ(Y, U₁)) :
    oRes Y h₂₃ (oRes Y h₁₂ r) = oRes Y (h₂₃.trans h₁₂) r :=
  presheaf_map_comp_apply Y (homOfLE h₂₃) (homOfLE h₁₂) r

private lemma oRes_id (Y : Scheme.{0}) {U₁ : Y.Opens} (h : U₁ ≤ U₁) :
    oRes Y h = RingHom.id Γ(Y, U₁) :=
  RingHom.ext fun r => presheaf_map_id_apply Y (homOfLE h) r

private lemma specMap_oRes (Y : Scheme.{0}) {V₁ V₂ : Y.Opens} (h : V₂ ≤ V₁) :
    Spec.map (CommRingCat.ofHom (oRes Y h)) = Spec.map (Y.presheaf.map (homOfLE h).op) := rfl

private noncomputable def resUnits {Y : Scheme.{0}} {U V : Y.Opens} (h : V ≤ U) :
    Γ(Y, U)ˣ →* Γ(Y, V)ˣ :=
  Units.map (Y.presheaf.map (homOfLE h).op).hom.toMonoidHom

private lemma isAffineOpen_inf_of_sep {Y : Scheme.{0}} (pY : Y ⟶ baseC) [IsSeparated pY]
    {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (U ⊓ V) := by
  exact isAffineHom_diagonal_iff.mp (inferInstance : IsAffineHom (pullback.diagonal pY))
    ⊤ (isAffineOpen_top baseC) U (fun _ _ => trivial) V (fun _ _ => trivial) hU hV

/-- Given a separated integral `ℂ`-scheme `Y` and a Zariski-locally-trivial `ℂ*`-bundle `f : X ⟶ Y`,
extract an affine open cover `{U_i}` and untwisted trivializations `ψ_i : f⁻¹(U_i) ≅ Spec R_i[T, T⁻¹]`
whose overlap transitions have the principal `𝔾_m` form `T ↦ u_{ij} T` for an `𝒪_Yˣ` 1-cocycle. -/
private lemma nonempty_inf_opens {Y : Scheme.{0}} [IsIntegral Y] {U V : Y.Opens}
    (hU : U.1.Nonempty) (hV : V.1.Nonempty) : (U ⊓ V).1.Nonempty := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, hy⟩ := hV
  obtain ⟨z, _, hzU, hzV⟩ := (IrreducibleSpace.isIrreducible_univ (X := Y)).isPreirreducible
    U.1 V.1 U.2 V.2 ⟨x, trivial, hx⟩ ⟨y, trivial, hy⟩
  exact ⟨z, hzU, hzV⟩

private lemma homOfLE_val {Z : Scheme.{0}} {U₁ U₂ : Z.Opens} (h : U₁ ≤ U₂) (x : U₁.toScheme) :
    U₂.ι (Z.homOfLE h x) = U₁.ι x := by
  rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]

private lemma resLE_val {Z₁ Z₂ : Scheme.{0}} (g : Z₁ ⟶ Z₂) {U₂ : Z₂.Opens} {U₁ : Z₁.Opens}
    (h : U₁ ≤ g ⁻¹ᵁ U₂) (x : U₁.toScheme) :
    U₂.ι (g.resLE U₂ U₁ h x) = g (U₁.ι x) := by
  rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι]; rfl

private lemma affine_cstar_charts {X Y : Scheme.{0}} (pY : Y ⟶ baseC) (f : X ⟶ Y)
    (hbundle : IsZariskiLocallyTrivialCStarBundle pY f) (y : Y) :
    ∃ (U : Y.Opens) (hU : IsAffineOpen U), y ∈ U ∧
      ∃ e : (f ⁻¹ᵁ U).toScheme ≅ Spec (.of (LaurentPolynomial Γ(Y, U))),
        e.hom ≫ Spec.map (CommRingCat.ofHom LaurentPolynomial.C) =
          f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ hU.isoSpec.hom := by
  obtain ⟨U₀, hy₀, e₀, he₀⟩ := hbundle y
  obtain ⟨U, hU, hyU, hUU₀⟩ : ∃ U : Y.Opens, IsAffineOpen U ∧ y ∈ U ∧ U ≤ U₀ := by
    obtain ⟨U, hU, hyU, hsub⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hy₀
    exact ⟨U, hU, hyU, hsub⟩
  let iUU₀ : U.toScheme ⟶ U₀.toScheme := Y.homOfLE hUU₀
  let pU₀ : U₀.toScheme ⟶ baseC := U₀.ι ≫ pY
  let pU : Spec (.of Γ(Y, U)) ⟶ baseC := hU.isoSpec.inv ≫ U.ι ≫ pY
  have hw1 : (U.ι ≫ pY) ≫ 𝟙 baseC = iUU₀ ≫ pU₀ := by simp [pU₀, iUU₀]
  have hw2 : puncturedLineToC ≫ 𝟙 baseC = 𝟙 puncturedLineC ≫ puncturedLineToC := by simp
  let liftMap : pullback (U.ι ≫ pY) puncturedLineToC ⟶ pullback pU₀ puncturedLineToC :=
    pullback.map (U.ι ≫ pY) puncturedLineToC pU₀ puncturedLineToC
      iUU₀ (𝟙 puncturedLineC) (𝟙 baseC) hw1 hw2
  have hlift_fst : liftMap ≫ pullback.fst pU₀ puncturedLineToC =
      pullback.fst (U.ι ≫ pY) puncturedLineToC ≫ iUU₀ :=
    pullback.lift_fst _ _ _
  have hlift_snd : liftMap ≫ pullback.snd pU₀ puncturedLineToC =
      pullback.snd (U.ι ≫ pY) puncturedLineToC :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hpb1 : IsPullback liftMap (pullback.fst (U.ι ≫ pY) puncturedLineToC)
      (pullback.fst pU₀ puncturedLineToC) iUU₀ := by
    refine IsPullback.of_right ?_ hlift_fst
      (IsPullback.of_hasPullback pU₀ puncturedLineToC).flip
    have heqU : iUU₀ ≫ pU₀ = U.ι ≫ pY := by simp [iUU₀, pU₀]
    rw [hlift_snd, heqU]
    exact (IsPullback.of_hasPullback (U.ι ≫ pY) puncturedLineToC).flip
  have : IsOpenImmersion liftMap :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb1.flip inferInstance
  let jX : (f ⁻¹ᵁ U).toScheme ⟶ (f ⁻¹ᵁ U₀).toScheme :=
    X.homOfLE (f.preimage_mono hUU₀)
  have hpb2 : IsPullback (jX ≫ e₀.hom) (f.resLE U (f ⁻¹ᵁ U) le_rfl)
      (pullback.fst pU₀ puncturedLineToC) iUU₀ := by
    refine isPullback_of_openImmersion _ _ _ _
      (by
        rw [Category.assoc, he₀, ← cancel_mono U₀.ι, Category.assoc, Category.assoc,
          Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι]
        simp [jX]) ?_
    ext z
    change z ∈ Set.range (jX ≫ e₀.hom) ↔
      iUU₀.opensRange.1 (pullback.fst pU₀ puncturedLineToC z)
    constructor
    · rintro ⟨w, rfl⟩
      have hf0 : pullback.fst pU₀ puncturedLineToC (e₀.hom (jX w)) =
          (f.resLE U₀ (f ⁻¹ᵁ U₀) le_rfl) (jX w) := by
        rw [← he₀]; rfl
      change pullback.fst pU₀ puncturedLineToC (e₀.hom (jX w)) ∈ iUU₀.opensRange
      rw [hf0]
      refine ⟨⟨f ((f ⁻¹ᵁ U).ι w), w.2⟩, U₀.ι.isOpenEmbedding.injective ?_⟩
      exact (homOfLE_val hUU₀ _).trans
        ((resLE_val f le_rfl (jX w)).trans
          (congr_arg f (homOfLE_val (f.preimage_mono hUU₀) w))).symm
    · rintro ⟨u, hu⟩
      set w0 := e₀.inv z
      have hz : z = e₀.hom w0 := by simp [w0]
      have hfw : f ((f ⁻¹ᵁ U₀).ι w0) ∈ U := by
        have h1 : (f.resLE U₀ (f ⁻¹ᵁ U₀) le_rfl) w0 = iUU₀ u := by
          rw [← he₀, Scheme.Hom.comp_apply, ← hz, ← hu]
        have h2 := congr_arg U₀.ι h1
        replace h2 := (resLE_val f le_rfl w0).symm.trans (h2.trans (homOfLE_val hUU₀ u))
        rw [h2]; exact u.2
      refine ⟨⟨w0.1, hfw⟩, ?_⟩
      rw [hz]
      change e₀.hom (jX ⟨w0.1, hfw⟩) = e₀.hom w0
      exact congr_arg e₀.hom
        ((f ⁻¹ᵁ U₀).ι.isOpenEmbedding.injective (homOfLE_val _ _))
  let eU : (f ⁻¹ᵁ U).toScheme ≅ pullback (U.ι ≫ pY) puncturedLineToC :=
    hpb2.isoPullback ≪≫ hpb1.isoPullback.symm
  let sHom : pullback (U.ι ≫ pY) puncturedLineToC ⟶ pullback pU puncturedLineToC :=
    pullback.map (U.ι ≫ pY) puncturedLineToC pU puncturedLineToC
      hU.isoSpec.hom (𝟙 _) (𝟙 _) (by simp [pU]) (by simp)
  let sInv : pullback pU puncturedLineToC ⟶ pullback (U.ι ≫ pY) puncturedLineToC :=
    pullback.map pU puncturedLineToC (U.ι ≫ pY) puncturedLineToC
      hU.isoSpec.inv (𝟙 _) (𝟙 _) (by simp [pU]) (by simp)
  let eSpec : pullback (U.ι ≫ pY) puncturedLineToC ≅ pullback pU puncturedLineToC :=
    { hom := sHom
      inv := sInv
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd,
            Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd,
            Category.comp_id, Category.id_comp] }
  refine ⟨U, hU, hyU, eU ≪≫ eSpec ≪≫ pullbackCStarIso pU, ?_⟩
  simp only [Iso.trans_hom, Category.assoc, pullbackCStarIso_hom_fst]
  have h1 : eSpec.hom ≫ pullback.fst pU puncturedLineToC =
      pullback.fst (U.ι ≫ pY) puncturedLineToC ≫ hU.isoSpec.hom := pullback.lift_fst _ _ _
  have h2 : eU.hom ≫ pullback.fst (U.ι ≫ pY) puncturedLineToC =
      f.resLE U (f ⁻¹ᵁ U) le_rfl := by
    simp [eU]
  rw [h1, ← Category.assoc, h2]

private lemma extract_principal_cocycle {X Y : Scheme.{0}} (pY : Y ⟶ baseC) (f : X ⟶ Y)
    [IsIntegral Y] [IsSeparated pY]
    (hbundle : IsZariskiLocallyTrivialCStarBundle pY f) :
    ∃ (C : UnitCocycle Y)
      (hU : ∀ i : C.ι, IsAffineOpen (C.U i))
      (ψ : ∀ i : C.ι, (f ⁻¹ᵁ C.U i).toScheme ≅
        Spec (.of (LaurentPolynomial Γ(Y, C.U i)))),
      Nonempty C.ι ∧
      (∀ i : C.ι, (C.U i).1.Nonempty) ∧
      (∀ i : C.ι, (ψ i).hom ≫ Spec.map (CommRingCat.ofHom LaurentPolynomial.C) =
        f.resLE (C.U i) (f ⁻¹ᵁ C.U i) le_rfl ≫ (hU i).isoSpec.hom) ∧
      (∀ i j : C.ι,
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)).op).hom 1 1)) ≫
          (ψ i).inv ≫ (f ⁻¹ᵁ C.U i).ι =
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE (inf_le_right : C.U i ⊓ C.U j ≤ C.U j)).op).hom
          (C.u i j) 1)) ≫
          (ψ j).inv ≫ (f ⁻¹ᵁ C.U j).ι) := by
  choose U hU hyU ψ₀ hψ₀ using affine_cstar_charts pY f hbundle
  have hcov : ⨆ i : Y, U i = ⊤ :=
    top_unique fun y _ => Opens.mem_iSup.mpr ⟨y, hyU y⟩
  have hUij : ∀ i j : Y, IsAffineOpen (U i ⊓ U j) := fun i j =>
    isAffineOpen_inf_of_sep pY (hU i) (hU j)
  have hne_ij : ∀ i j : Y, (U i ⊓ U j).1.Nonempty := fun i j =>
    nonempty_inf_opens ⟨i, hyU i⟩ ⟨j, hyU j⟩
  -- Pull back each `ψ₀ i` to any affine open `W ≤ U i`
  have hresIso : ∀ (i : Y) (W : Y.Opens) (hW : IsAffineOpen W) (hWi : W ≤ U i),
      ∃ α : (f ⁻¹ᵁ W).toScheme ≅ Spec (.of (LaurentPolynomial Γ(Y, W))),
        α.hom ≫ Spec.map (CommRingCat.ofHom LaurentPolynomial.C) =
          f.resLE W (f ⁻¹ᵁ W) le_rfl ≫ hW.isoSpec.hom ∧
        α.inv ≫ X.homOfLE (f.preimage_mono hWi) =
          Spec.map (CommRingCat.ofHom (laurentTwistHom
            (Y.presheaf.map (homOfLE hWi).op).hom 1 1)) ≫ (ψ₀ i).inv := by
    intro i W hW hWi
    set ρ := (Y.presheaf.map (homOfLE hWi).op).hom
    have : IsOpenImmersion (Spec.map (Y.presheaf.map (homOfLE hWi).op)) :=
      isOpenImmersion_specMap_res (hU i) hW hWi
    have hpbL := isPullback_specLaurent ρ
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (laurentTwistHom ρ 1 1))) :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpbL.flip inferInstance
    let gW : Spec (.of (LaurentPolynomial Γ(Y, W))) ⟶ (f ⁻¹ᵁ U i).toScheme :=
      Spec.map (CommRingCat.ofHom (laurentTwistHom ρ 1 1)) ≫ (ψ₀ i).inv
    have : IsOpenImmersion gW := by dsimp only [gW]; infer_instance
    have hrng : gW.opensRange = (X.homOfLE (f.preimage_mono hWi)).opensRange := by
      ext z
      constructor
      · rintro ⟨q, rfl⟩
        have hfz : f (gW q).1 ∈ W := by
          have h1 : (gW ≫ f.resLE (U i) (f ⁻¹ᵁ U i) le_rfl ≫ (hU i).isoSpec.hom) q =
              (Spec.map (CommRingCat.ofHom LaurentPolynomial.C) ≫
                Spec.map (Y.presheaf.map (homOfLE hWi).op)) q := by
            dsimp only [gW]
            rw [Category.assoc, ← hψ₀ i, ← Category.assoc (ψ₀ i).inv,
              Iso.inv_hom_id, Category.id_comp]
            exact congr_arg (fun m => m q) hpbL.w
          have h2 := congr_arg ((hU i).isoSpec.inv ≫ (U i).ι) h1
          simp only [← Scheme.Hom.comp_apply, Category.assoc] at h2
          rw [Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι] at h2
          have h3 : Spec.map (Y.presheaf.map (homOfLE hWi).op) ≫ (hU i).isoSpec.inv ≫ (U i).ι =
              hW.isoSpec.inv ≫ W.ι := by
            rw [← Category.assoc, ← affineOpen_specMap_res (hU i) hW hWi, Category.assoc,
              Scheme.homOfLE_ι]
          rw [h3] at h2
          set w0 : W.toScheme :=
            hW.isoSpec.inv (Spec.map (CommRingCat.ofHom LaurentPolynomial.C) q)
          have h2' : f (gW q).1 = w0.1 := h2
          rw [h2']; exact w0.2
        exact ⟨⟨(gW q).1, hfz⟩,
          (f ⁻¹ᵁ U i).ι.isOpenEmbedding.injective (homOfLE_val _ _)⟩
      · rintro ⟨w, rfl⟩
        set q0 := (ψ₀ i).hom (X.homOfLE (f.preimage_mono hWi) w)
        have hs : Spec.map (CommRingCat.ofHom LaurentPolynomial.C) q0 =
            Spec.map (Y.presheaf.map (homOfLE hWi).op) (hW.isoSpec.hom ⟨f w.1, w.2⟩) := by
          have h1 : Spec.map (CommRingCat.ofHom LaurentPolynomial.C) q0 =
              (hU i).isoSpec.hom
                ((f.resLE (U i) (f ⁻¹ᵁ U i) le_rfl) (X.homOfLE (f.preimage_mono hWi) w)) :=
            congr_arg (fun m => m (X.homOfLE (f.preimage_mono hWi) w)) (hψ₀ i)
          rw [h1]
          apply (hU i).isoSpec.inv.isOpenEmbedding.injective
          have h2 : (hU i).isoSpec.inv
              (Spec.map (Y.presheaf.map (homOfLE hWi).op) (hW.isoSpec.hom ⟨f w.1, w.2⟩)) =
              Y.homOfLE hWi (hW.isoSpec.inv (hW.isoSpec.hom ⟨f w.1, w.2⟩)) :=
            (congr_arg (fun m => m (hW.isoSpec.hom ⟨f w.1, w.2⟩))
              (affineOpen_specMap_res (hU i) hW hWi)).symm
          have ha : (hU i).isoSpec.inv ((hU i).isoSpec.hom
              ((f.resLE (U i) (f ⁻¹ᵁ U i) le_rfl) (X.homOfLE (f.preimage_mono hWi) w))) =
              (f.resLE (U i) (f ⁻¹ᵁ U i) le_rfl) (X.homOfLE (f.preimage_mono hWi) w) :=
            congr_arg (fun m : (U i).toScheme ⟶ (U i).toScheme => m _) (hU i).isoSpec.hom_inv_id
          have hb : hW.isoSpec.inv (hW.isoSpec.hom ⟨f w.1, w.2⟩) = ⟨f w.1, w.2⟩ :=
            congr_arg (fun m : W.toScheme ⟶ W.toScheme => m _) hW.isoSpec.hom_inv_id
          rw [ha, h2, hb]
          refine (U i).ι.isOpenEmbedding.injective
            (((resLE_val f le_rfl _).trans
              (congr_arg f (homOfLE_val (f.preimage_mono hWi) w))).trans ?_)
          exact (homOfLE_val hWi ⟨f w.1, w.2⟩).symm
        obtain ⟨t, ht1, _⟩ := Scheme.Pullback.exists_preimage_pullback q0 _ hs
        refine ⟨hpbL.isoPullback.inv t, ?_⟩
        dsimp only [gW, Scheme.Hom.comp_apply]
        have ht' : Spec.map (CommRingCat.ofHom (laurentTwistHom ρ 1 1))
            (hpbL.isoPullback.inv t) = q0 := by
          rw [← ht1]; exact congr_arg (fun m => m t) hpbL.isoPullback_inv_fst
        change (ψ₀ i).inv (Spec.map (CommRingCat.ofHom (laurentTwistHom ρ 1 1))
          (hpbL.isoPullback.inv t)) = _
        rw [ht']; exact congr_arg (fun m : (f ⁻¹ᵁ U i).toScheme ⟶ (f ⁻¹ᵁ U i).toScheme => m _)
          (ψ₀ i).hom_inv_id
    let eiso : Spec (.of (LaurentPolynomial Γ(Y, W))) ≅ (f ⁻¹ᵁ W).toScheme :=
      IsOpenImmersion.isoOfRangeEq gW (X.homOfLE (f.preimage_mono hWi))
        (congr_arg (fun O : (f ⁻¹ᵁ U i).toScheme.Opens => (O : Set (f ⁻¹ᵁ U i).toScheme)) hrng)
    refine ⟨eiso.symm, ?_, ?_⟩
    · have h1 : eiso.hom ≫ X.homOfLE (f.preimage_mono hWi) = gW :=
        IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      rw [Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc]
      rw [← cancel_mono (Spec.map (Y.presheaf.map (homOfLE hWi).op)), Category.assoc,
        Category.assoc]
      have hsub : hW.isoSpec.hom ≫ Spec.map (Y.presheaf.map (homOfLE hWi).op) =
          Y.homOfLE hWi ≫ (hU i).isoSpec.hom := by
        rw [← Iso.eq_inv_comp, ← Category.assoc, affineOpen_specMap_res (hU i) hW hWi,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [hsub]
      have hres : f.resLE W (f ⁻¹ᵁ W) le_rfl ≫ Y.homOfLE hWi =
          X.homOfLE (f.preimage_mono hWi) ≫ f.resLE (U i) (f ⁻¹ᵁ U i) le_rfl := by
        rw [← cancel_mono (U i).ι]; simp
      rw [← Category.assoc (f.resLE _ _ _), hres,
        Category.assoc (X.homOfLE (f.preimage_mono hWi)),
        ← Category.assoc eiso.hom, h1, Category.assoc]
      rw [← hψ₀ i, Iso.inv_hom_id_assoc]
      exact hpbL.w.symm
    · exact IsOpenImmersion.isoOfRangeEq_hom_fac gW (X.homOfLE (f.preimage_mono hWi))
        (congr_arg (fun O : (f ⁻¹ᵁ U i).toScheme.Opens => (O : Set (f ⁻¹ᵁ U i).toScheme)) hrng)
  -- Extract raw transitions `(u₀ i j, ε₀ i j)` on `U i ⊓ U j`
  have htrans₀ : ∀ i j : Y, ∃ (u : Γ(Y, U i ⊓ U j)ˣ) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧
      Spec.map (CommRingCat.ofHom (laurentTwistHom
        (Y.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op).hom 1 1)) ≫
        (ψ₀ i).inv ≫ (f ⁻¹ᵁ U i).ι =
      Spec.map (CommRingCat.ofHom (laurentTwistHom
        (Y.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op).hom u ε)) ≫
        (ψ₀ j).inv ≫ (f ⁻¹ᵁ U j).ι := by
    intro i j
    have : IsDomain Γ(Y, U i ⊓ U j) :=
      isDomain_sections_of_integral Y (hUij i j) (hne_ij i j)
    obtain ⟨αi, hαi_p, hαi_f⟩ := hresIso i (U i ⊓ U j) (hUij i j) inf_le_left
    obtain ⟨αj, hαj_p, hαj_f⟩ := hresIso j (U i ⊓ U j) (hUij i j) inf_le_right
    let aut : Spec (.of (LaurentPolynomial Γ(Y, U i ⊓ U j))) ≅
        Spec (.of (LaurentPolynomial Γ(Y, U i ⊓ U j))) := αi.symm ≪≫ αj
    have haut_p : aut.hom ≫ Spec.map (CommRingCat.ofHom LaurentPolynomial.C) =
        Spec.map (CommRingCat.ofHom LaurentPolynomial.C) := by
      simp [aut, hαj_p, ← hαi_p]
    have haut_inv_p : aut.inv ≫ Spec.map (CommRingCat.ofHom LaurentPolynomial.C) =
        Spec.map (CommRingCat.ofHom LaurentPolynomial.C) := by
      simp [aut, hαi_p, ← hαj_p]
    let φ : LaurentPolynomial Γ(Y, U i ⊓ U j) →+* LaurentPolynomial Γ(Y, U i ⊓ U j) :=
      (Spec.preimage aut.hom).hom
    let φ' : LaurentPolynomial Γ(Y, U i ⊓ U j) →+* LaurentPolynomial Γ(Y, U i ⊓ U j) :=
      (Spec.preimage aut.inv).hom
    have hφC : ∀ a, φ (LaurentPolynomial.C a) = LaurentPolynomial.C a := fun a => by
      have h1 : Spec.map (CommRingCat.ofHom (φ.comp LaurentPolynomial.C)) =
          Spec.map (CommRingCat.ofHom LaurentPolynomial.C) := by
        change Spec.map (CommRingCat.ofHom LaurentPolynomial.C ≫ Spec.preimage aut.hom) = _
        rw [Spec.map_comp, Spec.map_preimage, haut_p]
      exact ConcreteCategory.congr_hom (Spec.map_injective h1) a
    have hφ'C : ∀ a, φ' (LaurentPolynomial.C a) = LaurentPolynomial.C a := fun a => by
      have h1 : Spec.map (CommRingCat.ofHom (φ'.comp LaurentPolynomial.C)) =
          Spec.map (CommRingCat.ofHom LaurentPolynomial.C) := by
        change Spec.map (CommRingCat.ofHom LaurentPolynomial.C ≫ Spec.preimage aut.inv) = _
        rw [Spec.map_comp, Spec.map_preimage, haut_inv_p]
      exact ConcreteCategory.congr_hom (Spec.map_injective h1) a
    have hcomp : φ'.comp φ = RingHom.id _ := by
      have h1 : Spec.map (CommRingCat.ofHom (φ'.comp φ)) =
          Spec.map (CommRingCat.ofHom (RingHom.id _)) := by
        change Spec.map (Spec.preimage aut.hom ≫ Spec.preimage aut.inv) = _
        rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, aut.inv_hom_id,
          ← Spec.map_id]; rfl
      exact CommRingCat.hom_ext_iff.mp (Spec.map_injective h1)
    obtain ⟨u, ε, hε, hφeq⟩ := laurent_aut_of_domain φ φ' hφC hφ'C hcomp
    have hauthom : aut.hom =
        Spec.map (CommRingCat.ofHom (laurentTwistHom (RingHom.id _) u ε)) := by
      rw [← hφeq]; exact (Spec.map_preimage aut.hom).symm
    refine ⟨u, ε, hε, ?_⟩
    have h1 : αi.inv ≫ (f ⁻¹ᵁ (U i ⊓ U j)).ι = aut.hom ≫ αj.inv ≫ (f ⁻¹ᵁ (U i ⊓ U j)).ι := by
      simp [aut]
    have hi : αi.inv ≫ (f ⁻¹ᵁ (U i ⊓ U j)).ι =
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE inf_le_left).op).hom 1 1)) ≫
          (ψ₀ i).inv ≫ (f ⁻¹ᵁ U i).ι := by
      rw [← Scheme.homOfLE_ι X (f.preimage_mono (inf_le_left : U i ⊓ U j ≤ U i)),
        ← Category.assoc, hαi_f, Category.assoc]
    have hj : αj.inv ≫ (f ⁻¹ᵁ (U i ⊓ U j)).ι =
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE inf_le_right).op).hom 1 1)) ≫
          (ψ₀ j).inv ≫ (f ⁻¹ᵁ U j).ι := by
      rw [← Scheme.homOfLE_ι X (f.preimage_mono (inf_le_right : U i ⊓ U j ≤ U j)),
        ← Category.assoc, hαj_f, Category.assoc]
    rw [← hi, h1, hj, hauthom, ← Category.assoc, ← Spec.map_comp]
    refine congr_arg (· ≫ _) (congr_arg Spec.map (CommRingCat.hom_ext ?_))
    change (laurentTwistHom _ u ε).comp (laurentTwistHom _ 1 1) = _
    rw [laurentTwistHom_comp]
    simp
  choose u₀ ε₀ hε₀ htr₀ using htrans₀
  -- Cocycle relation on any nonempty affine `W ≤ U i ⊓ U j ⊓ U k`
  have hcoc_eq : ∀ (i j k : Y) (W : Y.Opens) (hW : IsAffineOpen W)
      (hij : W ≤ U i ⊓ U j) (hjk : W ≤ U j ⊓ U k) (hik : W ≤ U i ⊓ U k),
      laurentTwistHom (RingHom.id Γ(Y, W))
        (resUnits hij (u₀ i j) ^ ε₀ j k * resUnits hjk (u₀ j k)) (ε₀ i j * ε₀ j k) =
      laurentTwistHom (RingHom.id Γ(Y, W)) (resUnits hik (u₀ i k)) (ε₀ i k) := by
    intro i j k W hW hij hjk hik
    have hWk : W ≤ U k := hjk.trans inf_le_right
    obtain ⟨αk, _, hαk_f⟩ := hresIso k W hW hWk
    have hstep : ∀ (a b : Y) (hab : W ≤ U a ⊓ U b),
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE (hab.trans inf_le_left)).op).hom 1 1)) ≫
          (ψ₀ a).inv ≫ (f ⁻¹ᵁ U a).ι =
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE (hab.trans inf_le_right)).op).hom
          (resUnits hab (u₀ a b)) (ε₀ a b))) ≫
          (ψ₀ b).inv ≫ (f ⁻¹ᵁ U b).ι := fun a b hab => by
      have h := congr_arg (Spec.map (CommRingCat.ofHom (laurentTwistHom
        (Y.presheaf.map (homOfLE hab).op).hom 1 1)) ≫ ·) (htr₀ a b)
      simp only [← Category.assoc, ← Spec.map_comp] at h
      have hl : CommRingCat.ofHom (laurentTwistHom
            (Y.presheaf.map (homOfLE (inf_le_left : U a ⊓ U b ≤ U a)).op).hom 1 1) ≫
          CommRingCat.ofHom (laurentTwistHom (Y.presheaf.map (homOfLE hab).op).hom 1 1) =
          CommRingCat.ofHom (laurentTwistHom
            (Y.presheaf.map (homOfLE (hab.trans inf_le_left)).op).hom 1 1) := by
        apply CommRingCat.hom_ext
        change (laurentTwistHom _ 1 1).comp (laurentTwistHom _ 1 1) = _
        rw [laurentTwistHom_comp]
        simp [← CommRingCat.hom_comp, ← Functor.map_comp, ← op_comp, homOfLE_comp]
      have hr : CommRingCat.ofHom (laurentTwistHom
            (Y.presheaf.map (homOfLE (inf_le_right : U a ⊓ U b ≤ U b)).op).hom
            (u₀ a b) (ε₀ a b)) ≫
          CommRingCat.ofHom (laurentTwistHom (Y.presheaf.map (homOfLE hab).op).hom 1 1) =
          CommRingCat.ofHom (laurentTwistHom
            (Y.presheaf.map (homOfLE (hab.trans inf_le_right)).op).hom
            (resUnits hab (u₀ a b)) (ε₀ a b)) := by
        apply CommRingCat.hom_ext
        change (laurentTwistHom _ 1 1).comp (laurentTwistHom _ (u₀ a b) (ε₀ a b)) = _
        rw [laurentTwistHom_comp]
        simp [resUnits, ← CommRingCat.hom_comp, ← Functor.map_comp, ← op_comp, homOfLE_comp]
      rw [hl, hr] at h
      simpa only [Category.assoc] using h
    have h12 := hstep i j hij
    have h23 := hstep j k hjk
    have h13 := hstep i k hik
    have h23' := congr_arg (Spec.map (CommRingCat.ofHom (laurentTwistHom
      (RingHom.id Γ(Y, W)) (resUnits hij (u₀ i j)) (ε₀ i j))) ≫ ·) h23
    have h23L : Spec.map (CommRingCat.ofHom (laurentTwistHom (RingHom.id Γ(Y, W))
          (resUnits hij (u₀ i j)) (ε₀ i j))) ≫
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE (hjk.trans inf_le_left)).op).hom 1 1)) =
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE (hij.trans inf_le_right)).op).hom
          (resUnits hij (u₀ i j)) (ε₀ i j))) := by
      rw [← Spec.map_comp]; refine congr_arg Spec.map (CommRingCat.hom_ext ?_)
      change (laurentTwistHom _ _ _).comp (laurentTwistHom _ 1 1) = _
      rw [laurentTwistHom_comp]; simp
    have h23R : Spec.map (CommRingCat.ofHom (laurentTwistHom (RingHom.id Γ(Y, W))
          (resUnits hij (u₀ i j)) (ε₀ i j))) ≫
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE hWk).op).hom (resUnits hjk (u₀ j k)) (ε₀ j k))) =
        Spec.map (CommRingCat.ofHom (laurentTwistHom (RingHom.id Γ(Y, W))
          (resUnits hjk (u₀ j k) * resUnits hij (u₀ i j) ^ ε₀ j k) (ε₀ i j * ε₀ j k))) ≫
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE hWk).op).hom 1 1)) := by
      rw [← Spec.map_comp, ← Spec.map_comp]; refine congr_arg Spec.map (CommRingCat.hom_ext ?_)
      change (laurentTwistHom _ _ _).comp (laurentTwistHom _ _ _) =
        (laurentTwistHom _ _ _).comp (laurentTwistHom _ 1 1)
      rw [laurentTwistHom_comp, laurentTwistHom_comp]
      simp only [RingHom.id_comp, map_one, zpow_one, one_mul, mul_one]; rfl
    replace h23' : (Spec.map (CommRingCat.ofHom (laurentTwistHom (RingHom.id Γ(Y, W))
          (resUnits hij (u₀ i j)) (ε₀ i j))) ≫
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE (hjk.trans inf_le_left)).op).hom 1 1))) ≫
        (ψ₀ j).inv ≫ (f ⁻¹ᵁ U j).ι =
      (Spec.map (CommRingCat.ofHom (laurentTwistHom (RingHom.id Γ(Y, W))
          (resUnits hij (u₀ i j)) (ε₀ i j))) ≫
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE hWk).op).hom (resUnits hjk (u₀ j k)) (ε₀ j k)))) ≫
        (ψ₀ k).inv ≫ (f ⁻¹ᵁ U k).ι := by
      simpa only [Category.assoc] using h23'
    rw [h23L, ← h12, h13, h23R, Category.assoc] at h23'
    have hrhs : Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE hWk).op).hom (resUnits hik (u₀ i k)) (ε₀ i k))) =
        Spec.map (CommRingCat.ofHom (laurentTwistHom (RingHom.id Γ(Y, W))
          (resUnits hik (u₀ i k)) (ε₀ i k))) ≫
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE hWk).op).hom 1 1)) := by
      rw [← Spec.map_comp]; refine congr_arg Spec.map (CommRingCat.hom_ext ?_)
      change _ = (laurentTwistHom _ _ _).comp (laurentTwistHom _ 1 1)
      rw [laurentTwistHom_comp]; simp
    rw [hrhs, Category.assoc] at h23'
    have hmono : Mono (Spec.map (CommRingCat.ofHom (laurentTwistHom
        (Y.presheaf.map (homOfLE hWk).op).hom 1 1)) ≫ (ψ₀ k).inv ≫ (f ⁻¹ᵁ U k).ι) := by
      rw [← Category.assoc, ← hαk_f, Category.assoc, Scheme.homOfLE_ι]
      infer_instance
    have hspec := (cancel_mono _).mp h23'.symm
    have hring : laurentTwistHom (RingHom.id Γ(Y, W))
          (resUnits hjk (u₀ j k) * resUnits hij (u₀ i j) ^ ε₀ j k) (ε₀ i j * ε₀ j k) =
        laurentTwistHom (RingHom.id Γ(Y, W)) (resUnits hik (u₀ i k)) (ε₀ i k) :=
      CommRingCat.hom_ext_iff.mp (Spec.map_injective hspec)
    rwa [mul_comm (resUnits hjk (u₀ j k))] at hring
  have hε_sq : ∀ i j : Y, ε₀ i j * ε₀ i j = 1 := fun i j => by
    rcases hε₀ i j with h | h <;> rw [h] <;> norm_num
  have hε_coc : ∀ i j k : Y, ε₀ i j * ε₀ j k = ε₀ i k := by
    intro i j k
    set W := (U i ⊓ U j) ⊓ U k
    have hW : IsAffineOpen W := isAffineOpen_inf_of_sep pY (hUij i j) (hU k)
    have hneW : W.1.Nonempty :=
      nonempty_inf_opens (hne_ij i j) ⟨k, hyU k⟩
    have : IsDomain Γ(Y, W) := isDomain_sections_of_integral Y hW hneW
    have hc := DFunLike.congr_fun
      (hcoc_eq i j k W hW inf_le_left
        (fun _ hy => ⟨hy.1.2, hy.2⟩) (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
      (LaurentPolynomial.T 1)
    simp only [laurentTwistHom_T, zpow_one, mul_one] at hc
    exact (laurent_monomial_inj (Units.ne_zero _) hc).2
  obtain ⟨i₀⟩ : Nonempty Y := inferInstance
  -- Untwist `ψ₀ i` by `T ↦ T^{ε₀ i₀ i}` so all transition exponents become `+1`.
  let twistIso : ∀ (R : Type) [CommRing R] (ε : ℤ), ε * ε = 1 →
      (Spec (.of (LaurentPolynomial R)) ≅ Spec (.of (LaurentPolynomial R))) := fun R _ ε hε =>
    { hom := Spec.map (CommRingCat.ofHom (laurentTwistHom (RingHom.id R) 1 ε))
      inv := Spec.map (CommRingCat.ofHom (laurentTwistHom (RingHom.id R) 1 ε))
      hom_inv_id := by
        rw [← Spec.map_comp, ← Spec.map_id]; congr 1; apply CommRingCat.hom_ext
        change (laurentTwistHom _ 1 ε).comp (laurentTwistHom _ 1 ε) = _
        rw [laurentTwistHom_comp]; simp [hε, laurentTwistHom_id]
      inv_hom_id := by
        rw [← Spec.map_comp, ← Spec.map_id]; congr 1; apply CommRingCat.hom_ext
        change (laurentTwistHom _ 1 ε).comp (laurentTwistHom _ 1 ε) = _
        rw [laurentTwistHom_comp]; simp [hε, laurentTwistHom_id] }
  let ψ : ∀ i : Y, (f ⁻¹ᵁ U i).toScheme ≅ Spec (.of (LaurentPolynomial Γ(Y, U i))) :=
    fun i => ψ₀ i ≪≫ twistIso Γ(Y, U i) (ε₀ i₀ i) (hε_sq i₀ i)
  let u : ∀ i j : Y, Γ(Y, U i ⊓ U j)ˣ := fun i j => (u₀ i j) ^ (ε₀ i₀ j)
  have hε_tr : ∀ i j : Y, ε₀ i₀ i * ε₀ i j * ε₀ i₀ j = 1 := fun i j => by
    rw [hε_coc i₀ i j, hε_sq i₀ j]
  have htr : ∀ i j : Y,
      Spec.map (CommRingCat.ofHom (laurentTwistHom
        (Y.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op).hom 1 1)) ≫
        (ψ i).inv ≫ (f ⁻¹ᵁ U i).ι =
      Spec.map (CommRingCat.ofHom (laurentTwistHom
        (Y.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op).hom (u i j) 1)) ≫
        (ψ j).inv ≫ (f ⁻¹ᵁ U j).ι := by
    intro i j
    dsimp only [ψ, Iso.trans_inv, twistIso]
    have hL : Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op).hom 1 1)) ≫
        Spec.map (CommRingCat.ofHom (laurentTwistHom (RingHom.id _) 1 (ε₀ i₀ i))) =
        Spec.map (CommRingCat.ofHom (laurentTwistHom (RingHom.id _) 1 (ε₀ i₀ i))) ≫
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (Y.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op).hom 1 1)) := by
      rw [← Spec.map_comp, ← Spec.map_comp]; refine congr_arg Spec.map (CommRingCat.hom_ext ?_)
      change (laurentTwistHom _ _ _).comp (laurentTwistHom _ _ _) =
        (laurentTwistHom _ _ _).comp (laurentTwistHom _ _ _)
      rw [laurentTwistHom_comp, laurentTwistHom_comp]; simp
    simp only [← Category.assoc]
    rw [hL]
    simp only [Category.assoc, htr₀ i j]
    simp only [← Category.assoc, ← Spec.map_comp]
    have hmap : CommRingCat.ofHom (laurentTwistHom
            (Y.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op).hom
            (u₀ i j) (ε₀ i j)) ≫
          CommRingCat.ofHom (laurentTwistHom (RingHom.id Γ(Y, U i ⊓ U j)) 1 (ε₀ i₀ i)) =
        CommRingCat.ofHom (laurentTwistHom (RingHom.id Γ(Y, U j)) 1 (ε₀ i₀ j)) ≫
          CommRingCat.ofHom (laurentTwistHom
            (Y.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op).hom
            (u i j) 1) := by
      apply CommRingCat.hom_ext
      change (laurentTwistHom _ 1 (ε₀ i₀ i)).comp (laurentTwistHom _ (u₀ i j) (ε₀ i j)) =
        (laurentTwistHom _ (u i j) 1).comp (laurentTwistHom _ 1 (ε₀ i₀ j))
      rw [laurentTwistHom_comp, laurentTwistHom_comp]
      have hu1 : (u i j) ^ ε₀ i₀ j = u₀ i j := by
        dsimp only [u]; rw [← zpow_mul, hε_sq i₀ j, zpow_one]
      have hid_u : Units.map (RingHom.id Γ(Y, U i ⊓ U j)).toMonoidHom (u₀ i j) = u₀ i j :=
        Units.ext rfl
      simp only [RingHom.id_comp, RingHom.comp_id, map_one, one_zpow, one_mul, mul_one,
        hu1, hid_u, hε_coc i₀ i j]
    rw [hmap]
  have hu_self : ∀ (i : Y) (W : Y.Opens) (hW : W ≤ U i ⊓ U i),
      Y.presheaf.map (homOfLE hW).op (u i i).val = 1 := by
    intro i W hW
    suffices h1 : (u i i).val = 1 by rw [h1, map_one]
    have : IsDomain Γ(Y, U i ⊓ U i) :=
      isDomain_sections_of_integral Y (hUij i i) (hne_ij i i)
    have hεii : ε₀ i i = 1 := by
      have hcc := hε_coc i i i
      rcases hε₀ i i with h | h <;> (rw [h] at hcc; omega)
    have hc := DFunLike.congr_fun
      (hcoc_eq i i i (U i ⊓ U i) (hUij i i) le_rfl le_rfl le_rfl)
      (LaurentPolynomial.T 1)
    simp only [hεii, zpow_one, mul_one, laurentTwistHom_T] at hc
    have huu : resUnits le_rfl (u₀ i i) * resUnits le_rfl (u₀ i i) = resUnits le_rfl (u₀ i i) :=
      Units.ext (laurent_monomial_inj (Units.ne_zero _) hc).1
    have hu1 : u₀ i i = 1 := by
      have hr : resUnits (le_rfl : U i ⊓ U i ≤ U i ⊓ U i) (u₀ i i) = 1 :=
        mul_left_cancel (huu.trans (mul_one _).symm)
      apply Units.ext
      simpa [resUnits, homOfLE_refl, op_id, Y.presheaf.map_id] using congr_arg Units.val hr
    simp [u, hu1]
  have hu_coc : ∀ (i j k : Y) (W : Y.Opens)
      (hij : W ≤ U i ⊓ U j) (hjk : W ≤ U j ⊓ U k) (hik : W ≤ U i ⊓ U k),
      Y.presheaf.map (homOfLE hij).op (u i j).val *
        Y.presheaf.map (homOfLE hjk).op (u j k).val =
        Y.presheaf.map (homOfLE hik).op (u i k).val := by
    intro i j k W hij hjk hik
    set W₀ := (U i ⊓ U j) ⊓ U k
    have hW₀ : IsAffineOpen W₀ := isAffineOpen_inf_of_sep pY (hUij i j) (hU k)
    have hneW₀ : W₀.1.Nonempty :=
      nonempty_inf_opens (hne_ij i j) ⟨k, hyU k⟩
    have : IsDomain Γ(Y, W₀) := isDomain_sections_of_integral Y hW₀ hneW₀
    have hij₀ : W₀ ≤ U i ⊓ U j := inf_le_left
    have hjk₀ : W₀ ≤ U j ⊓ U k := fun _ hy => ⟨hy.1.2, hy.2⟩
    have hik₀ : W₀ ≤ U i ⊓ U k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
    have hc := DFunLike.congr_fun (hcoc_eq i j k W₀ hW₀ hij₀ hjk₀ hik₀) (LaurentPolynomial.T 1)
    simp only [laurentTwistHom_T, zpow_one, mul_one] at hc
    have hu₀_eq : resUnits hij₀ (u₀ i j) ^ ε₀ j k * resUnits hjk₀ (u₀ j k) =
        resUnits hik₀ (u₀ i k) :=
      Units.ext (laurent_monomial_inj (Units.ne_zero _) hc).1
    have hu_eq := congr_arg (· ^ ε₀ i₀ k) hu₀_eq
    rw [Commute.mul_zpow (Commute.all _ _), ← zpow_mul,
      show ε₀ j k * ε₀ i₀ k = ε₀ i₀ j by
        rw [← hε_coc i₀ j k, mul_comm (ε₀ j k), mul_assoc, hε_sq j k, mul_one]] at hu_eq
    have hval := congr_arg (fun z : Γ(Y, W₀)ˣ =>
      Y.presheaf.map (homOfLE (show W ≤ W₀ from le_inf hij (hjk.trans inf_le_right))).op z.val)
      hu_eq
    have hrz : ∀ {V₁ V₂ : Y.Opens} (h : V₂ ≤ V₁) (v : Γ(Y, V₁)ˣ) (m : ℤ),
        ((resUnits h v) ^ m).val = Y.presheaf.map (homOfLE h).op (v ^ m).val :=
      fun h v m => congr_arg Units.val
        (map_zpow (Units.map (Y.presheaf.map (homOfLE h).op).hom.toMonoidHom) v m).symm
    rw [Units.val_mul, map_mul, hrz, hrz, hrz,
      presheaf_map_comp_apply, presheaf_map_comp_apply, presheaf_map_comp_apply] at hval
    exact hval
  refine ⟨⟨Y, U, hcov, u, hu_self, hu_coc⟩, hU, ψ, ⟨i₀⟩, fun i => ⟨i, hyU i⟩, fun i => ?_, htr⟩
  dsimp only [ψ, Iso.trans_hom, twistIso]
  rw [Category.assoc, ← Spec.map_comp]
  have hC : CommRingCat.ofHom (LaurentPolynomial.C (R := Γ(Y, U i))) ≫
      CommRingCat.ofHom (laurentTwistHom (RingHom.id _) 1 (ε₀ i₀ i)) =
      CommRingCat.ofHom LaurentPolynomial.C := by
    apply CommRingCat.hom_ext; ext r : 1
    exact laurentTwistHom_C (RingHom.id _) 1 (ε₀ i₀ i) r
  rw [hC, hψ₀ i]

private lemma isPullback_opens_inf {Y : Scheme.{0}} (U V : Y.Opens) :
    IsPullback (Y.homOfLE (inf_le_left : U ⊓ V ≤ U))
      (Y.homOfLE (inf_le_right : U ⊓ V ≤ V)) U.ι V.ι := by
  refine isPullback_of_openImmersion _ _ _ _
    ((Scheme.homOfLE_ι _ _).trans (Scheme.homOfLE_ι _ _).symm) ?_
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨Y.homOfLE (inf_le_right : U ⊓ V ≤ V) w,
      (homOfLE_val inf_le_right w).trans (homOfLE_val inf_le_left w).symm⟩
  · rintro ⟨u, hu⟩
    have h1 : V.ι u = U.ι z := hu
    have hzj : z.1 ∈ V := by change U.ι z ∈ V; rw [← h1]; exact u.2
    exact ⟨⟨z.1, z.2, hzj⟩, U.ι.isOpenEmbedding.injective (homOfLE_val inf_le_left _)⟩

private lemma build_projectivization {Y : Scheme.{0}} (C : UnitCocycle Y)
    (hU : ∀ i : C.ι, IsAffineOpen (C.U i))
    (hUij : ∀ i j : C.ι, IsAffineOpen (C.U i ⊓ C.U j))
    (hUijk : ∀ i j k : C.ι, IsAffineOpen (C.U i ⊓ C.U j ⊓ C.U k)) :
    ∃ (P : Scheme.{0}) (π : P ⟶ Y) (ιP : ∀ i : C.ι, projLine Γ(Y, C.U i) ⟶ P),
      IsProjectivization (cocycleBundle C) π ∧
      (∀ i : C.ι, IsOpenImmersion (ιP i)) ∧
      (∀ i : C.ι, ιP i ≫ π = projLineToSpec Γ(Y, C.U i) ≫ (hU i).isoSpec.inv ≫ (C.U i).ι) ∧
      (∀ p : P, ∃ (i : C.ι) (x : projLine Γ(Y, C.U i)), ιP i x = p) ∧
      (∀ i j : C.ι,
        projDiagMap (oRes Y (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)) 1 ≫ ιP i =
          projDiagMap (oRes Y (inf_le_right : C.U i ⊓ C.U j ≤ C.U j)) (C.u i j) ≫ ιP j) := by
  -- Build `Scheme.GlueData` for `P = ℙ(E)`
  let fGD : ∀ i j : C.ι, projLine Γ(Y, C.U i ⊓ C.U j) ⟶ projLine Γ(Y, C.U i) :=
    fun i j => projDiagMap (oRes Y inf_le_left) 1
  have hfGD_open : ∀ i j : C.ι, IsOpenImmersion (fGD i j) := fun i j =>
    isOpenImmersion_projRes (hU i) (hUij i j) inf_le_left
  have hfGD_id : ∀ i : C.ι, IsIso (fGD i i) := fun i => by
    let invf : projLine Γ(Y, C.U i) ⟶ projLine Γ(Y, C.U i ⊓ C.U i) :=
      projDiagMap (oRes Y (le_inf le_rfl le_rfl)) 1
    refine ⟨⟨invf, ?_, ?_⟩⟩
    · dsimp only [fGD, invf]
      rw [projDiagMap_comp]
      rw [oRes_comp Y, oRes_id Y, map_one, mul_one, projDiagMap_id]
    · dsimp only [fGD, invf]
      rw [projDiagMap_comp, oRes_comp Y, oRes_id Y, map_one, mul_one, projDiagMap_id]
  let symHom : ∀ i j : C.ι, Γ(Y, C.U j ⊓ C.U i) →+* Γ(Y, C.U i ⊓ C.U j) :=
    fun i j => oRes Y (le_inf inf_le_right inf_le_left)
  let tGD : ∀ i j : C.ι, projLine Γ(Y, C.U i ⊓ C.U j) ⟶ projLine Γ(Y, C.U j ⊓ C.U i) :=
    fun i j => projDiagMap (symHom i j) (C.u i j)
  have htGD_id : ∀ i : C.ι, tGD i i = 𝟙 _ := fun i => by
    dsimp only [tGD]
    have h1 : symHom i i = RingHom.id _ := oRes_id Y _
    have hu1 : C.u i i = 1 := Units.ext (by
      have := C.u_self i (C.U i ⊓ C.U i) le_rfl
      rwa [presheaf_map_id_apply] at this)
    rw [h1, hu1, projDiagMap_id]
  -- Triple-overlap isomorphism `projLine Γ(Y, U i ⊓ U j ⊓ U k) ≅ pullback (fGD i j) (fGD i k)`
  have htriple : ∀ i j k : C.ι,
      IsPullback
        (projDiagMap (oRes Y (inf_le_left : C.U i ⊓ C.U j ⊓ C.U k ≤ C.U i ⊓ C.U j)) 1)
        (projDiagMap (oRes Y (show C.U i ⊓ C.U j ⊓ C.U k ≤ C.U i ⊓ C.U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)) 1)
        (fGD i j) (fGD i k) := by
    intro i j k
    let _ : IsOpenImmersion (fGD i j) := hfGD_open i j
    let _ : IsOpenImmersion (fGD i k) := hfGD_open i k
    let _ : IsOpenImmersion (projDiagMap (oRes Y
        (inf_le_left : C.U i ⊓ C.U j ⊓ C.U k ≤ C.U i ⊓ C.U j)) 1) :=
      isOpenImmersion_projRes (hUij i j) (hUijk i j k) inf_le_left
    let _ : IsOpenImmersion (projDiagMap (oRes Y
        (show C.U i ⊓ C.U j ⊓ C.U k ≤ C.U i ⊓ C.U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)) 1) :=
      isOpenImmersion_projRes (hUij i k) (hUijk i j k)
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    refine isPullback_of_openImmersion _ _ _ _ ?_ ?_
    · dsimp only [fGD]
      rw [projDiagMap_comp, projDiagMap_comp, oRes_comp Y, oRes_comp Y,
        map_one, mul_one, map_one, mul_one]
    · dsimp only [fGD, oRes]
      rw [opensRange_projRes (hUij i j) (hUijk i j k) inf_le_left,
        opensRange_projRes (hU i) (hUij i k) inf_le_left]
      ext z
      change ((hUij i j).isoSpec.inv ≫ (C.U i ⊓ C.U j).ι) (projLineToSpec _ z) ∈
          C.U i ⊓ C.U j ⊓ C.U k ↔
        ((hU i).isoSpec.inv ≫ (C.U i).ι) (projLineToSpec _ (fGD i j z)) ∈ C.U i ⊓ C.U k
      have hpt : ((hU i).isoSpec.inv ≫ (C.U i).ι) (projLineToSpec _ (fGD i j z)) =
          ((hUij i j).isoSpec.inv ≫ (C.U i ⊓ C.U j).ι) (projLineToSpec _ z) := by
        have hcomp : fGD i j ≫ projLineToSpec Γ(Y, C.U i) ≫ (hU i).isoSpec.inv ≫ (C.U i).ι =
            projLineToSpec Γ(Y, C.U i ⊓ C.U j) ≫ (hUij i j).isoSpec.inv ≫ (C.U i ⊓ C.U j).ι := by
          dsimp only [fGD]
          rw [← Category.assoc, projDiagMap_toSpec, specMap_oRes, Category.assoc,
            ← Category.assoc (Spec.map _),
            ← affineOpen_specMap_res (hU i) (hUij i j) inf_le_left,
            Category.assoc, Scheme.homOfLE_ι]
        exact congr_arg (fun m => m z) hcomp
      rw [hpt]
      set y := ((hUij i j).isoSpec.inv ≫ (C.U i ⊓ C.U j).ι) (projLineToSpec _ z)
      have hy : y ∈ C.U i ⊓ C.U j := ((hUij i j).isoSpec.inv (projLineToSpec _ z)).2
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨hy, h.2⟩⟩
  let permHom : ∀ i j k : C.ι,
      Γ(Y, C.U j ⊓ C.U k ⊓ C.U i) →+* Γ(Y, C.U i ⊓ C.U j ⊓ C.U k) :=
    fun i j k => oRes Y (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (inf_le_left.trans inf_le_left))
  let t'GD : ∀ i j k : C.ι, pullback (fGD i j) (fGD i k) ⟶ pullback (fGD j k) (fGD j i) :=
    fun i j k =>
      (htriple i j k).isoPullback.inv ≫
      projDiagMap (permHom i j k)
        (resUnits (inf_le_left : C.U i ⊓ C.U j ⊓ C.U k ≤ C.U i ⊓ C.U j) (C.u i j)) ≫
      (htriple j k i).isoPullback.hom
  let GD : Scheme.GlueData.{0} :=
    { J := C.ι
      U := fun i => projLine Γ(Y, C.U i)
      V := fun p => projLine Γ(Y, C.U p.1 ⊓ C.U p.2)
      f := fGD
      f_id := hfGD_id
      f_open := hfGD_open
      t := tGD
      t_id := htGD_id
      t' := t'GD
      t_fac := fun i j k => by
        dsimp only [t'GD, tGD]
        rw [← cancel_epi (htriple i j k).isoPullback.hom]
        simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        simp only [Category.assoc, IsPullback.isoPullback_hom_snd,
          IsPullback.isoPullback_hom_fst_assoc, projDiagMap_comp]
        dsimp only [permHom, symHom]
        have hr1 : (oRes Y (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
            (inf_le_left.trans inf_le_left) : C.U i ⊓ C.U j ⊓ C.U k ≤ C.U j ⊓ C.U k ⊓ C.U i)).comp
            (oRes Y (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
              C.U j ⊓ C.U k ⊓ C.U i ≤ C.U j ⊓ C.U i)) =
            oRes Y (le_inf (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_left)) :=
          oRes_comp Y _ _
        have hr2 : (oRes Y (inf_le_left : C.U i ⊓ C.U j ⊓ C.U k ≤ C.U i ⊓ C.U j)).comp
            (oRes Y (le_inf inf_le_right inf_le_left : C.U i ⊓ C.U j ≤ C.U j ⊓ C.U i)) =
            oRes Y (le_inf (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_left)) :=
          oRes_comp Y _ _
        rw [hr1, hr2, map_one, one_mul, mul_one]; rfl
      cocycle := fun i j k => by
        dsimp only [t'GD]
        rw [← cancel_epi (htriple i j k).isoPullback.hom]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]
        rw [← Category.assoc (projDiagMap _ _), projDiagMap_comp,
          ← Category.assoc (projDiagMap _ _), projDiagMap_comp]
        have hr : ((permHom i j k).comp (permHom j k i)).comp (permHom k i j) = RingHom.id _ := by
          ext r; dsimp only [permHom, RingHom.comp_apply, RingHom.id_apply]
          exact (oRes_apply_comp Y _ _ _).trans
            ((oRes_apply_comp Y _ _ r).trans (congr_fun (congr_arg DFunLike.coe (oRes_id Y _)) r))
        have hu : Units.map ((permHom i j k).comp (permHom j k i)).toMonoidHom
              (resUnits inf_le_left (C.u k i)) *
              (Units.map (permHom i j k).toMonoidHom (resUnits inf_le_left (C.u j k)) *
                resUnits inf_le_left (C.u i j)) = 1 := by
          apply Units.ext
          dsimp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe, RingHom.comp_apply,
            resUnits, Units.val_one]
          have hki : permHom i j k (permHom j k i
                (oRes Y (inf_le_left : C.U k ⊓ C.U i ⊓ C.U j ≤ C.U k ⊓ C.U i) (C.u k i).val)) =
              oRes Y (show C.U i ⊓ C.U j ⊓ C.U k ≤ C.U k ⊓ C.U i from
                le_inf inf_le_right (inf_le_left.trans inf_le_left)) (C.u k i).val :=
            (oRes_apply_comp Y _ _ _).trans (oRes_apply_comp Y _ _ _)
          have hjk' : permHom i j k
                (oRes Y (inf_le_left : C.U j ⊓ C.U k ⊓ C.U i ≤ C.U j ⊓ C.U k) (C.u j k).val) =
              oRes Y (show C.U i ⊓ C.U j ⊓ C.U k ≤ C.U j ⊓ C.U k from
                le_inf (inf_le_left.trans inf_le_right) inf_le_right) (C.u j k).val :=
            oRes_apply_comp Y _ _ _
          change permHom i j k (permHom j k i (oRes Y inf_le_left (C.u k i).val)) *
            (permHom i j k (oRes Y inf_le_left (C.u j k).val) *
              oRes Y inf_le_left (C.u i j).val) = 1
          rw [hki, hjk']
          dsimp only [oRes]
          set W3 := C.U i ⊓ C.U j ⊓ C.U k
          have hjk_ki : Y.presheaf.map (homOfLE (show W3 ≤ C.U j ⊓ C.U k from
                fun _ h => ⟨h.1.2, h.2⟩)).op (C.u j k).val *
              Y.presheaf.map (homOfLE (show W3 ≤ C.U k ⊓ C.U i from
                fun _ h => ⟨h.2, h.1.1⟩)).op (C.u k i).val =
              Y.presheaf.map (homOfLE (show W3 ≤ C.U j ⊓ C.U i from
                fun _ h => ⟨h.1.2, h.1.1⟩)).op (C.u j i).val :=
            C.u_cocycle j k i W3 (fun _ h => ⟨h.1.2, h.2⟩)
              (fun _ h => ⟨h.2, h.1.1⟩) (fun _ h => ⟨h.1.2, h.1.1⟩)
          have hij_ji : Y.presheaf.map (homOfLE (inf_le_left : W3 ≤ C.U i ⊓ C.U j)).op
                (C.u i j).val *
              Y.presheaf.map (homOfLE (show W3 ≤ C.U j ⊓ C.U i from
                fun _ h => ⟨h.1.2, h.1.1⟩)).op (C.u j i).val = 1 :=
            (C.u_cocycle i j i W3 inf_le_left (fun _ h => ⟨h.1.2, h.1.1⟩)
              (fun _ h => ⟨h.1.1, h.1.1⟩)).trans
              (C.u_self i W3 (fun _ h => ⟨h.1.1, h.1.1⟩))
          calc _ = Y.presheaf.map (homOfLE (inf_le_left : W3 ≤ C.U i ⊓ C.U j)).op (C.u i j).val *
                (Y.presheaf.map (homOfLE (show W3 ≤ C.U j ⊓ C.U k from
                  fun _ h => ⟨h.1.2, h.2⟩)).op (C.u j k).val *
                 Y.presheaf.map (homOfLE (show W3 ≤ C.U k ⊓ C.U i from
                  fun _ h => ⟨h.2, h.1.1⟩)).op (C.u k i).val) := by ring
            _ = _ := by rw [hjk_ki, hij_ji]
        rw [hr, hu, projDiagMap_id, Category.id_comp] }
  let P : Scheme.{0} := GD.glued
  let πChart : ∀ i : C.ι, GD.U i ⟶ Y :=
    fun i => projLineToSpec Γ(Y, C.U i) ≫ (hU i).isoSpec.inv ≫ (C.U i).ι
  have hπ_glue : ∀ i j : C.ι,
      pullback.fst (GD.ι i) (GD.ι j) ≫ πChart i =
        pullback.snd (GD.ι i) (GD.ι j) ≫ πChart j := by
    intro i j
    let cIso := limit.isoLimitCone ⟨_, GD.vPullbackConeIsLimit i j⟩
    rw [← cancel_epi cIso.inv]
    have hf1 : cIso.inv ≫ pullback.fst (GD.ι i) (GD.ι j) = fGD i j :=
      limit.isoLimitCone_inv_π ⟨_, GD.vPullbackConeIsLimit i j⟩ WalkingCospan.left
    have hf2 : cIso.inv ≫ pullback.snd (GD.ι i) (GD.ι j) = tGD i j ≫ fGD j i :=
      limit.isoLimitCone_inv_π ⟨_, GD.vPullbackConeIsLimit i j⟩ WalkingCospan.right
    rw [← Category.assoc, hf1, ← Category.assoc, hf2]
    change projDiagMap (oRes Y (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)) 1 ≫
        (projLineToSpec Γ(Y, C.U i) ≫ (hU i).isoSpec.inv ≫ (C.U i).ι) =
      (projDiagMap (symHom i j) (C.u i j) ≫
        projDiagMap (oRes Y (inf_le_left : C.U j ⊓ C.U i ≤ C.U j)) 1) ≫
        (projLineToSpec Γ(Y, C.U j) ≫ (hU j).isoSpec.inv ≫ (C.U j).ι)
    have htf0 : projDiagMap (symHom i j) (C.u i j) ≫
          projDiagMap (oRes Y (inf_le_left : C.U j ⊓ C.U i ≤ C.U j)) 1 =
        projDiagMap (oRes Y (inf_le_right : C.U i ⊓ C.U j ≤ C.U j)) (C.u i j) := by
      rw [projDiagMap_comp, map_one, one_mul]
      have hrc : (oRes Y (le_inf inf_le_right inf_le_left : C.U i ⊓ C.U j ≤ C.U j ⊓ C.U i)).comp
          (oRes Y (inf_le_left : C.U j ⊓ C.U i ≤ C.U j)) =
          oRes Y (inf_le_right : C.U i ⊓ C.U j ≤ C.U j) := oRes_comp Y _ _
      exact congr_arg (projDiagMap · (C.u i j)) hrc
    rw [htf0]
    simp only [← Category.assoc, projDiagMap_toSpec, specMap_oRes]
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc, ← affineOpen_specMap_res (hU i) (hUij i j) inf_le_left,
      ← Category.assoc (Spec.map _), ← affineOpen_specMap_res (hU j) (hUij i j) inf_le_right,
      Category.assoc, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  let π : P ⟶ Y := GD.openCover.glueMorphisms πChart hπ_glue
  have hι_π : ∀ i : C.ι, GD.ι i ≫ π = πChart i := fun i =>
    GD.openCover.ι_glueMorphisms πChart hπ_glue i
  have hι_open : ∀ i : C.ι, IsOpenImmersion (GD.ι i) := GD.ι_isOpenImmersion
  have hι_range : ∀ i : C.ι, @Scheme.Hom.opensRange _ _ (GD.ι i) (hι_open i) = π ⁻¹ᵁ C.U i := by
    intro i
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      change (GD.ι i ≫ π) x ∈ C.U i
      rw [hι_π i]
      exact ((hU i).isoSpec.inv (projLineToSpec _ x)).2
    · intro hz
      obtain ⟨j, x, rfl⟩ := GD.openCover.exists_eq z
      change (GD.ι j ≫ π) x ∈ C.U i at hz
      rw [hι_π j] at hz
      have hxj : (πChart j) x ∈ C.U j ⊓ C.U i :=
        ⟨((hU j).isoSpec.inv (projLineToSpec _ x)).2, hz⟩
      have := hfGD_open j i
      have hxrange : x ∈ (fGD j i).opensRange := by
        dsimp only [fGD, oRes]
        rw [opensRange_projRes (hU j) (hUij j i) inf_le_left]; exact hxj
      obtain ⟨w, rfl⟩ := hxrange
      refine ⟨fGD i j (tGD j i w), ?_⟩
      change ((tGD j i ≫ fGD i j) ≫ GD.ι i) w = (fGD j i ≫ GD.ι j) w
      rw [Category.assoc, GD.glue_condition j i]
  -- Local trivializations `θ i : (π ⁻¹ᵁ U i).toScheme ≅ projLine Γ(Y, U i)`
  let θ : ∀ i : C.ι, (π ⁻¹ᵁ C.U i).toScheme ≅ projLine Γ(Y, C.U i) := fun i =>
    letI := hι_open i
    (IsOpenImmersion.isoOfRangeEq (GD.ι i) (π ⁻¹ᵁ C.U i).ι
      (by
        exact (congr_arg (fun O : P.Opens => (O : Set P)) (hι_range i)).trans
          (Scheme.Opens.range_ι (π ⁻¹ᵁ C.U i)).symm)).symm
  have hθ_inv_ι : ∀ i : C.ι, (θ i).inv ≫ (π ⁻¹ᵁ C.U i).ι = GD.ι i := fun i => by
    let _ := hι_open i
    dsimp only [θ, Iso.symm_inv]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac (GD.ι i) (π ⁻¹ᵁ C.U i).ι _
  -- Verify `IsProjectivization E π`
  let E : Y.Modules := cocycleBundle C
  have hProj : IsProjectivization E π := by
    refine ⟨C.ι, C.U, cocycleBundleTriv C, θ, hU, C.hcov, fun i => ?_,
      fun i j W _ hWi hWj hWi' hWj' M hM => ?_⟩
    · rw [← affineOpen_isoSpec_hom (hU i), ← cancel_epi (θ i).inv, Iso.inv_hom_id_assoc]
      rw [← cancel_mono (hU i).isoSpec.inv, Category.assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
      rw [← cancel_mono (C.U i).ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
        ← Category.assoc (θ i).inv, hθ_inv_ι i, hι_π i]
    · have hMeq := cocycleBundle_transition_eq C i j W hWi hWj hWi' hWj' M hM
      refine ⟨projDiagMap (oRes Y hWi) 1,
        projDiagMap (oRes Y hWj) (resUnits (le_inf hWi hWj) (C.u i j)),
        ⟨gradedSemilinear (oRes Y hWi) (diagMat (1 : Γ(Y, W)ˣ).val),
          irrelevant_le_diag (oRes Y hWi) 1, ?_, rfl⟩,
        ⟨gradedSemilinear (oRes Y hWj)
            (diagMat (resUnits (le_inf hWi hWj) (C.u i j)).val),
          irrelevant_le_diag (oRes Y hWj) _, ?_, rfl⟩,
        ?_⟩
      · rw [Units.val_one, diagMat_one]; exact isGradedSemilinear_gradedSemilinear _ _
      · exact hMeq.symm ▸ isGradedSemilinear_gradedSemilinear _ _
      · rw [hθ_inv_ι i, hθ_inv_ι j]
        have hgc := congr_arg
          (projDiagMap (oRes Y (le_inf hWi hWj)) 1 ≫ ·) (GD.glue_condition i j)
        have hL : projDiagMap (oRes Y (le_inf hWi hWj)) 1 ≫ fGD i j =
            projDiagMap (oRes Y hWi) 1 := by
          dsimp only [fGD]
          rw [projDiagMap_comp, oRes_comp Y, map_one, mul_one]
        have hR : projDiagMap (oRes Y (le_inf hWi hWj)) 1 ≫ tGD i j ≫ fGD j i =
            projDiagMap (oRes Y hWj) (resUnits (le_inf hWi hWj) (C.u i j)) := by
          dsimp only [tGD, fGD, symHom]
          rw [projDiagMap_comp, projDiagMap_comp, map_one, one_mul, mul_one]
          have hrc : (oRes Y (le_inf hWi hWj)).comp
              ((oRes Y (le_inf inf_le_right inf_le_left : C.U i ⊓ C.U j ≤ C.U j ⊓ C.U i)).comp
                (oRes Y (inf_le_left : C.U j ⊓ C.U i ≤ C.U j))) =
              oRes Y hWj := by
            ext r; exact (oRes_apply_comp Y _ _ _).trans (oRes_apply_comp Y _ _ r)
          exact congr_arg₂ projDiagMap hrc rfl
        have hgc' : (projDiagMap (oRes Y (le_inf hWi hWj)) 1 ≫ fGD i j) ≫ GD.ι i =
            (projDiagMap (oRes Y (le_inf hWi hWj)) 1 ≫ tGD i j ≫ fGD j i) ≫ GD.ι j := by
          simpa only [Category.assoc] using hgc.symm
        rw [hL, hR] at hgc'
        exact hgc'
  refine ⟨P, π, GD.ι, hProj, hι_open, hι_π, fun p => GD.openCover.exists_eq p, fun i j => ?_⟩
  have htf : tGD i j ≫ fGD j i =
      projDiagMap (oRes Y (inf_le_right : C.U i ⊓ C.U j ≤ C.U j)) (C.u i j) := by
    dsimp only [tGD, fGD, symHom]
    rw [projDiagMap_comp, map_one, one_mul]
    exact congr_arg (projDiagMap · (C.u i j))
      (oRes_comp Y (le_inf inf_le_right inf_le_left) inf_le_left)
  change fGD i j ≫ GD.ι i = _
  rw [← GD.glue_condition i j, ← Category.assoc, htf]

/-- Glue the projectivization `P = ℙ(E) ⟶ Y`, its two disjoint sections `s₁, s₂ : Y ⟶ P`,
and the `Y`-isomorphism `e : X ≅ (P \ (s₁(Y) ∪ s₂(Y)))`. -/
protected theorem solution_aux :
    ∀ (X Y : Scheme.{0}) (pX : X ⟶ baseC) (pY : Y ⟶ baseC) (f : X ⟶ Y),
      f ≫ pY = pX →
      IsSmoothComplexVariety pX →
      IsSmoothComplexVariety pY →
      IsZariskiLocallyTrivialCStarBundle pY f →
      ∃ (E : Y.Modules) (P : Scheme.{0}) (π : P ⟶ Y) (s₁ s₂ : Y ⟶ P)
        (W : P.Opens) (e : X ≅ W.toScheme),
        IsLocallyFreeOfRank 2 E ∧
        IsProjectivization E π ∧
        s₁ ≫ π = 𝟙 Y ∧
        s₂ ≫ π = 𝟙 Y ∧
        s₁ ≠ s₂ ∧
        (W : Set P) = (Set.range s₁ ∪ Set.range s₂)ᶜ ∧
        e.hom ≫ W.ι ≫ π = f := by
  intro X Y pX pY f _ _ hY hbundle
  have : IsIntegral Y := hY.1
  have : IsSeparated pY := hY.2.1
  obtain ⟨C, hU, ψ, _, _, hψ_proj, hψ_tr⟩ := extract_principal_cocycle pY f hbundle
  have hUij : ∀ i j : C.ι, IsAffineOpen (C.U i ⊓ C.U j) := fun i j =>
    isAffineOpen_inf_of_sep pY (hU i) (hU j)
  have hUijk : ∀ i j k : C.ι, IsAffineOpen (C.U i ⊓ C.U j ⊓ C.U k) := fun i j k =>
    isAffineOpen_inf_of_sep pY (hUij i j) (hU k)
  let E : Y.Modules := cocycleBundle C
  obtain ⟨P, π, ιP, hProj, hι_open, hι_π, hι_surj, hι_glue⟩ :=
    build_projectivization C hU hUij hUijk
  -- Glue the two global regular sections `s₁, s₂ : Y ⟶ P`
  let Ycov : Y.OpenCover := mkOpenCover C.ι (fun i => (C.U i).toScheme)
    (fun i => (C.U i).ι) fun y => by
      have htop : y ∈ (⨆ i : C.ι, C.U i) := by rw [C.hcov]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp htop
      exact ⟨i, ⟨y, hi⟩, rfl⟩
  let mkSec : Fin 2 → (Y ⟶ P) := fun k =>
    Ycov.glueMorphisms (fun i => (hU i).isoSpec.hom ≫ projSec Γ(Y, C.U i) k ≫ ιP i)
      fun i j => by
        change C.ι at i j
        change pullback.fst (C.U i).ι (C.U j).ι ≫ _ =
          pullback.snd (C.U i).ι (C.U j).ι ≫ _
        have hpbU := isPullback_opens_inf (C.U i) (C.U j)
        apply (cancel_epi hpbU.isoPullback.hom).mp
        refine (Category.assoc _ _ _).symm.trans
          ((congr_arg (· ≫ _) hpbU.isoPullback_hom_fst).trans
            (Eq.trans ?_ ((congr_arg (· ≫ _) hpbU.isoPullback_hom_snd.symm).trans
              (Category.assoc _ _ _))))
        apply (cancel_epi (hUij i j).isoSpec.inv).mp
        refine (Category.assoc _ _ _).symm.trans
          ((congr_arg (· ≫ _) (affineOpen_specMap_res (hU i) (hUij i j) inf_le_left)).trans
            (Eq.trans ?_ ((congr_arg (· ≫ _)
              (affineOpen_specMap_res (hU j) (hUij i j) inf_le_right).symm).trans
              (Category.assoc _ _ _))))
        change (Spec.map (CommRingCat.ofHom (oRes Y inf_le_left)) ≫
            ((hU i).isoSpec.inv ≫ (hU i).isoSpec.hom) ≫ projSec Γ(Y, C.U i) k ≫ ιP i) =
          Spec.map (CommRingCat.ofHom (oRes Y inf_le_right)) ≫
            ((hU j).isoSpec.inv ≫ (hU j).isoSpec.hom) ≫ projSec Γ(Y, C.U j) k ≫ ιP j
        rw [Iso.inv_hom_id, Category.id_comp, Iso.inv_hom_id, Category.id_comp,
          ← Category.assoc, ← projSec_projDiagMap (oRes Y inf_le_left) 1 k,
          Category.assoc, hι_glue i j, ← Category.assoc,
          projSec_projDiagMap (oRes Y inf_le_right) (C.u i j) k, Category.assoc]
  let s₁ : Y ⟶ P := mkSec 0
  let s₂ : Y ⟶ P := mkSec 1
  have hs_chart : ∀ (k : Fin 2) (i : C.ι),
      (C.U i).ι ≫ mkSec k = (hU i).isoSpec.hom ≫ projSec Γ(Y, C.U i) k ≫ ιP i :=
    fun k i => Ycov.ι_glueMorphisms _ _ i
  have hs_π : ∀ k : Fin 2, mkSec k ≫ π = 𝟙 Y := fun k =>
    Ycov.hom_ext _ _ fun i => by
      change ((C.U i).ι ≫ mkSec k) ≫ π = (C.U i).ι ≫ 𝟙 Y
      rw [hs_chart k i, Category.assoc, Category.assoc, hι_π i]
      rw [← Category.assoc (projSec _ k), projSec_toSpec, Category.id_comp,
        ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
  have hs_ne : s₁ ≠ s₂ := by
    intro heq
    obtain ⟨y₀⟩ : Nonempty Y := inferInstance
    have htop : y₀ ∈ (⨆ i : C.ι, C.U i) := by rw [C.hcov]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp htop
    let u₀ : (C.U i).toScheme := ⟨y₀, hi⟩
    have h1 := congr_arg (fun m => m u₀) (hs_chart 0 i)
    have h2 := congr_arg (fun m => m u₀) (hs_chart 1 i)
    change s₁ y₀ = ιP i (projSec Γ(Y, C.U i) 0 ((hU i).isoSpec.hom u₀)) at h1
    change s₂ y₀ = ιP i (projSec Γ(Y, C.U i) 1 ((hU i).isoSpec.hom u₀)) at h2
    rw [heq, h2] at h1
    have := hι_open i
    have hinj := (ιP i).isOpenEmbedding.injective h1
    exact Set.disjoint_left.mp (projSec_disjoint Γ(Y, C.U i)) ⟨_, rfl⟩ ⟨_, hinj⟩
  -- Open complement `W = (range s₁ ∪ range s₂)ᶜ`
  have hpre_sec : ∀ (k : Fin 2) (i : C.ι),
      ιP i ⁻¹' Set.range (mkSec k) = Set.range (projSec Γ(Y, C.U i) k) := by
    intro k i
    ext x
    constructor
    · rintro ⟨y, hy⟩
      have hyi : y ∈ C.U i := by
        have h1 : π (ιP i x) = y := by
          rw [← hy]; exact congr_arg (fun m => m y) (hs_π k)
        rw [← h1]
        change (ιP i ≫ π) x ∈ C.U i
        rw [hι_π i]; exact ((hU i).isoSpec.inv (projLineToSpec _ x)).2
      let u : (C.U i).toScheme := ⟨y, hyi⟩
      refine ⟨(hU i).isoSpec.hom u, ?_⟩
      have := hι_open i
      apply (ιP i).isOpenEmbedding.injective
      have hc := congr_arg (fun m => m u) (hs_chart k i)
      exact hc.symm.trans hy
    · rintro ⟨q, rfl⟩
      let u : (C.U i).toScheme := (hU i).isoSpec.inv q
      refine ⟨u.1, ?_⟩
      have hc := congr_arg (fun m => m u) (hs_chart k i)
      change mkSec k u.1 = ιP i (projSec _ k (((hU i).isoSpec.inv ≫ (hU i).isoSpec.hom) q)) at hc
      rwa [Iso.inv_hom_id, scheme_id_apply] at hc
  have hpre_compl : ∀ i : C.ι,
      ιP i ⁻¹' (Set.range s₁ ∪ Set.range s₂)ᶜ =
        (Proj.basicOpen (polyTwoGrading Γ(Y, C.U i))
          (MvPolynomial.X 0 * MvPolynomial.X 1) : Set (projLine Γ(Y, C.U i))) := fun i => by
    rw [Set.preimage_compl, Set.preimage_union, hpre_sec 0 i, hpre_sec 1 i,
      compl_projSec_eq_punct]
  let W : P.Opens :=
    ⟨(Set.range s₁ ∪ Set.range s₂)ᶜ,
      isOpen_iff_forall_mem_open.mpr fun z hz => by
        obtain ⟨i, x, rfl⟩ := hι_surj z
        have hx : x ∈ Proj.basicOpen (polyTwoGrading Γ(Y, C.U i))
            (MvPolynomial.X 0 * MvPolynomial.X 1) :=
          (Set.ext_iff.mp (hpre_compl i) x).mp hz
        have := hι_open i
        refine ⟨ιP i '' (Proj.basicOpen (polyTwoGrading Γ(Y, C.U i))
          (MvPolynomial.X 0 * MvPolynomial.X 1) : Set (projLine Γ(Y, C.U i))), ?_,
          (ιP i).isOpenEmbedding.isOpenMap _
            (Proj.basicOpen _ _).2, ⟨x, hx, rfl⟩⟩
        rintro _ ⟨x', hx', rfl⟩
        exact (Set.ext_iff.mp (hpre_compl i) x').mpr hx'⟩
  -- Glue the isomorphism `e : X ≅ W.toScheme` over `Y`.
  let jPunct : ∀ i : C.ι, Spec (.of (LaurentPolynomial Γ(Y, C.U i))) ⟶ W.toScheme :=
    fun i => IsOpenImmersion.lift W.ι (projPunctι Γ(Y, C.U i) ≫ ιP i) (by
      rintro _ ⟨q, rfl⟩
      rw [Scheme.Opens.range_ι]
      have hq1 : projPunctι Γ(Y, C.U i) q ∈ (projPunctι Γ(Y, C.U i)).opensRange := ⟨q, rfl⟩
      rw [opensRange_projPunctι] at hq1
      exact (Set.ext_iff.mp (hpre_compl i) _).mpr hq1)
  have hjPunct_ι : ∀ i : C.ι, jPunct i ≫ W.ι = projPunctι Γ(Y, C.U i) ≫ ιP i :=
    fun i => IsOpenImmersion.lift_fac _ _ _
  have hjPunct_open : ∀ i : C.ι, IsOpenImmersion (jPunct i) := fun i => by
    have := hι_open i
    have : IsOpenImmersion (jPunct i ≫ W.ι) := by rw [hjPunct_ι i]; infer_instance
    exact IsOpenImmersion.of_comp (jPunct i) W.ι
  have hjPunct_tr : ∀ i j : C.ι,
      Spec.map (CommRingCat.ofHom (laurentTwistHom
        (oRes Y (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)) 1 1)) ≫ jPunct i =
      Spec.map (CommRingCat.ofHom (laurentTwistHom
        (oRes Y (inf_le_right : C.U i ⊓ C.U j ≤ C.U j)) (C.u i j) 1)) ≫ jPunct j := by
    intro i j
    rw [← cancel_mono W.ι, Category.assoc, Category.assoc, hjPunct_ι i, hjPunct_ι j,
      ← Category.assoc, ← projPunctι_projDiagMap, Category.assoc]
    rw [hι_glue i j, ← Category.assoc, projPunctι_projDiagMap, Category.assoc]
  let Xcov : X.OpenCover := mkOpenCover C.ι
    (fun i => (f ⁻¹ᵁ C.U i).toScheme) (fun i => (f ⁻¹ᵁ C.U i).ι) fun x => by
      have htop : f x ∈ (⨆ i : C.ι, C.U i) := by rw [C.hcov]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp htop
      exact ⟨i, ⟨x, hi⟩, rfl⟩
  let _ : ∀ i : C.ι, IsOpenImmersion (jPunct i) := hjPunct_open
  let Wcov : W.toScheme.OpenCover := mkOpenCover C.ι
    (fun i => Spec (.of (LaurentPolynomial Γ(Y, C.U i)))) jPunct fun w => by
      obtain ⟨i, x, hx⟩ := hι_surj w.1
      have hxw : x ∈ (projPunctι Γ(Y, C.U i)).opensRange := by
        rw [opensRange_projPunctι]
        refine (Set.ext_iff.mp (hpre_compl i) x).mp ?_
        change ιP i x ∈ (Set.range s₁ ∪ Set.range s₂)ᶜ
        rw [hx]; exact w.2
      obtain ⟨q, rfl⟩ := hxw
      refine ⟨i, q, W.ι.isOpenEmbedding.injective ?_⟩
      change (jPunct i ≫ W.ι) q = w.1
      rw [hjPunct_ι i]; exact hx
  -- Helper: pullback of `ψ i` along `f⁻¹(U i ⊓ U j) ↪ f⁻¹(U i)`
  have hXov : ∀ i j : C.ι, ∃ g : Spec (.of (LaurentPolynomial Γ(Y, C.U i ⊓ C.U j))) ≅
      pullback (f ⁻¹ᵁ C.U i).ι (f ⁻¹ᵁ C.U j).ι,
      g.hom ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (oRes Y (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)) 1 1)) ≫ (ψ i).inv ∧
      g.hom ≫ pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (oRes Y (inf_le_right : C.U i ⊓ C.U j ≤ C.U j)) (C.u i j) 1)) ≫ (ψ j).inv := by
    intro i j
    set m1 := Spec.map (CommRingCat.ofHom (laurentTwistHom
      (oRes Y (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)) 1 1)) ≫ (ψ i).inv
    set m2 := Spec.map (CommRingCat.ofHom (laurentTwistHom
      (oRes Y (inf_le_right : C.U i ⊓ C.U j ≤ C.U j)) (C.u i j) 1)) ≫ (ψ j).inv
    have : IsOpenImmersion (Spec.map (Y.presheaf.map
      (homOfLE (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)).op)) :=
      isOpenImmersion_specMap_res (hU i) (hUij i j) inf_le_left
    have hpbL := isPullback_specLaurent (oRes Y (inf_le_left : C.U i ⊓ C.U j ≤ C.U i))
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (laurentTwistHom (oRes Y (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)) 1 1))) :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpbL.flip
        (isOpenImmersion_specMap_res (hU i) (hUij i j) inf_le_left)
    have : IsOpenImmersion m1 := by dsimp only [m1]; infer_instance
    have hpb : IsPullback m1 m2 (f ⁻¹ᵁ C.U i).ι (f ⁻¹ᵁ C.U j).ι := by
      have hm12 : m1 ≫ (f ⁻¹ᵁ C.U i).ι = m2 ≫ (f ⁻¹ᵁ C.U j).ι := by
        dsimp only [m1, m2, oRes]; simpa only [Category.assoc] using hψ_tr i j
      refine isPullback_of_openImmersion m1 m2 _ _ hm12 ?_
      ext z
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨m2 q, (congr_arg (fun m => m q) hm12).symm⟩
      · rintro ⟨w, hw⟩
        have hzj : f z.1 ∈ C.U j := by
          have h1 : (f ⁻¹ᵁ C.U j).ι w = (f ⁻¹ᵁ C.U i).ι z := hw
          change f ((f ⁻¹ᵁ C.U i).ι z) ∈ C.U j
          rw [← h1]; exact w.2
        set q0 := (ψ i).hom z
        have hs : Spec.map (CommRingCat.ofHom LaurentPolynomial.C) q0 =
            Spec.map (Y.presheaf.map (homOfLE (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)).op)
              ((hUij i j).isoSpec.hom ⟨f z.1, z.2, hzj⟩) := by
          have h1 : Spec.map (CommRingCat.ofHom LaurentPolynomial.C) q0 =
              (hU i).isoSpec.hom ((f.resLE (C.U i) (f ⁻¹ᵁ C.U i) le_rfl) z) :=
            congr_arg (fun m => m z) (hψ_proj i)
          rw [h1]
          apply (hU i).isoSpec.inv.isOpenEmbedding.injective
          have h2 : (hU i).isoSpec.inv (Spec.map (Y.presheaf.map
              (homOfLE (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)).op)
              ((hUij i j).isoSpec.hom ⟨f z.1, z.2, hzj⟩)) =
              Y.homOfLE inf_le_left ((hUij i j).isoSpec.inv
                ((hUij i j).isoSpec.hom ⟨f z.1, z.2, hzj⟩)) :=
            (congr_arg (fun m => m ((hUij i j).isoSpec.hom ⟨f z.1, z.2, hzj⟩))
              (affineOpen_specMap_res (hU i) (hUij i j) inf_le_left)).symm
          have ha : (hU i).isoSpec.inv ((hU i).isoSpec.hom
              ((f.resLE (C.U i) (f ⁻¹ᵁ C.U i) le_rfl) z)) =
              (f.resLE (C.U i) (f ⁻¹ᵁ C.U i) le_rfl) z :=
            congr_arg (fun m : (C.U i).toScheme ⟶ (C.U i).toScheme => m _)
              (hU i).isoSpec.hom_inv_id
          have hb : (hUij i j).isoSpec.inv ((hUij i j).isoSpec.hom ⟨f z.1, z.2, hzj⟩) =
              ⟨f z.1, z.2, hzj⟩ :=
            congr_arg (fun m : (C.U i ⊓ C.U j).toScheme ⟶ (C.U i ⊓ C.U j).toScheme => m _)
              (hUij i j).isoSpec.hom_inv_id
          rw [ha, h2, hb]
          refine (C.U i).ι.isOpenEmbedding.injective ((resLE_val f le_rfl z).trans ?_)
          exact (homOfLE_val (inf_le_left : C.U i ⊓ C.U j ≤ C.U i) ⟨f z.1, z.2, hzj⟩).symm
        obtain ⟨t, ht1, _⟩ := Scheme.Pullback.exists_preimage_pullback q0 _ hs
        refine ⟨hpbL.isoPullback.inv t, ?_⟩
        dsimp only [m1, Scheme.Hom.comp_apply]
        have ht' : Spec.map (CommRingCat.ofHom (laurentTwistHom
            (oRes Y (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)) 1 1))
            (hpbL.isoPullback.inv t) = q0 := by
          rw [← ht1]; exact congr_arg (fun m => m t) hpbL.isoPullback_inv_fst
        change (ψ i).inv (Spec.map (CommRingCat.ofHom (laurentTwistHom _ 1 1))
          (hpbL.isoPullback.inv t)) = z
        rw [ht']; exact congr_arg
          (fun m : (f ⁻¹ᵁ C.U i).toScheme ⟶ (f ⁻¹ᵁ C.U i).toScheme => m z) (ψ i).hom_inv_id
    exact ⟨hpb.isoPullback, by simp, by simp⟩
  have hWov : ∀ i j : C.ι, ∃ g : Spec (.of (LaurentPolynomial Γ(Y, C.U i ⊓ C.U j))) ≅
      pullback (jPunct i) (jPunct j),
      g.hom ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (oRes Y (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)) 1 1)) ∧
      g.hom ≫ pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom (laurentTwistHom
          (oRes Y (inf_le_right : C.U i ⊓ C.U j ≤ C.U j)) (C.u i j) 1)) := by
    intro i j
    set n1 := Spec.map (CommRingCat.ofHom (laurentTwistHom
      (oRes Y (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)) 1 1))
    set n2 := Spec.map (CommRingCat.ofHom (laurentTwistHom
      (oRes Y (inf_le_right : C.U i ⊓ C.U j ≤ C.U j)) (C.u i j) 1))
    have : IsOpenImmersion (Spec.map (Y.presheaf.map
      (homOfLE (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)).op)) :=
      isOpenImmersion_specMap_res (hU i) (hUij i j) inf_le_left
    have hpbL := isPullback_specLaurent (oRes Y (inf_le_left : C.U i ⊓ C.U j ≤ C.U i))
    have : IsOpenImmersion n1 :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpbL.flip
        (isOpenImmersion_specMap_res (hU i) (hUij i j) inf_le_left)
    have := hjPunct_open i
    have := hjPunct_open j
    have hpb : IsPullback n1 n2 (jPunct i) (jPunct j) := by
      refine isPullback_of_openImmersion n1 n2 _ _ (hjPunct_tr i j) ?_
      ext q
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨n2 r, (congr_arg (fun m => m r) (hjPunct_tr i j)).symm⟩
      · rintro ⟨q', hq'⟩
        have hpi : π (W.ι (jPunct i q)) ∈ C.U i ⊓ C.U j := by
          have hi : π (W.ι (jPunct i q)) ∈ C.U i := by
            change ((jPunct i ≫ W.ι) ≫ π) q ∈ C.U i
            rw [hjPunct_ι i, Category.assoc, hι_π i]
            exact ((hU i).isoSpec.inv (projLineToSpec _ (projPunctι _ q))).2
          have hj : π (W.ι (jPunct i q)) ∈ C.U j := by
            rw [← hq']
            change ((jPunct j ≫ W.ι) ≫ π) q' ∈ C.U j
            rw [hjPunct_ι j, Category.assoc, hι_π j]
            exact ((hU j).isoSpec.inv (projLineToSpec _ (projPunctι _ q'))).2
          exact ⟨hi, hj⟩
        have hs : Spec.map (CommRingCat.ofHom LaurentPolynomial.C) q =
            Spec.map (Y.presheaf.map (homOfLE (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)).op)
              ((hUij i j).isoSpec.hom ⟨π (W.ι (jPunct i q)), hpi⟩) := by
          apply (hU i).isoSpec.inv.isOpenEmbedding.injective
          have h2 : (hU i).isoSpec.inv
              (Spec.map (Y.presheaf.map (homOfLE (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)).op)
                ((hUij i j).isoSpec.hom ⟨π (W.ι (jPunct i q)), hpi⟩)) =
              Y.homOfLE inf_le_left
                ((hUij i j).isoSpec.inv
                  ((hUij i j).isoSpec.hom ⟨π (W.ι (jPunct i q)), hpi⟩)) :=
            (congr_arg (fun m => m ((hUij i j).isoSpec.hom ⟨π (W.ι (jPunct i q)), hpi⟩))
              (affineOpen_specMap_res (hU i) (hUij i j) inf_le_left)).symm
          have hb : (hUij i j).isoSpec.inv
              ((hUij i j).isoSpec.hom ⟨π (W.ι (jPunct i q)), hpi⟩) =
              ⟨π (W.ι (jPunct i q)), hpi⟩ :=
            congr_arg (fun m : (C.U i ⊓ C.U j).toScheme ⟶ (C.U i ⊓ C.U j).toScheme => m _)
              (hUij i j).isoSpec.hom_inv_id
          rw [h2, hb]
          apply (C.U i).ι.isOpenEmbedding.injective
          refine Eq.trans ?_
            (homOfLE_val (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)
              ⟨π (W.ι (jPunct i q)), hpi⟩).symm
          change (Spec.map (CommRingCat.ofHom LaurentPolynomial.C) ≫
            (hU i).isoSpec.inv ≫ (C.U i).ι) q = π (W.ι (jPunct i q))
          rw [← projPunctι_toSpec, Category.assoc]
          change (projPunctι _ ≫ (projLineToSpec Γ(Y, C.U i) ≫ (hU i).isoSpec.inv ≫ (C.U i).ι)) q = ((jPunct i ≫ W.ι) ≫ π) q
          rw [hjPunct_ι i, Category.assoc, hι_π i]
        obtain ⟨t, ht1, _⟩ := Scheme.Pullback.exists_preimage_pullback q _ hs
        exact ⟨hpbL.isoPullback.inv t, by
          dsimp only [n1]; rw [← ht1]
          exact congr_arg (fun m => m t) hpbL.isoPullback_inv_fst⟩
    exact ⟨hpb.isoPullback, by simp, by simp⟩
  let toW : X ⟶ W.toScheme :=
    Xcov.glueMorphisms (fun i => (ψ i).hom ≫ jPunct i) fun i j => by
      change C.ι at i j
      obtain ⟨g, hg1, hg2⟩ := hXov i j
      apply (cancel_epi g.hom).mp
      have hL1 : g.hom ≫ pullback.fst (f ⁻¹ᵁ C.U i).ι (f ⁻¹ᵁ C.U j).ι ≫
            ((ψ i).hom ≫ jPunct i) =
          Spec.map (CommRingCat.ofHom (laurentTwistHom
            (oRes Y (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)) 1 1)) ≫ jPunct i := by
        rw [← Category.assoc, hg1, Category.assoc, Iso.inv_hom_id_assoc]
      have hR1 : g.hom ≫ pullback.snd (f ⁻¹ᵁ C.U i).ι (f ⁻¹ᵁ C.U j).ι ≫
            ((ψ j).hom ≫ jPunct j) =
          Spec.map (CommRingCat.ofHom (laurentTwistHom
            (oRes Y (inf_le_right : C.U i ⊓ C.U j ≤ C.U j)) (C.u i j) 1)) ≫ jPunct j := by
        rw [← Category.assoc, hg2, Category.assoc, Iso.inv_hom_id_assoc]
      exact hL1.trans ((hjPunct_tr i j).trans hR1.symm)
  let fromW : W.toScheme ⟶ X :=
    Wcov.glueMorphisms (fun i => (ψ i).inv ≫ (f ⁻¹ᵁ C.U i).ι) fun i j => by
      change C.ι at i j
      obtain ⟨g, hg1, hg2⟩ := hWov i j
      apply (cancel_epi g.hom).mp
      have hL1 : g.hom ≫ pullback.fst (jPunct i) (jPunct j) ≫
            ((ψ i).inv ≫ (f ⁻¹ᵁ C.U i).ι) =
          Spec.map (CommRingCat.ofHom (laurentTwistHom
            (oRes Y (inf_le_left : C.U i ⊓ C.U j ≤ C.U i)) 1 1)) ≫
            (ψ i).inv ≫ (f ⁻¹ᵁ C.U i).ι := by
        rw [← Category.assoc, hg1]
      have hR1 : g.hom ≫ pullback.snd (jPunct i) (jPunct j) ≫
            ((ψ j).inv ≫ (f ⁻¹ᵁ C.U j).ι) =
          Spec.map (CommRingCat.ofHom (laurentTwistHom
            (oRes Y (inf_le_right : C.U i ⊓ C.U j ≤ C.U j)) (C.u i j) 1)) ≫
            (ψ j).inv ≫ (f ⁻¹ᵁ C.U j).ι := by
        rw [← Category.assoc, hg2]
      exact hL1.trans ((hψ_tr i j).trans hR1.symm)
  have hto_from : toW ≫ fromW = 𝟙 X :=
    Xcov.hom_ext _ _ fun i => by
      change C.ι at i
      have hxg : (f ⁻¹ᵁ C.U i).ι ≫ toW = (ψ i).hom ≫ jPunct i := Xcov.ι_glueMorphisms _ _ i
      change ((f ⁻¹ᵁ C.U i).ι ≫ toW) ≫ fromW = (f ⁻¹ᵁ C.U i).ι ≫ 𝟙 X
      rw [hxg, Category.assoc]
      have hwg : jPunct i ≫ fromW = (ψ i).inv ≫ (f ⁻¹ᵁ C.U i).ι := Wcov.ι_glueMorphisms _ _ i
      rw [hwg, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      rw [Category.comp_id]
  have hfrom_to : fromW ≫ toW = 𝟙 W.toScheme :=
    Wcov.hom_ext _ _ fun i => by
      change C.ι at i
      have hwg : jPunct i ≫ fromW = (ψ i).inv ≫ (f ⁻¹ᵁ C.U i).ι := Wcov.ι_glueMorphisms _ _ i
      change (jPunct i ≫ fromW) ≫ toW = jPunct i ≫ 𝟙 W.toScheme
      rw [hwg, Category.assoc]
      have hxg : (f ⁻¹ᵁ C.U i).ι ≫ toW = (ψ i).hom ≫ jPunct i := Xcov.ι_glueMorphisms _ _ i
      rw [hxg, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [Category.comp_id]
  have hto_f : toW ≫ W.ι ≫ π = f :=
    Xcov.hom_ext _ _ fun i => by
      change C.ι at i
      have hxg : (f ⁻¹ᵁ C.U i).ι ≫ toW = (ψ i).hom ≫ jPunct i := Xcov.ι_glueMorphisms _ _ i
      change ((f ⁻¹ᵁ C.U i).ι ≫ toW) ≫ W.ι ≫ π = (f ⁻¹ᵁ C.U i).ι ≫ f
      rw [hxg, Category.assoc, ← Category.assoc (jPunct i), hjPunct_ι i,
        Category.assoc, hι_π i]
      rw [← Category.assoc (projPunctι _), projPunctι_toSpec, ← Category.assoc, hψ_proj i,
        Category.assoc, ← Category.assoc (hU i).isoSpec.hom, Iso.hom_inv_id, Category.id_comp,
        Scheme.Hom.resLE_comp_ι]
  refine ⟨E, P, π, s₁, s₂, W, ⟨toW, fromW, hto_from, hfrom_to⟩,
    cocycleBundle_isLocallyFree C, hProj, hs_π 0, hs_π 1, hs_ne, rfl, hto_f⟩

end MO254248

theorem OMA.solution : type_of% @OMA.S_mo_254248.main :=
  MO254248.solution_aux
