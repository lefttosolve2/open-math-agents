import OMAStatements.S_mo_467254
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MO467254Proof

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Polynomial
open OMA.S_mo_467254

/-! ### Section 1a: Jacobian smoothness & elliptic curve chart `A₂ = k[x, y]/(y² - x³ + x)` -/

lemma isStandardSmooth_quot_away {k : Type u} [Field k] {n : ℕ}
    (g : MvPolynomial (Fin n) k) (j : Fin n)
    (h : MvPolynomial (Fin n) k ⧸ Ideal.span {g})
    (hunit : IsUnit (algebraMap (MvPolynomial (Fin n) k ⧸ Ideal.span {g})
      (Localization.Away h) (Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.pderiv j g)))) :
    Algebra.IsStandardSmooth k (Localization.Away h) := by
  classical
  let Q := MvPolynomial (Fin n) k ⧸ Ideal.span {g}
  let S := Localization.Away h
  obtain ⟨h0, hh0⟩ := Ideal.Quotient.mk_surjective h
  let α : Fin (n + 1) → S :=
    Fin.snoc (fun i : Fin n =>
      algebraMap Q S (Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.X i)))
      (IsLocalization.Away.invSelf (S := S) h)
  let emb : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
    MvPolynomial.rename Fin.castSucc
  have haeval_emb : ∀ p : MvPolynomial (Fin n) k,
      MvPolynomial.aeval α (emb p) = algebraMap Q S (Ideal.Quotient.mk (Ideal.span {g}) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show emb (MvPolynomial.C c) = MvPolynomial.C c from MvPolynomial.rename_C _ c,
        MvPolynomial.aeval_C]
      rfl
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X p₁ i ih =>
      have h1 : emb (p₁ * MvPolynomial.X i) = emb p₁ * MvPolynomial.X i.castSucc := by
        simp [emb, map_mul]
      rw [h1, map_mul, ih, MvPolynomial.aeval_X]
      simp only [α, Fin.snoc_castSucc]
      rw [← map_mul (algebraMap Q S), ← map_mul (Ideal.Quotient.mk (Ideal.span {g}))]
  let rel : Fin 2 → MvPolynomial (Fin (n + 1)) k :=
    ![emb g, emb h0 * MvPolynomial.X (Fin.last n) - 1]
  have hgen_surj : Function.Surjective (MvPolynomial.aeval (R := k) α) := by
    intro s
    obtain ⟨qm, hs⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) s
    rcases qm with ⟨q, _, m, rfl⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨emb p * MvPolynomial.X (Fin.last n) ^ m, ?_⟩
    simp only [map_mul, map_pow, haeval_emb, MvPolynomial.aeval_X, α, Fin.snoc_last]
    have hinv : algebraMap Q S (h ^ m) * (IsLocalization.Away.invSelf (S := S) h) ^ m = 1 := by
      rw [map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
    have hs' : s * algebraMap Q S (h ^ m) =
        algebraMap Q S (Ideal.Quotient.mk (Ideal.span {g}) p) := by
      rw [← hs]; exact IsLocalization.mk'_spec S (Ideal.Quotient.mk (Ideal.span {g}) p)
        (⟨h ^ m, m, rfl⟩ : Submonoid.powers h)
    rw [← hs', mul_assoc, hinv, mul_one]
  let gen : Algebra.Generators k S (Fin (n + 1)) := Algebra.Generators.ofSurjective α hgen_surj
  have hker : Ideal.span (Set.range rel) = RingHom.ker (MvPolynomial.aeval α).toRingHom := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨r, rfl⟩
      fin_cases r
      · change MvPolynomial.aeval α (emb g) = 0
        rw [haeval_emb, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self g),
          map_zero]
      · change MvPolynomial.aeval α (emb h0 * MvPolynomial.X (Fin.last n) - 1) = 0
        rw [map_sub, map_mul, map_one, haeval_emb, hh0, MvPolynomial.aeval_X]
        simp only [α, Fin.snoc_last, IsLocalization.Away.mul_invSelf, sub_self]
    · intro P hP
      let J := Ideal.span (Set.range rel)
      have hrel0 : emb g ∈ J := Ideal.subset_span ⟨0, rfl⟩
      have hrel1 : emb h0 * MvPolynomial.X (Fin.last n) - 1 ∈ J := Ideal.subset_span ⟨1, rfl⟩
      let Rq := MvPolynomial (Fin (n + 1)) k ⧸ J
      let mkJ : MvPolynomial (Fin (n + 1)) k →+* Rq := Ideal.Quotient.mk J
      let φQ : Q →+* Rq := Ideal.Quotient.lift (Ideal.span {g}) (mkJ.comp emb.toRingHom)
        fun p hp => by
          rw [Ideal.mem_span_singleton] at hp; obtain ⟨t, rfl⟩ := hp
          change mkJ (emb (g * t)) = 0
          rw [map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hrel0, zero_mul]
      have hunit_h : IsUnit (φQ h) := by
        rw [← hh0]
        refine IsUnit.of_mul_eq_one (mkJ (MvPolynomial.X (Fin.last n))) ?_
        change mkJ (emb h0) * mkJ (MvPolynomial.X (Fin.last n)) = 1
        rw [← map_mul, ← sub_eq_zero, ← map_one mkJ, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hrel1
      let _ : Algebra Q Rq := RingHom.toAlgebra φQ
      let φS : S →+* Rq := IsLocalization.Away.lift (S := S) h hunit_h
      have hφS_inv : φS (IsLocalization.Away.invSelf (S := S) h) =
          mkJ (MvPolynomial.X (Fin.last n)) := by
        apply hunit_h.mul_left_cancel
        have h1 : φQ h * φS (IsLocalization.Away.invSelf (S := S) h) = 1 := by
          have : φQ h = φS (algebraMap Q S h) := (IsLocalization.Away.lift_eq h hunit_h h).symm
          rw [this, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
        have h2 : φQ h * mkJ (MvPolynomial.X (Fin.last n)) = 1 := by
          rw [← hh0]; change mkJ (emb h0) * mkJ (MvPolynomial.X (Fin.last n)) = 1
          rw [← map_mul, ← sub_eq_zero, ← map_one mkJ, ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hrel1
        exact h1.trans h2.symm
      have hcomp : ∀ F : MvPolynomial (Fin (n + 1)) k, φS (MvPolynomial.aeval α F) = mkJ F := by
        intro F
        induction F using MvPolynomial.induction_on with
        | C c =>
          rw [MvPolynomial.aeval_C]
          change φS (algebraMap Q S (Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.C c))) =
            mkJ (MvPolynomial.C c)
          rw [IsLocalization.Away.lift_eq]
          change mkJ (emb (MvPolynomial.C c)) = mkJ (MvPolynomial.C c)
          rw [show emb (MvPolynomial.C c) = MvPolynomial.C c from MvPolynomial.rename_C _ c]
        | add F₁ F₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
        | mul_X F₁ l ih =>
          simp only [map_mul, ih, MvPolynomial.aeval_X]; congr 1
          refine Fin.lastCases ?_ (fun i => ?_) l
          · simp only [α, Fin.snoc_last, hφS_inv]
          · simp only [α, Fin.snoc_castSucc]
            rw [IsLocalization.Away.lift_eq]
            change mkJ (emb (MvPolynomial.X i)) = mkJ (MvPolynomial.X i.castSucc)
            simp [emb]
      have hmk0 : mkJ P = 0 := by
        rw [← hcomp P, show MvPolynomial.aeval α P = 0 from hP, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
  let pres : Algebra.Presentation k S (Fin (n + 1)) (Fin 2) :=
    { gen with relation := rel, span_range_relation_eq_ker := hker }
  let mapIdx : Fin 2 → Fin (n + 1) := ![j.castSucc, Fin.last n]
  have hmap_inj : Function.Injective mapIdx := by
    intro a b hab; fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab (Fin.castSucc_lt_last j).ne
    · exact absurd hab.symm (Fin.castSucc_lt_last j).ne
    · rfl
  let pre : Algebra.PreSubmersivePresentation k S (Fin (n + 1)) (Fin 2) :=
    { pres with map := mapIdx, map_inj := hmap_inj }
  have hpderiv_emb_last : ∀ p : MvPolynomial (Fin n) k,
      MvPolynomial.pderiv (Fin.last n) (emb p) = 0 := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp [emb]
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X p₁ i ih =>
      simp only [emb, map_mul, MvPolynomial.rename_X, Derivation.leibniz, ih, smul_zero, zero_add,
        MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne, smul_zero]
  have hpderiv_emb_cast : ∀ (i : Fin n) (p : MvPolynomial (Fin n) k),
      MvPolynomial.pderiv i.castSucc (emb p) = emb (MvPolynomial.pderiv i p) := fun i p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp [emb]
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X p₁ l ih =>
      simp only [emb, map_mul, MvPolynomial.rename_X, Derivation.leibniz, ih, MvPolynomial.pderiv_X]
      by_cases hil : l = i
      · subst hil; simp
      · have hne : l.castSucc ≠ i.castSucc := fun hc => hil (Fin.castSucc_inj.mp hc)
        simp [Pi.single_eq_of_ne hil, Pi.single_eq_of_ne hne]
  have hjac_unit : IsUnit pre.jacobian := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_fin_two]
    simp only [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
    change IsUnit ((MvPolynomial.aeval α)
      (MvPolynomial.pderiv j.castSucc (emb g) *
        MvPolynomial.pderiv (Fin.last n) (emb h0 * MvPolynomial.X (Fin.last n) - 1) -
       MvPolynomial.pderiv j.castSucc (emb h0 * MvPolynomial.X (Fin.last n) - 1) *
        MvPolynomial.pderiv (Fin.last n) (emb g)))
    have h11 : MvPolynomial.pderiv (Fin.last n) (emb h0 * MvPolynomial.X (Fin.last n) - 1) =
        emb h0 := by simp [Derivation.leibniz, hpderiv_emb_last h0]
    rw [hpderiv_emb_last g, mul_zero, sub_zero, hpderiv_emb_cast j g, h11, map_mul,
      haeval_emb, haeval_emb, hh0]
    exact hunit.mul (IsLocalization.Away.algebraMap_isUnit (S := S) h)
  exact ({ pre with jacobian_isUnit := hjac_unit } :
    Algebra.SubmersivePresentation k S (Fin (n + 1)) (Fin 2)).isStandardSmooth

lemma smooth_spec_quot_of_jacobian {k : Type u} [Field k] {n : ℕ}
    (g : MvPolynomial (Fin n) k)
    (hcov : Ideal.span (Set.range fun j : Fin n =>
      Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.pderiv j g)) = ⊤) :
    Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial (Fin n) k ⧸ Ideal.span {g})))) := by
  let Q := MvPolynomial (Fin n) k ⧸ Ideal.span {g}
  let π : Spec (CommRingCat.of Q) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k Q))
  have hex : ∀ p : PrimeSpectrum Q, ∃ j : Fin n,
      Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.pderiv j g) ∉ p.asIdeal := fun p => by
    by_contra hall; push Not at hall
    have hle : Ideal.span (Set.range fun j : Fin n =>
        Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.pderiv j g)) ≤ p.asIdeal := by
      rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hall j
    rw [hcov] at hle; exact p.isPrime.ne_top (top_le_iff.mp hle)
  let hj : PrimeSpectrum Q → Q := fun p =>
    Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.pderiv (Classical.choose (hex p)) g)
  let fcov : ∀ p : PrimeSpectrum Q,
      Spec (CommRingCat.of (Localization.Away (hj p))) ⟶ Spec (CommRingCat.of Q) :=
    fun p => Spec.map (CommRingCat.ofHom (algebraMap Q (Localization.Away (hj p))))
  have _ : ∀ p : PrimeSpectrum Q, IsOpenImmersion (fcov p) := fun p =>
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization (hj p)
  have hsup : (⨆ p : PrimeSpectrum Q, (fcov p).opensRange) = ⊤ := eq_top_iff.mpr fun p _ =>
    Opens.mem_iSup.mpr ⟨p, by
      have hjp : (p : PrimeSpectrum Q) ∈
          (PrimeSpectrum.basicOpen (hj p) : Set (PrimeSpectrum Q)) := Classical.choose_spec (hex p)
      rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away (hj p)) (hj p)] at hjp
      exact hjp⟩
  have _ : LocallyOfFinitePresentation π := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton g))
  change Smooth π
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff]
  intro p _
  obtain ⟨q, hq⟩ := Opens.mem_iSup.mp (hsup.ge (show p ∈ (⊤ : (Spec (.of Q)).Opens) from trivial))
  obtain ⟨y, rfl⟩ := hq
  have hsm : Smooth (fcov q ≫ π) := by
    dsimp only [fcov, π]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (algebraMap Q (Localization.Away (hj q))).comp (algebraMap k Q) =
        algebraMap k (Localization.Away (hj q)) from rfl,
      HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth.{u})]
    have _ : Algebra.IsStandardSmooth k (Localization.Away (hj q)) :=
      isStandardSmooth_quot_away g (Classical.choose (hex q)) (hj q)
        (IsLocalization.Away.algebraMap_isUnit (hj q))
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have hpre : fcov q ⁻¹ᵁ π.smoothLocus = ⊤ := by
    rw [Scheme.Hom.preimage_smoothLocus_eq,
      Scheme.Hom.smoothLocus_eq_top_iff.mpr hsm]
  change y ∈ fcov q ⁻¹ᵁ π.smoothLocus
  rw [hpre]; trivial

lemma smooth_spec_of_algEquiv {k A : Type u} [Field k] [CommRing A] [Algebra k A] {n : ℕ}
    (g : MvPolynomial (Fin n) k)
    (hcov : Ideal.span (Set.range fun j : Fin n =>
      Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.pderiv j g)) = ⊤)
    (e : A ≃ₐ[k] MvPolynomial (Fin n) k ⧸ Ideal.span {g}) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  let eIso : Spec (CommRingCat.of (MvPolynomial (Fin n) k ⧸ Ideal.span {g})) ≅
      Spec (CommRingCat.of A) :=
    Scheme.Spec.mapIso (e.toRingEquiv.toCommRingCatIso).op
  have hfac : Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      eIso.inv ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k (MvPolynomial (Fin n) k ⧸ Ideal.span {g}))) := by
    rw [Iso.eq_inv_comp]
    have heinv : eIso.hom = Spec.map (CommRingCat.ofHom e.toRingHom) := rfl
    rw [heinv, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext c; exact e.commutes c
  rw [hfac]
  have _ : Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial (Fin n) k ⧸ Ideal.span {g})))) :=
    smooth_spec_quot_of_jacobian g hcov
  infer_instance

/-! #### Chart `A₂ k = k[x, y]/(y² - x³ + x)` -/

noncomputable def g₂Poly (k : Type u) [Field k] : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0

abbrev A₂ (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span {g₂Poly k}

noncomputable instance instCommRingA₂ (k : Type u) [Field k] : CommRing (A₂ k) :=
  Ideal.Quotient.commRing (Ideal.span {g₂Poly k})

noncomputable instance instAlgebraA₂ (k : Type u) [Field k] : Algebra k (A₂ k) :=
  Ideal.Quotient.algebra k

noncomputable def xA₂ (k : Type u) [Field k] : A₂ k :=
  Ideal.Quotient.mk (Ideal.span {g₂Poly k}) (MvPolynomial.X 0)

noncomputable def yA₂ (k : Type u) [Field k] : A₂ k :=
  Ideal.Quotient.mk (Ideal.span {g₂Poly k}) (MvPolynomial.X 1)

lemma yA₂_sq (k : Type u) [Field k] : (yA₂ k) ^ 2 = (xA₂ k) ^ 3 - xA₂ k := by
  rw [← sub_eq_zero]
  have heq : (yA₂ k) ^ 2 - ((xA₂ k) ^ 3 - xA₂ k) =
      Ideal.Quotient.mk (Ideal.span {g₂Poly k}) (g₂Poly k) := by
    let mk := Ideal.Quotient.mk (Ideal.span {g₂Poly k})
    change mk (MvPolynomial.X 1) ^ 2 - (mk (MvPolynomial.X 0) ^ 3 - mk (MvPolynomial.X 0)) =
      mk (g₂Poly k)
    rw [← map_pow, ← map_pow, ← map_sub, ← map_sub]; congr 1; unfold g₂Poly; ring
  rw [heq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

noncomputable def quadPoly (k : Type u) [Field k] : Polynomial (Polynomial k) :=
  Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 - Polynomial.X)

lemma quadPoly_monic (k : Type u) [Field k] : (quadPoly k).Monic :=
  Polynomial.monic_X_pow_sub_C _ two_ne_zero

lemma quadPoly_natDegree (k : Type u) [Field k] : (quadPoly k).natDegree = 2 :=
  Polynomial.natDegree_X_pow_sub_C

noncomputable def A₂ToAdjoinRoot (k : Type u) [Field k] :
    A₂ k ≃ₐ[k] AdjoinRoot (quadPoly k) := by
  let toAR : MvPolynomial (Fin 2) k →ₐ[k] AdjoinRoot (quadPoly k) :=
    MvPolynomial.aeval ![AdjoinRoot.of (quadPoly k) Polynomial.X, AdjoinRoot.root (quadPoly k)]
  have htoAR_g : toAR (g₂Poly k) = 0 := by
    simp only [toAR, g₂Poly, map_add, map_sub, map_pow, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hr : AdjoinRoot.root (quadPoly k) ^ 2 -
        AdjoinRoot.of (quadPoly k) (Polynomial.X ^ 3 - Polynomial.X) = 0 := by
      have h0 := AdjoinRoot.eval₂_root (quadPoly k)
      rwa [quadPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
    rw [sub_eq_zero.mp hr, map_sub, map_pow]; ring
  let φ : A₂ k →ₐ[k] AdjoinRoot (quadPoly k) :=
    Ideal.Quotient.liftₐ (Ideal.span {g₂Poly k}) toAR fun p hp => by
      rw [Ideal.mem_span_singleton] at hp; obtain ⟨t, rfl⟩ := hp
      rw [map_mul, htoAR_g, zero_mul]
  let ψ0 : Polynomial k →+* A₂ k := (Polynomial.aeval (xA₂ k)).toRingHom
  let ψ : AdjoinRoot (quadPoly k) →+* A₂ k :=
    AdjoinRoot.lift ψ0 (yA₂ k) (by
      rw [quadPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change yA₂ k ^ 2 - Polynomial.aeval (xA₂ k) (Polynomial.X ^ 3 - Polynomial.X) = 0
      simp [yA₂_sq])
  have hleft : Function.LeftInverse ψ φ := fun z => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h1 : φ (Ideal.Quotient.mk (Ideal.span {g₂Poly k}) (MvPolynomial.C c)) =
          AdjoinRoot.of (quadPoly k) (Polynomial.C c) := by
        change toAR (MvPolynomial.C c) = _; rw [MvPolynomial.aeval_C]; rfl
      rw [h1, AdjoinRoot.lift_of]; change Polynomial.aeval (xA₂ k) (Polynomial.C c) = _
      rw [Polynomial.aeval_C]; rfl
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X p₁ i ih =>
      simp only [map_mul, ih]; congr 1
      fin_cases i
      · change ψ (toAR (MvPolynomial.X 0)) = xA₂ k
        have h0 : toAR (MvPolynomial.X 0) = AdjoinRoot.of (quadPoly k) Polynomial.X :=
          MvPolynomial.aeval_X _ 0
        rw [h0, AdjoinRoot.lift_of]; exact Polynomial.aeval_X (xA₂ k)
      · change ψ (toAR (MvPolynomial.X 1)) = yA₂ k
        simp only [toAR, MvPolynomial.aeval_X, Matrix.cons_val_one]
        exact AdjoinRoot.lift_root _
  have hright : Function.RightInverse ψ φ := fun w => by
    induction w using AdjoinRoot.induction_on with
    | ih P =>
      rw [AdjoinRoot.lift_mk]
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ ih₁ ih₂ => simp only [Polynomial.eval₂_add, map_add, ih₁, ih₂]
      | monomial m q =>
        simp only [Polynomial.eval₂_monomial, map_mul, map_pow]
        have hq : φ (ψ0 q) = AdjoinRoot.of (quadPoly k) q := by
          change φ (Polynomial.aeval (xA₂ k) q) = _
          induction q using Polynomial.induction_on' with
          | add q₁ q₂ h1 h2 => simp only [map_add, h1, h2]
          | monomial d c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
              Polynomial.aeval_X, map_mul, map_pow, AlgHom.commutes]
            have hx : φ (xA₂ k) = AdjoinRoot.of (quadPoly k) Polynomial.X := by
              change toAR (MvPolynomial.X 0) = _; simp [toAR]
            rw [hx, map_mul, map_pow]; rfl
        have hy : φ (yA₂ k) = AdjoinRoot.root (quadPoly k) := by
          change toAR (MvPolynomial.X 1) = _; simp [toAR]
        rw [hq, hy, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  exact AlgEquiv.ofBijective φ ⟨hleft.injective, hright.surjective⟩

noncomputable def A₂Decomp (k : Type u) [Field k] : A₂ k ≃ₗ[k] Polynomial k × Polynomial k := by
  let pb := AdjoinRoot.powerBasis' (quadPoly_monic k)
  have hdeg : pb.dim = 2 := by simp [pb, AdjoinRoot.powerBasis'_dim, quadPoly_natDegree]
  let φ := A₂ToAdjoinRoot k
  have haev : ∀ a : Polynomial k, φ (Polynomial.aeval (xA₂ k) a) =
      AdjoinRoot.of (quadPoly k) a := fun a => by
    induction a using Polynomial.induction_on' with
    | add q₁ q₂ h1 h2 => simp only [map_add, h1, h2]
    | monomial d c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, AlgEquiv.commutes]
      have hx : φ (xA₂ k) = AdjoinRoot.of (quadPoly k) Polynomial.X := by
        change (MvPolynomial.aeval ![AdjoinRoot.of (quadPoly k) Polynomial.X,
          AdjoinRoot.root (quadPoly k)]) (MvPolynomial.X 0) = _; simp
      rw [hx, map_mul, map_pow]; rfl
  have hy : φ (yA₂ k) = AdjoinRoot.root (quadPoly k) := by
    change (MvPolynomial.aeval ![AdjoinRoot.of (quadPoly k) Polynomial.X,
      AdjoinRoot.root (quadPoly k)]) (MvPolynomial.X 1) = _; simp
  have hsum2 : ∀ (d : ℕ) (_ : d = 2) (fn : Fin d → AdjoinRoot (quadPoly k)),
      (∑ i : Fin d, fn i) = fn ⟨0, by omega⟩ + fn ⟨1, by omega⟩ := by
    rintro _ rfl fn; exact Fin.sum_univ_two fn
  let mkPair : Polynomial k × Polynomial k →ₗ[k] A₂ k :=
    { toFun := fun ab => Polynomial.aeval (xA₂ k) ab.1 + Polynomial.aeval (xA₂ k) ab.2 * yA₂ k
      map_add' := fun u v => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun c u => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add,
          smul_mul_assoc] }
  refine (LinearEquiv.ofBijective mkPair ⟨?_, ?_⟩).symm
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have hφ := congr_arg φ heq
    dsimp [mkPair] at hφ
    simp only [map_add, map_mul, haev, hy] at hφ
    have h0 : (∑ i : Fin pb.dim,
        (if i.1 = 0 then a₁ - a₂ else b₁ - b₂) • pb.basis i) = 0 := by
      rw [hsum2 pb.dim hdeg]
      have hb0 : pb.basis ⟨0, by omega⟩ = 1 := by rw [pb.basis_eq_pow, pow_zero]
      have hb1 : pb.basis ⟨1, by omega⟩ = AdjoinRoot.root (quadPoly k) := by
        rw [pb.basis_eq_pow, pow_one]; exact AdjoinRoot.powerBasis'_gen (quadPoly_monic k)
      simp only [↓reduceIte, one_ne_zero, hb0, hb1, Algebra.smul_def, mul_one]
      change AdjoinRoot.of (quadPoly k) (a₁ - a₂) +
        AdjoinRoot.of (quadPoly k) (b₁ - b₂) * AdjoinRoot.root (quadPoly k) = 0
      rw [map_sub, map_sub]; linear_combination hφ
    have hli := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent _ h0
    exact Prod.ext (sub_eq_zero.mp (by simpa using hli ⟨0, by omega⟩))
      (sub_eq_zero.mp (by simpa using hli ⟨1, by omega⟩))
  · intro z
    let fn := pb.basis.repr (φ z)
    refine ⟨(fn ⟨0, by omega⟩, fn ⟨1, by omega⟩), φ.injective ?_⟩
    dsimp [mkPair]
    simp only [map_add, map_mul, haev, hy]
    rw [← pb.basis.sum_repr (φ z), hsum2 pb.dim hdeg]
    simp [fn, pb.basis_eq_pow, pb, AdjoinRoot.powerBasis'_gen, Algebra.smul_def]

lemma A₂_mk_eq (k : Type u) [Field k] (a b : Polynomial k) :
    (A₂Decomp k).symm (a, b) =
      Polynomial.aeval (xA₂ k) a + Polynomial.aeval (xA₂ k) b * yA₂ k := rfl

lemma A₂_mk_mul (k : Type u) [Field k] (a₁ b₁ a₂ b₂ : Polynomial k) :
    (A₂Decomp k).symm (a₁, b₁) * (A₂Decomp k).symm (a₂, b₂) =
      (A₂Decomp k).symm (a₁ * a₂ + b₁ * b₂ * (Polynomial.X ^ 3 - Polynomial.X),
        a₁ * b₂ + a₂ * b₁) := by
  simp only [A₂_mk_eq, map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X]
  linear_combination (Polynomial.aeval (xA₂ k) b₁ * Polynomial.aeval (xA₂ k) b₂) * yA₂_sq k

lemma A₂_ext {k : Type u} [Field k] {a₁ b₁ a₂ b₂ : Polynomial k}
    (h : (A₂Decomp k).symm (a₁, b₁) = (A₂Decomp k).symm (a₂, b₂)) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  Prod.mk.inj ((A₂Decomp k).symm.injective h)

lemma cubic_poly_ne_zero (k : Type u) [Field k] :
    (Polynomial.X ^ 3 - Polynomial.X : Polynomial k) ≠ 0 := fun h0 => by
  have hc := congr_arg (fun p : Polynomial k => p.coeff 3) h0
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X] at hc

lemma cubic_poly_natDegree (k : Type u) [Field k] :
    (Polynomial.X ^ 3 - Polynomial.X : Polynomial k).natDegree = 3 := by
  compute_degree!

lemma cubic_ne_sq {k : Type u} [Field k] (a b : Polynomial k) (hb : b ≠ 0) :
    a ^ 2 ≠ b ^ 2 * (Polynomial.X ^ 3 - Polynomial.X) := fun heq => by
  have hrhs_ne : b ^ 2 * (Polynomial.X ^ 3 - Polynomial.X) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hb) (cubic_poly_ne_zero k)
  have ha : a ≠ 0 := fun ha0 => hrhs_ne (by rw [← heq, ha0, zero_pow two_ne_zero])
  have hd := congr_arg Polynomial.natDegree heq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul (pow_ne_zero 2 hb) (cubic_poly_ne_zero k),
    Polynomial.natDegree_pow, cubic_poly_natDegree k] at hd
  omega

lemma cubic_bezout (k : Type u) [Field k] [CharZero k] :
    Polynomial.C (1 / 2 : k) * (2 - 3 * Polynomial.X ^ 2) * (1 - 3 * Polynomial.X ^ 2) +
      Polynomial.C (-9 / 2 : k) * Polynomial.X * (Polynomial.X ^ 3 - Polynomial.X) = 1 := by
  have h1 : (2 - 3 * Polynomial.X ^ 2 : Polynomial k) * (1 - 3 * Polynomial.X ^ 2) -
      9 * Polynomial.X * (Polynomial.X ^ 3 - Polynomial.X) = 2 := by ring
  have h2 : Polynomial.C (1 / 2 : k) * (2 : Polynomial k) = 1 := by
    rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
  have h3 : Polynomial.C (-9 / 2 : k) = -(Polynomial.C (1 / 2 : k) * (9 : Polynomial k)) := by
    rw [← Polynomial.C_ofNat, ← map_mul, ← map_neg]; congr 1; norm_num
  rw [h3]
  calc Polynomial.C (1 / 2 : k) * (2 - 3 * Polynomial.X ^ 2) * (1 - 3 * Polynomial.X ^ 2) +
        -(Polynomial.C (1 / 2 : k) * 9) * Polynomial.X * (Polynomial.X ^ 3 - Polynomial.X)
      = Polynomial.C (1 / 2 : k) *
        ((2 - 3 * Polynomial.X ^ 2) * (1 - 3 * Polynomial.X ^ 2) -
          9 * Polynomial.X * (Polynomial.X ^ 3 - Polynomial.X)) := by ring
    _ = 1 := by rw [h1, h2]

/-- `X³ - X` is squarefree in `k[X]` (`char k = 0`): if `q² ∣ p² (X³ - X)`, then `q ∣ p`. -/
lemma dvd_of_sq_dvd_sq_mul_cubic {k : Type u} [Field k] [CharZero k]
    {p q : Polynomial k} (hdvd : q ^ 2 ∣ p ^ 2 * (Polynomial.X ^ 3 - Polynomial.X)) :
    q ∣ p := by
  classical
  by_cases hq0 : q = 0
  · subst hq0; rw [zero_pow two_ne_zero, zero_dvd_iff] at hdvd
    exact ⟨0, by rw [zero_mul, sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hdvd).resolve_right (cubic_poly_ne_zero k))]⟩
  let g := EuclideanDomain.gcd p q
  have hg_ne : g ≠ 0 := fun hg => hq0 (zero_dvd_iff.mp (hg ▸ EuclideanDomain.gcd_dvd_right p q))
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p q
  have hcop : IsCoprime p₁ q₁ := by
    refine EuclideanDomain.isCoprime_of_dvd
      (fun ⟨_, hq10⟩ => hq0 (by rw [hq₁, hq10, mul_zero])) fun u hnu _ hup huq => hnu ?_
    obtain ⟨v, hv⟩ := EuclideanDomain.dvd_gcd (hp₁ ▸ mul_dvd_mul_left g hup)
      (hq₁ ▸ mul_dvd_mul_left g huq)
    exact IsUnit.of_mul_eq_one v (mul_left_cancel₀ hg_ne
      (calc g * (u * v) = g * u * v := by ring
        _ = g := hv.symm
        _ = g * 1 := (mul_one g).symm))
  have hq₁_sq : q₁ ^ 2 ∣ Polynomial.X ^ 3 - Polynomial.X := by
    refine (hcop.pow (n := 2) (m := 2)).symm.dvd_of_dvd_mul_left ?_
    obtain ⟨c, hc⟩ := hdvd
    exact ⟨c, mul_left_cancel₀ (pow_ne_zero 2 hg_ne) (by
      calc g ^ 2 * (p₁ ^ 2 * (Polynomial.X ^ 3 - Polynomial.X))
          = p ^ 2 * (Polynomial.X ^ 3 - Polynomial.X) := by rw [hp₁]; ring
        _ = q ^ 2 * c := hc
        _ = g ^ 2 * (q₁ ^ 2 * c) := by rw [hq₁]; ring)⟩
  have hq₁_unit : IsUnit q₁ := by
    by_contra hnu
    obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu
      (fun h0 => hq0 (by rw [hq₁, h0, mul_zero]))
    obtain ⟨s, hs⟩ := (pow_dvd_pow_of_dvd hπ_dvd 2).trans hq₁_sq
    have hπ_cub : π ∣ Polynomial.X ^ 3 - Polynomial.X := ⟨π * s, by rw [hs]; ring⟩
    have hderiv := congr_arg Polynomial.derivative hs
    have hd_lhs : Polynomial.derivative (π ^ 2 * s) =
        π * (2 * Polynomial.derivative π * s + π * Polynomial.derivative s) := by
      rw [sq, Polynomial.derivative_mul, Polynomial.derivative_mul]; ring
    have hd_rhs : Polynomial.derivative (Polynomial.X ^ 3 - Polynomial.X : Polynomial k) =
        3 * Polynomial.X ^ 2 - 1 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      simp [Polynomial.C_ofNat]
    have hπ_der : π ∣ 1 - 3 * Polynomial.X ^ 2 :=
      ⟨-(2 * Polynomial.derivative π * s + π * Polynomial.derivative s), by
        rw [hd_lhs, hd_rhs] at hderiv; linear_combination -hderiv⟩
    have hπ_one : π ∣ (1 : Polynomial k) := by
      rw [← cubic_bezout k]
      exact dvd_add (dvd_mul_of_dvd_right hπ_der _) (dvd_mul_of_dvd_right hπ_cub _)
    exact hπ_irr.not_isUnit (isUnit_of_dvd_one hπ_one)
  obtain ⟨u, hu⟩ := hq₁_unit
  refine ⟨p₁ * ↑u⁻¹, ?_⟩
  calc p = g * p₁ := hp₁
    _ = g * ((u : Polynomial k) * ↑u⁻¹) * p₁ := by rw [u.mul_inv, mul_one]
    _ = (g * q₁) * (p₁ * ↑u⁻¹) := by rw [← hu]; ring
    _ = q * (p₁ * ↑u⁻¹) := by rw [← hq₁]

instance instIsDomainA₂ (k : Type u) [Field k] : IsDomain (A₂ k) := by
  have _ : Nontrivial (A₂ k) := ⟨⟨0, 1, fun h => zero_ne_one
    (A₂_ext (k := k) (a₁ := 0) (b₁ := 0) (a₂ := 1) (b₂ := 0) (by simpa [A₂_mk_eq] using h)).1⟩⟩
  have _ : NoZeroDivisors (A₂ k) := ⟨fun {z₁ z₂} hz => by
  obtain ⟨⟨a₁, b₁⟩, rfl⟩ := (A₂Decomp k).symm.surjective z₁
  obtain ⟨⟨a₂, b₂⟩, rfl⟩ := (A₂Decomp k).symm.surjective z₂
  rw [A₂_mk_mul] at hz
  have hz' : (A₂Decomp k).symm (a₁ * a₂ + b₁ * b₂ * (Polynomial.X ^ 3 - Polynomial.X),
      a₁ * b₂ + a₂ * b₁) = (A₂Decomp k).symm (0, 0) := by
    rw [hz]; exact (map_zero (A₂Decomp k).symm).symm
  obtain ⟨he0, he1⟩ := A₂_ext hz'
  by_cases hb₁ : b₁ = 0
  · subst hb₁; simp only [zero_mul, mul_zero, add_zero] at he0 he1
    rcases mul_eq_zero.mp he0 with rfl | rfl
    · left; simp [A₂_mk_eq]
    · rcases mul_eq_zero.mp he1 with rfl | rfl
      · left; simp [A₂_mk_eq]
      · right; simp [A₂_mk_eq]
  · by_cases hb₂ : b₂ = 0
    · subst hb₂; simp only [mul_zero, zero_mul, add_zero, zero_add] at he0 he1
      rcases mul_eq_zero.mp he0 with rfl | rfl
      · rcases mul_eq_zero.mp he1 with rfl | rfl
        · right; simp [A₂_mk_eq]
        · exact (hb₁ rfl).elim
      · right; simp [A₂_mk_eq]
    · exfalso
      refine cubic_ne_sq (a₁ * b₂) (b₁ * b₂) (mul_ne_zero hb₁ hb₂) ?_
      have h1 : a₁ * b₂ = -(a₂ * b₁) := eq_neg_of_add_eq_zero_left he1
      have h2 : -(a₁ * a₂) = b₁ * b₂ * (Polynomial.X ^ 3 - Polynomial.X) := by
        linear_combination -he0
      calc (a₁ * b₂) ^ 2 = (a₁ * b₂) * (-(a₂ * b₁)) := by rw [sq, h1]
        _ = -(a₁ * a₂) * (b₁ * b₂) := by ring
        _ = (b₁ * b₂) ^ 2 * (Polynomial.X ^ 3 - Polynomial.X) := by rw [h2]; ring⟩
  exact NoZeroDivisors.to_isDomain (A₂ k)

lemma xA₂_ne_zero (k : Type u) [Field k] : xA₂ k ≠ 0 := fun h =>
  Polynomial.X_ne_zero (A₂_ext (k := k) (a₁ := Polynomial.X) (b₁ := 0) (a₂ := 0) (b₂ := 0)
    (by simpa [A₂_mk_eq] using h)).1

lemma yA₂_ne_zero (k : Type u) [Field k] : yA₂ k ≠ 0 := fun h =>
  one_ne_zero (A₂_ext (k := k) (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 0)
    (by simpa [A₂_mk_eq] using h)).2

noncomputable def conjA₂ (k : Type u) [Field k] : A₂ k ≃ₐ[k] A₂ k := by
  let f : A₂ k →ₐ[k] A₂ k := Ideal.Quotient.liftₐ (Ideal.span {g₂Poly k})
    (MvPolynomial.aeval ![xA₂ k, -yA₂ k]) fun p hp => by
      rw [Ideal.mem_span_singleton] at hp; obtain ⟨t, rfl⟩ := hp
      rw [map_mul, show (MvPolynomial.aeval ![xA₂ k, -yA₂ k]) (g₂Poly k) = 0 by
        let φ : MvPolynomial (Fin 2) k →+* A₂ k :=
          (MvPolynomial.aeval (R := k) (S₁ := A₂ k) ![xA₂ k, -yA₂ k]).toRingHom
        have h0 : φ (MvPolynomial.X 0) = xA₂ k := MvPolynomial.aeval_X _ 0
        have h1 : φ (MvPolynomial.X 1) = -yA₂ k := MvPolynomial.aeval_X _ 1
        change φ (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0) = 0
        rw [map_add, map_sub, map_pow, map_pow, h0, h1]
        linear_combination yA₂_sq k, zero_mul]
  have hinv : ∀ z : A₂ k, f (f z) = z := fun z => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction p using MvPolynomial.induction_on with
    | C c =>
      change f (f (algebraMap k (A₂ k) c)) = algebraMap k (A₂ k) c
      rw [AlgHom.commutes, AlgHom.commutes]
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X p₁ i ih =>
      simp only [map_mul, ih]; congr 1
      fin_cases i
      · have hx : f (xA₂ k) = xA₂ k := by
          change (MvPolynomial.aeval ![xA₂ k, -yA₂ k]) (MvPolynomial.X 0) = _; simp
        change f (f (xA₂ k)) = xA₂ k; rw [hx, hx]
      · have hy : f (yA₂ k) = -yA₂ k := by
          change (MvPolynomial.aeval ![xA₂ k, -yA₂ k]) (MvPolynomial.X 1) = _; simp
        change f (f (yA₂ k)) = yA₂ k; rw [hy, map_neg, hy, neg_neg]
  exact AlgEquiv.ofAlgHom f f (AlgHom.ext hinv) (AlgHom.ext hinv)

lemma conjA₂_mk (k : Type u) [Field k] (a b : Polynomial k) :
    conjA₂ k ((A₂Decomp k).symm (a, b)) = (A₂Decomp k).symm (a, -b) := by
  have ha : ∀ p : Polynomial k, conjA₂ k (Polynomial.aeval (xA₂ k) p) =
      Polynomial.aeval (xA₂ k) p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h1 h2 => simp only [map_add, h1, h2]
    | monomial d c =>
      have hx : conjA₂ k (xA₂ k) = xA₂ k := by
        change (MvPolynomial.aeval ![xA₂ k, -yA₂ k]) (MvPolynomial.X 0) = _; simp
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, AlgEquiv.commutes, hx]
  have hy : conjA₂ k (yA₂ k) = -yA₂ k := by
    change (MvPolynomial.aeval ![xA₂ k, -yA₂ k]) (MvPolynomial.X 1) = _; simp
  simp only [A₂_mk_eq, map_add, map_mul, map_neg, ha, hy]; ring

lemma aeval_xA₂_injective (k : Type u) [Field k] :
    Function.Injective (Polynomial.aeval (xA₂ k) : Polynomial k →ₐ[k] A₂ k) := fun a₁ a₂ h =>
  (A₂_ext (k := k) (a₁ := a₁) (b₁ := 0) (a₂ := a₂) (b₂ := 0) (by simpa [A₂_mk_eq] using h)).1

lemma A₂_isIntegral_over_kX (k : Type u) [Field k] :
    let _ : Algebra (Polynomial k) (A₂ k) := (Polynomial.aeval (xA₂ k)).toRingHom.toAlgebra
    Algebra.IsIntegral (Polynomial k) (A₂ k) := by
  let _ : Algebra (Polynomial k) (A₂ k) := (Polynomial.aeval (xA₂ k)).toRingHom.toAlgebra
  refine ⟨fun z => ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := (A₂Decomp k).symm.surjective z
  have hy : IsIntegral (Polynomial k) (yA₂ k) :=
    ⟨quadPoly k, quadPoly_monic k, by
      rw [quadPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change yA₂ k ^ 2 - Polynomial.aeval (xA₂ k) (Polynomial.X ^ 3 - Polynomial.X) = 0
      simp [yA₂_sq]⟩
  exact IsIntegral.add (RingHom.isIntegralElem_map (algebraMap (Polynomial k) (A₂ k)) (x := a))
    (IsIntegral.mul (RingHom.isIntegralElem_map (algebraMap (Polynomial k) (A₂ k)) (x := b)) hy)

lemma kX_dvd_of_isIntegral_A₂ {k : Type u} [Field k] {p q : Polynomial k} (hq0 : q ≠ 0)
    (hint : IsIntegral (A₂ k) (IsLocalization.mk' (FractionRing (A₂ k))
      (Polynomial.aeval (xA₂ k) p)
      ⟨Polynomial.aeval (xA₂ k) q,
        mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 =>
          hq0 (aeval_xA₂_injective k (h0.trans (map_zero _).symm))⟩)) :
    q ∣ p := by
  let φ : Polynomial k →+* A₂ k := (Polynomial.aeval (xA₂ k)).toRingHom
  have hφ_le : nonZeroDivisors (Polynomial k) ≤
      Submonoid.comap φ (nonZeroDivisors (A₂ k)) := fun r hr =>
    mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 =>
      mem_nonZeroDivisors_iff_ne_zero.mp hr (aeval_xA₂_injective k (h0.trans (map_zero _).symm))
  let _ : Algebra (Polynomial k) (A₂ k) := (Polynomial.aeval (xA₂ k)).toAlgebra
  have _ : Algebra.IsIntegral (Polynomial k) (A₂ k) := A₂_isIntegral_over_kX k
  let algKF : Algebra (Polynomial k) (FractionRing (A₂ k)) :=
    ((algebraMap (A₂ k) (FractionRing (A₂ k))).comp (algebraMap (Polynomial k) (A₂ k))).toAlgebra
  have hst : @IsScalarTower (Polynomial k) (A₂ k) (FractionRing (A₂ k)) _ _ algKF.toSMul :=
    @IsScalarTower.of_algebraMap_eq' (Polynomial k) (A₂ k) (FractionRing (A₂ k))
      _ _ _ _ _ algKF rfl
  obtain ⟨P, hPm, hP0⟩ := @isIntegral_trans (Polynomial k) (A₂ k) (FractionRing (A₂ k))
    _ _ _ _ algKF _ hst _ _ hint
  let embK : FractionRing (Polynomial k) →+* FractionRing (A₂ k) :=
    IsLocalization.map (S := FractionRing (Polynomial k)) (T := nonZeroDivisors (A₂ k))
      (FractionRing (A₂ k)) φ hφ_le
  have hq_nzd : q ∈ nonZeroDivisors (Polynomial k) := mem_nonZeroDivisors_iff_ne_zero.mpr hq0
  have hintK : IsIntegral (Polynomial k)
      (IsLocalization.mk' (FractionRing (Polynomial k)) p ⟨q, hq_nzd⟩) := by
    refine ⟨P, hPm, ?_⟩
    apply RingHom.injective embK
    rw [map_zero, Polynomial.hom_eval₂]
    have hc : embK.comp (algebraMap (Polynomial k) (FractionRing (Polynomial k))) =
        (algebraMap (A₂ k) (FractionRing (A₂ k))).comp φ :=
      RingHom.ext fun r => IsLocalization.map_eq (S := FractionRing (Polynomial k))
        (T := nonZeroDivisors (A₂ k)) hφ_le r
    have hmk : embK (IsLocalization.mk' (FractionRing (Polynomial k)) p ⟨q, hq_nzd⟩) =
        IsLocalization.mk' (FractionRing (A₂ k)) (φ p) ⟨φ q, hφ_le hq_nzd⟩ :=
      IsLocalization.map_mk' (S := FractionRing (Polynomial k))
        (T := nonZeroDivisors (A₂ k)) hφ_le p ⟨q, hq_nzd⟩
    rw [hc, hmk]; exact hP0
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing (Polynomial k))).mp inferInstance hintK
  have hsp : algebraMap (Polynomial k) (FractionRing (Polynomial k)) q *
      IsLocalization.mk' (FractionRing (Polynomial k)) p ⟨q, hq_nzd⟩ =
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) p :=
    IsLocalization.mk'_spec' _ p ⟨q, hq_nzd⟩
  rw [← hr, ← map_mul] at hsp
  exact ⟨r, IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)) hsp.symm⟩

instance instIsIntegrallyClosedA₂ (k : Type u) [Field k] [CharZero k] :
    IsIntegrallyClosed (A₂ k) := by
  rw [isIntegrallyClosed_iff (FractionRing (A₂ k))]
  intro ξ hξ
  obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (A := A₂ k) ξ
  have hmkd : algebraMap (A₂ k) (FractionRing (A₂ k)) num / algebraMap (A₂ k) _ den = IsLocalization.mk' (FractionRing (A₂ k)) num ⟨den, hden⟩ := (IsLocalization.eq_mk'_iff_mul_eq.mpr (div_mul_cancel₀ _ fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp hden (IsFractionRing.injective (A₂ k) (FractionRing (A₂ k)) (h0.trans (map_zero _).symm))))
  rw [hmkd] at hξ ⊢
  have hden0 : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
  obtain ⟨⟨da, db⟩, hden_eq⟩ := (A₂Decomp k).symm.surjective den
  let q : Polynomial k := da ^ 2 - db ^ 2 * (Polynomial.X ^ 3 - Polynomial.X)
  have hd_eq : den * conjA₂ k den = Polynomial.aeval (xA₂ k) q := by
    rw [← hden_eq, conjA₂_mk, A₂_mk_mul]
    have h0 : da * -db + da * db = 0 := by ring
    have hq : da * da + db * -db * (Polynomial.X ^ 3 - Polynomial.X) = q := by dsimp [q]; ring
    rw [h0, hq, A₂_mk_eq, map_zero, zero_mul, add_zero]
  have hd0 : Polynomial.aeval (xA₂ k) q ≠ 0 := by
    rw [← hd_eq]
    exact mul_ne_zero hden0 ((map_ne_zero_iff (conjA₂ k) (conjA₂ k).injective).mpr hden0)
  have hq0 : q ≠ 0 := fun h0 => hd0 (by rw [h0, map_zero])
  let ds : nonZeroDivisors (A₂ k) :=
    ⟨Polynomial.aeval (xA₂ k) q, mem_nonZeroDivisors_iff_ne_zero.mpr hd0⟩
  obtain ⟨⟨a, b⟩, hnc⟩ := (A₂Decomp k).symm.surjective (num * conjA₂ k den)
  have hfrac : IsLocalization.mk' (FractionRing (A₂ k)) num ⟨den, hden⟩ =
      IsLocalization.mk' (FractionRing (A₂ k)) ((A₂Decomp k).symm (a, b)) ds := by
    rw [IsLocalization.mk'_eq_iff_eq, hnc]; congr 1
    change Polynomial.aeval (xA₂ k) q * num = den * (num * conjA₂ k den)
    rw [← hd_eq]; ring
  rw [hfrac] at hξ ⊢
  have hσ_sub : Submonoid.map (conjA₂ k).toRingEquiv.toMonoidHom (nonZeroDivisors (A₂ k)) =
      nonZeroDivisors (A₂ k) := by
    ext z; simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
    exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ (map_ne_zero_iff _ (conjA₂ k).injective).mpr hw,
      fun hz => ⟨conjA₂ k z, (map_ne_zero_iff _ (conjA₂ k).injective).mpr hz,
        (conjA₂ k).symm_apply_apply z⟩⟩
  let σK : FractionRing (A₂ k) ≃+* FractionRing (A₂ k) :=
    IsLocalization.ringEquivOfRingEquiv (FractionRing (A₂ k)) (FractionRing (A₂ k))
      (conjA₂ k).toRingEquiv hσ_sub
  have hσξ : IsIntegral (A₂ k)
      (IsLocalization.mk' (FractionRing (A₂ k)) ((A₂Decomp k).symm (a, -b)) ds) := by
    have heq : σK (IsLocalization.mk' (FractionRing (A₂ k)) ((A₂Decomp k).symm (a, b)) ds) =
        IsLocalization.mk' (FractionRing (A₂ k)) ((A₂Decomp k).symm (a, -b)) ds := by
      have hcd : conjA₂ k ds.1 = ds.1 := by simpa [ds, A₂_mk_eq] using conjA₂_mk k q 0
      have hspec : algebraMap (A₂ k) (FractionRing (A₂ k)) ds.1 *
          IsLocalization.mk' (FractionRing (A₂ k)) ((A₂Decomp k).symm (a, b)) ds =
          algebraMap (A₂ k) (FractionRing (A₂ k)) ((A₂Decomp k).symm (a, b)) :=
        IsLocalization.mk'_spec' _ _ ds
      have hmap : ∀ z : A₂ k, σK (algebraMap (A₂ k) (FractionRing (A₂ k)) z) =
          algebraMap (A₂ k) (FractionRing (A₂ k)) (conjA₂ k z) := fun z =>
        IsLocalization.ringEquivOfRingEquiv_eq hσ_sub z
      have h1 := congr_arg σK hspec
      rw [map_mul, hmap, hmap, hcd, conjA₂_mk, mul_comm] at h1
      exact IsLocalization.eq_mk'_iff_mul_eq.mpr h1
    rw [← heq]
    obtain ⟨P, hPm, hP0⟩ := hξ
    refine ⟨P.map (conjA₂ k).toRingHom, hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomm : (algebraMap (A₂ k) (FractionRing (A₂ k))).comp (conjA₂ k).toRingHom =
        σK.toRingHom.comp (algebraMap (A₂ k) (FractionRing (A₂ k))) := by
      refine RingHom.ext fun z => ?_
      exact (IsLocalization.ringEquivOfRingEquiv_eq hσ_sub z).symm
    have hev := Polynomial.hom_eval₂ P (algebraMap (A₂ k) (FractionRing (A₂ k))) σK.toRingHom
      (IsLocalization.mk' (FractionRing (A₂ k)) ((A₂Decomp k).symm (a, b)) ds)
    rw [hP0, map_zero] at hev
    rw [hcomm]; exact hev.symm
  obtain ⟨a₀, ha₀⟩ := kX_dvd_of_isIntegral_A₂ (p := 2 * a) hq0 (by
    have heq : IsLocalization.mk' (FractionRing (A₂ k)) ((A₂Decomp k).symm (a, b)) ds +
        IsLocalization.mk' (FractionRing (A₂ k)) ((A₂Decomp k).symm (a, -b)) ds =
        IsLocalization.mk' (FractionRing (A₂ k)) (Polynomial.aeval (xA₂ k) (2 * a)) ds := by
      rw [← IsLocalization.mk'_add]
      exact IsLocalization.mk'_eq_of_eq (by
        simp only [Submonoid.coe_mul, A₂_mk_eq, map_mul, map_ofNat, map_neg]; ring)
    exact heq ▸ hξ.add hσξ)
  have h2by : IsIntegral (A₂ k) (IsLocalization.mk' (FractionRing (A₂ k))
      (Polynomial.aeval (xA₂ k) (2 * b) * yA₂ k) ds) := by
    have heq : IsLocalization.mk' (FractionRing (A₂ k)) ((A₂Decomp k).symm (a, b)) ds -
        IsLocalization.mk' (FractionRing (A₂ k)) ((A₂Decomp k).symm (a, -b)) ds =
        IsLocalization.mk' (FractionRing (A₂ k))
          (Polynomial.aeval (xA₂ k) (2 * b) * yA₂ k) ds := by
      rw [sub_eq_add_neg, ← IsLocalization.mk'_neg, ← IsLocalization.mk'_add]
      exact IsLocalization.mk'_eq_of_eq (by
        simp only [Submonoid.coe_mul, A₂_mk_eq, map_mul, map_ofNat, map_neg]; ring)
    exact heq ▸ hξ.sub hσξ
  have h4b_sq : q ^ 2 ∣ (2 * b) ^ 2 * (Polynomial.X ^ 3 - Polynomial.X) :=
    kX_dvd_of_isIntegral_A₂ (pow_ne_zero 2 hq0) (by
      have heq : IsLocalization.mk' (FractionRing (A₂ k))
          (Polynomial.aeval (xA₂ k) (2 * b) * yA₂ k) ds *
          IsLocalization.mk' (FractionRing (A₂ k))
          (Polynomial.aeval (xA₂ k) (2 * b) * yA₂ k) ds =
          IsLocalization.mk' (FractionRing (A₂ k))
            (Polynomial.aeval (xA₂ k) ((2 * b) ^ 2 * (Polynomial.X ^ 3 - Polynomial.X)))
            ⟨Polynomial.aeval (xA₂ k) (q ^ 2),
              mem_nonZeroDivisors_iff_ne_zero.mpr (by rw [map_pow]; exact pow_ne_zero 2 hd0)⟩ := by
        rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]; congr 1
        have hysq : yA₂ k * yA₂ k = xA₂ k ^ 3 - xA₂ k := by rw [← sq]; exact yA₂_sq k
        simp only [ds, Submonoid.coe_mul, map_mul, map_pow, map_sub, map_ofNat, Polynomial.aeval_X]
        linear_combination (Polynomial.aeval (xA₂ k) q ^ 2 *
          (2 * Polynomial.aeval (xA₂ k) b) ^ 2) * hysq
      exact heq ▸ h2by.mul h2by)
  obtain ⟨b₀, hb₀⟩ := dvd_of_sq_dvd_sq_mul_cubic h4b_sq
  have hhalf : ∀ u v : Polynomial k, 2 * u = q * v → ∃ w, u = q * w := fun u v huv =>
    ⟨Polynomial.C (1 / 2 : k) * v, by
      calc u = Polynomial.C (1 / 2 : k) * (2 * u) := by
            rw [← mul_assoc, ← Polynomial.C_ofNat, ← map_mul,
              one_div_mul_cancel (two_ne_zero : (2 : k) ≠ 0), map_one, one_mul]
        _ = q * (Polynomial.C (1 / 2 : k) * v) := by rw [huv]; ring⟩
  obtain ⟨a₁, rfl⟩ := hhalf a a₀ ha₀
  obtain ⟨b₁, rfl⟩ := hhalf b b₀ hb₀
  refine ⟨(A₂Decomp k).symm (a₁, b₁), ?_⟩
  symm; rw [IsLocalization.mk'_eq_iff_eq_mul]
  rw [← map_mul]; congr 1; simp only [ds, A₂_mk_eq, map_mul]; ring

instance instIsDedekindDomainA₂ (k : Type u) [Field k] [CharZero k] :
    IsDedekindDomain (A₂ k) := by
  let _ : Algebra (Polynomial k) (A₂ k) := (Polynomial.aeval (xA₂ k)).toRingHom.toAlgebra
  have _ : Algebra.IsIntegral (Polynomial k) (A₂ k) := A₂_isIntegral_over_kX k
  have _ : Ring.DimensionLEOne (A₂ k) :=
    ⟨fun {p} hp0 _ => by
      let p0 : Ideal (Polynomial k) := p.comap (algebraMap (Polynomial k) (A₂ k))
      have hp0_ne : p0 ≠ ⊥ := fun hbot => hp0 (le_antisymm (fun z hz => by
        obtain ⟨⟨a, b⟩, rfl⟩ := (A₂Decomp k).symm.surjective z
        let N : Polynomial k := a ^ 2 - b ^ 2 * (Polynomial.X ^ 3 - Polynomial.X)
        have hN : Polynomial.aeval (xA₂ k) N ∈ p := by
          have heq : (A₂Decomp k).symm (a, b) * conjA₂ k ((A₂Decomp k).symm (a, b)) =
              Polynomial.aeval (xA₂ k) N := by
            rw [conjA₂_mk, A₂_mk_mul]
            have h1 : a * -b + a * b = 0 := by ring
            have h2 : a * a + b * -b * (Polynomial.X ^ 3 - Polynomial.X) = N := by dsimp [N]; ring
            rw [h1, h2, A₂_mk_eq, map_zero, zero_mul, add_zero]
          rw [← heq]; exact p.mul_mem_right _ hz
        have hN0 : N = 0 := by
          have : N ∈ (⊥ : Ideal (Polynomial k)) := hbot ▸ hN; simpa using this
        have hprod0 : (A₂Decomp k).symm (a, b) * conjA₂ k ((A₂Decomp k).symm (a, b)) = 0 := by
          rw [conjA₂_mk, A₂_mk_mul]
          have h1 : a * -b + a * b = 0 := by ring
          have h2 : a * a + b * -b * (Polynomial.X ^ 3 - Polynomial.X) = 0 := by
            rw [← hN0]; dsimp [N]; ring
          rw [h1, h2]; simp [A₂_mk_eq]
        rcases mul_eq_zero.mp hprod0 with h0 | h0
        · exact h0
        · exact (conjA₂ k).injective (by rw [h0, map_zero])) bot_le)
      have hp0m : p0.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp0_ne
      exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := Polynomial k) p hp0m⟩
  exact (isDedekindDomain_iff (A₂ k) (FractionRing (A₂ k))).mpr
    ⟨inferInstance, inferInstance, inferInstance,
      fun hx => IsIntegrallyClosed.algebraMap_eq_of_integral hx⟩

/-- The 4-line 2-torsion miracle: `α² = c · x` in `A₂ k` (`c ∈ k`, `char k = 0`) forces `α = 0`
and `c = 0`. -/
lemma A₂_eq_zero_of_sq_eq_const_mul_x {k : Type u} [Field k] [CharZero k]
    (α : A₂ k) (c : k) (h : α ^ 2 = algebraMap k (A₂ k) c * xA₂ k) :
    α = 0 ∧ c = 0 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (A₂Decomp k).symm.surjective α
  have hsq : (A₂Decomp k).symm (a, b) ^ 2 =
      (A₂Decomp k).symm (a ^ 2 + b ^ 2 * (Polynomial.X ^ 3 - Polynomial.X), 2 * a * b) := by
    rw [sq, A₂_mk_mul]; congr 2 <;> ring
  have hrhs : algebraMap k (A₂ k) c * xA₂ k =
      (A₂Decomp k).symm (Polynomial.C c * Polynomial.X, 0) := by simp [A₂_mk_eq]
  rw [hsq, hrhs] at h
  have ⟨he0, he1⟩ := A₂_ext h
  have hab : a = 0 ∨ b = 0 := by
    rw [mul_assoc] at he1
    exact mul_eq_zero.mp ((mul_eq_zero.mp he1).resolve_left (two_ne_zero : (2 : Polynomial k) ≠ 0))
  rcases hab with rfl | rfl
  · simp only [zero_pow two_ne_zero, zero_add] at he0
    have hb0 : b = 0 := by
      by_contra hb
      have hlhs : (b ^ 2 * (Polynomial.X ^ 3 - Polynomial.X)).natDegree = 2 * b.natDegree + 3 := by
        rw [Polynomial.natDegree_mul (pow_ne_zero 2 hb) (cubic_poly_ne_zero k),
          Polynomial.natDegree_pow, cubic_poly_natDegree k]
      have hrhs_d : (Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by compute_degree
      have hdeq := congr_arg Polynomial.natDegree he0
      omega
    subst hb0; simp only [zero_pow two_ne_zero, zero_mul] at he0
    exact ⟨by simp [A₂_mk_eq], by simpa using congr_arg (fun p : Polynomial k => p.coeff 1) he0.symm⟩
  · simp only [zero_pow two_ne_zero, zero_mul, add_zero] at he0
    have hc0 : c = 0 := by
      by_contra hc
      have hrhs_d : (Polynomial.C c * Polynomial.X).natDegree = 1 := by compute_degree!
      have ha : a ≠ 0 := fun ha0 => by
        rw [ha0, zero_pow two_ne_zero] at he0
        exact hc (by simpa using congr_arg (fun p : Polynomial k => p.coeff 1) he0.symm)
      have hd := congr_arg Polynomial.natDegree he0
      rw [Polynomial.natDegree_pow, hrhs_d] at hd; omega
    subst hc0; simp only [map_zero, zero_mul, sq_eq_zero_iff] at he0
    subst he0; exact ⟨by simp [A₂_mk_eq], rfl⟩

lemma jacobian_g₂_eq_top (k : Type u) [Field k] [CharZero k] :
    Ideal.span (Set.range fun j : Fin 2 =>
      Ideal.Quotient.mk (Ideal.span {g₂Poly k}) (MvPolynomial.pderiv j (g₂Poly k))) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hp0 : Ideal.Quotient.mk (Ideal.span {g₂Poly k}) (MvPolynomial.pderiv 0 (g₂Poly k)) =
      1 - 3 * (xA₂ k) ^ 2 := by
    have hd : MvPolynomial.pderiv 0 (g₂Poly k) = 1 - 3 * MvPolynomial.X 0 ^ 2 := by
      unfold g₂Poly; simp; ring
    rw [hd, map_sub, map_one, map_mul, map_ofNat, map_pow]; rfl
  have hp1 : Ideal.Quotient.mk (Ideal.span {g₂Poly k}) (MvPolynomial.pderiv 1 (g₂Poly k)) =
      2 * yA₂ k := by
    have hd : MvPolynomial.pderiv 1 (g₂Poly k) = 2 * MvPolynomial.X 1 := by
      unfold g₂Poly; simp
    rw [hd, map_mul, map_ofNat]; rfl
  have hm0 : 1 - 3 * (xA₂ k) ^ 2 ∈ Ideal.span (Set.range fun j : Fin 2 =>
      Ideal.Quotient.mk (Ideal.span {g₂Poly k}) (MvPolynomial.pderiv j (g₂Poly k))) :=
    hp0 ▸ Ideal.subset_span ⟨0, rfl⟩
  have hm1 : 2 * yA₂ k ∈ Ideal.span (Set.range fun j : Fin 2 =>
      Ideal.Quotient.mk (Ideal.span {g₂Poly k}) (MvPolynomial.pderiv j (g₂Poly k))) :=
    hp1 ▸ Ideal.subset_span ⟨1, rfl⟩
  have hid : (1 : A₂ k) =
      (algebraMap k (A₂ k) (1 / 2) * (2 - 3 * (xA₂ k) ^ 2)) * (1 - 3 * (xA₂ k) ^ 2) +
      (algebraMap k (A₂ k) (-9 / 4) * xA₂ k * yA₂ k) * (2 * yA₂ k) := by
    have h1 := congr_arg (Polynomial.aeval (xA₂ k)) (cubic_bezout k)
    simp only [map_add, map_mul, map_sub, map_pow, map_one, map_ofNat,
      Polynomial.aeval_C, Polynomial.aeval_X, ← yA₂_sq k] at h1
    have hc : algebraMap k (A₂ k) (-9 / 4) * 2 = algebraMap k (A₂ k) (-9 / 2) := by
      rw [← map_ofNat (algebraMap k (A₂ k)) 2, ← map_mul]; congr 1; norm_num
    have h2 : algebraMap k (A₂ k) (-9 / 4) * xA₂ k * yA₂ k * (2 * yA₂ k) =
        algebraMap k (A₂ k) (-9 / 2) * xA₂ k * (yA₂ k) ^ 2 := by
      rw [← hc]; ring
    rw [h2, h1]
  rw [hid]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm0) (Ideal.mul_mem_left _ _ hm1)

noncomputable def poleOrd {k : Type u} [Field k] (α : A₂ k) : ℕ :=
  open Classical in
  let ab := A₂Decomp k α
  max (if ab.1 = 0 then 0 else 2 * ab.1.natDegree)
      (if ab.2 = 0 then 0 else 2 * ab.2.natDegree + 3)

/-! ### Section 1b: Chart `A₁ = k[u, w]/(w - u³ + u w²)`, transition & DVR at `O` -/

noncomputable def g₁Poly (k : Type u) [Field k] : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2

abbrev A₁ (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span {g₁Poly k}

noncomputable instance instCommRingA₁ (k : Type u) [Field k] : CommRing (A₁ k) :=
  Ideal.Quotient.commRing (Ideal.span {g₁Poly k})

noncomputable instance instAlgebraA₁ (k : Type u) [Field k] : Algebra k (A₁ k) :=
  Ideal.Quotient.algebra k

noncomputable def uA₁ (k : Type u) [Field k] : A₁ k :=
  Ideal.Quotient.mk (Ideal.span {g₁Poly k}) (MvPolynomial.X 0)

noncomputable def wA₁ (k : Type u) [Field k] : A₁ k :=
  Ideal.Quotient.mk (Ideal.span {g₁Poly k}) (MvPolynomial.X 1)

lemma wA₁_rel (k : Type u) [Field k] :
    wA₁ k * (1 + uA₁ k * wA₁ k) = (uA₁ k) ^ 3 := by
  rw [← sub_eq_zero]
  have hq : wA₁ k * (1 + uA₁ k * wA₁ k) - (uA₁ k) ^ 3 =
      Ideal.Quotient.mk (Ideal.span {g₁Poly k}) (g₁Poly k) := by
    let mk := Ideal.Quotient.mk (Ideal.span {g₁Poly k})
    change mk (MvPolynomial.X 1) * (1 + mk (MvPolynomial.X 0) * mk (MvPolynomial.X 1)) -
      mk (MvPolynomial.X 0) ^ 3 = mk (g₁Poly k)
    rw [← map_mul, ← map_one mk, ← map_add, ← map_mul, ← map_pow, ← map_sub]
    congr 1; unfold g₁Poly; ring
  rw [hq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

lemma one_add_uw_mul_inv (k : Type u) [Field k] :
    (1 + uA₁ k * wA₁ k) *
      (1 - uA₁ k * wA₁ k + (uA₁ k) ^ 2 * (wA₁ k) ^ 2 - (wA₁ k) ^ 4) = 1 := by
  linear_combination -(wA₁ k) ^ 3 * wA₁_rel k

lemma isUnit_one_add_uw (k : Type u) [Field k] : IsUnit (1 + uA₁ k * wA₁ k) :=
  IsUnit.of_mul_eq_one _ (one_add_uw_mul_inv k)

noncomputable def oneAddUWUnit (k : Type u) [Field k] : (A₁ k)ˣ :=
  Units.mkOfMulEqOne _ _ (one_add_uw_mul_inv k)

lemma jacobian_g₁_eq_top (k : Type u) [Field k] :
    Ideal.span (Set.range fun j : Fin 2 =>
      Ideal.Quotient.mk (Ideal.span {g₁Poly k}) (MvPolynomial.pderiv j (g₁Poly k))) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hp0 : Ideal.Quotient.mk (Ideal.span {g₁Poly k}) (MvPolynomial.pderiv 0 (g₁Poly k)) =
      (wA₁ k) ^ 2 - 3 * (uA₁ k) ^ 2 := by
    have hd : MvPolynomial.pderiv 0 (g₁Poly k) =
        MvPolynomial.X 1 ^ 2 - 3 * MvPolynomial.X 0 ^ 2 := by unfold g₁Poly; simp; ring
    rw [hd, map_sub, map_pow, map_mul, map_ofNat, map_pow]; rfl
  have hp1 : Ideal.Quotient.mk (Ideal.span {g₁Poly k}) (MvPolynomial.pderiv 1 (g₁Poly k)) =
      1 + 2 * uA₁ k * wA₁ k := by
    have hd : MvPolynomial.pderiv 1 (g₁Poly k) =
        1 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 := by unfold g₁Poly; simp; ring
    rw [hd, map_add, map_one, map_mul, map_mul, map_ofNat]; rfl
  have hm0 : (wA₁ k) ^ 2 - 3 * (uA₁ k) ^ 2 ∈ Ideal.span (Set.range fun j : Fin 2 =>
      Ideal.Quotient.mk (Ideal.span {g₁Poly k}) (MvPolynomial.pderiv j (g₁Poly k))) :=
    hp0 ▸ Ideal.subset_span ⟨0, rfl⟩
  have hm1 : 1 + 2 * uA₁ k * wA₁ k ∈ Ideal.span (Set.range fun j : Fin 2 =>
      Ideal.Quotient.mk (Ideal.span {g₁Poly k}) (MvPolynomial.pderiv j (g₁Poly k))) :=
    hp1 ▸ Ideal.subset_span ⟨1, rfl⟩
  have hid : (1 : A₁ k) =
      (1 + 2 * uA₁ k * wA₁ k + (uA₁ k) ^ 2 * (wA₁ k) ^ 2 - (uA₁ k) ^ 4) *
        (1 + 2 * uA₁ k * wA₁ k) +
      (uA₁ k) ^ 2 * ((wA₁ k) ^ 2 - 3 * (uA₁ k) ^ 2) := by
    linear_combination (-4 * uA₁ k - 2 * (uA₁ k) ^ 2 * wA₁ k) * wA₁_rel k
  rw [hid]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm1) (Ideal.mul_mem_left _ _ hm0)

lemma not_sq_four_X_pow_four_add_one {k : Type u} [Field k] [CharZero k] (h : Polynomial k) :
    h ^ 2 ≠ 4 * Polynomial.X ^ 4 + 1 := fun heq => by
  have hrhs_ne : (4 * Polynomial.X ^ 4 + 1 : Polynomial k) ≠ 0 := fun h0 => by
    have := congr_arg (fun p : Polynomial k => p.coeff 0) h0; simp at this
  have hrhs_deg : (4 * Polynomial.X ^ 4 + 1 : Polynomial k).natDegree = 4 := by compute_degree!
  have hh0 : h ≠ 0 := fun h0 => hrhs_ne (by rw [← heq, h0, zero_pow two_ne_zero])
  have hdeg : h.natDegree = 2 := by
    have hd := congr_arg Polynomial.natDegree heq
    rw [Polynomial.natDegree_pow, hrhs_deg] at hd; omega
  have hd := congr_arg Polynomial.derivative heq
  have hd_lhs : Polynomial.derivative (h ^ 2) = Polynomial.C 2 * h * Polynomial.derivative h := by
    rw [sq, Polynomial.derivative_mul, Polynomial.C_ofNat]; ring
  have hd_rhs : Polynomial.derivative (4 * Polynomial.X ^ 4 + 1 : Polynomial k) =
      Polynomial.C 16 * Polynomial.X ^ 3 := by
    rw [Polynomial.derivative_add, Polynomial.derivative_one, add_zero,
      show (4 : Polynomial k) = Polynomial.C 4 from (Polynomial.C_ofNat 4).symm,
      Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc, ← map_mul]
    norm_num
  rw [hd_lhs, hd_rhs] at hd
  have hdvd : h ∣ Polynomial.X ^ 3 :=
    ⟨Polynomial.C (1 / 8 : k) * Polynomial.derivative h, by
      calc Polynomial.X ^ 3
          = Polynomial.C (1 / 16 : k) * (Polynomial.C 16 * Polynomial.X ^ 3) := by
              rw [← mul_assoc, ← map_mul]; norm_num
        _ = Polynomial.C (1 / 16 : k) * (Polynomial.C 2 * h * Polynomial.derivative h) := by
              rw [← hd]
        _ = h * ((Polynomial.C (1 / 16 : k) * Polynomial.C 2) * Polynomial.derivative h) := by ring
        _ = h * (Polynomial.C (1 / 8 : k) * Polynomial.derivative h) := by
              rw [← map_mul]; norm_num⟩
  have hev0 := congr_arg (Polynomial.eval 0) heq
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one, zero_pow (by omega : 4 ≠ 0), mul_zero, zero_add] at hev0
  have hh0_ne : Polynomial.eval 0 h ≠ 0 := fun h0 =>
    zero_ne_one (by rw [← hev0, h0, zero_pow two_ne_zero])
  obtain ⟨q, hq⟩ : Polynomial.X ∣ h - Polynomial.C (Polynomial.eval 0 h) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero_eq_eval_zero, sub_self]
  have hcop : IsCoprime h Polynomial.X :=
    ⟨Polynomial.C (Polynomial.eval 0 h)⁻¹, -(Polynomial.C (Polynomial.eval 0 h)⁻¹ * q), by
      have hsub : h - Polynomial.X * q = Polynomial.C (Polynomial.eval 0 h) := by
        linear_combination hq
      calc Polynomial.C (Polynomial.eval 0 h)⁻¹ * h +
            -(Polynomial.C (Polynomial.eval 0 h)⁻¹ * q) * Polynomial.X
          = Polynomial.C (Polynomial.eval 0 h)⁻¹ * (h - Polynomial.X * q) := by ring
        _ = 1 := by rw [hsub, ← map_mul, inv_mul_cancel₀ hh0_ne, map_one]⟩
  have hu : IsUnit h := isUnit_of_dvd_one
    ((hcop.pow_right (n := 3)).dvd_of_dvd_mul_left (by simpa using hdvd))
  exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by rw [hdeg]; omega)

lemma irreducible_g₁Poly (k : Type u) [Field k] [CharZero k] :
    Irreducible (g₁Poly k) := by
  let φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial (Polynomial k) :=
    MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  let ψ : Polynomial (Polynomial k) →+* MvPolynomial (Fin 2) k :=
    Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)
  have hleft : Function.LeftInverse ψ φ := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp [φ, ψ]
    | add p₁ p₂ h1 h2 => simp only [map_add, h1, h2]
    | mul_X p₁ i ih => simp only [map_mul, ih]; congr 1; fin_cases i <;> simp [φ, ψ]
  have hright : Function.RightInverse ψ φ := fun P => by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h1 h2 => simp only [map_add, h1, h2]
    | monomial m q =>
      simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow]
      have hq : φ (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) q) = Polynomial.C q := by
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ h1 h2 => simp only [Polynomial.eval₂_add, map_add, h1, h2]
        | monomial d c => simp [φ, ← Polynomial.C_mul_X_pow_eq_monomial]
      rw [hq, show φ (MvPolynomial.X 1) = Polynomial.X by simp [φ],
        Polynomial.C_mul_X_pow_eq_monomial]
  let eqv : MvPolynomial (Fin 2) k ≃+* Polynomial (Polynomial k) :=
    { φ.toRingHom with invFun := ψ, left_inv := hleft, right_inv := hright }
  let G : Polynomial (Polynomial k) :=
    Polynomial.C Polynomial.X * Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (Polynomial.X ^ 3)
  have hφg : eqv.toMulEquiv (g₁Poly k) = G := by
    change φ (g₁Poly k) = G
    simp only [φ, g₁Poly, G, map_add, map_sub, map_mul, map_pow,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [← MulEquiv.irreducible_iff eqv.toMulEquiv, hφg]
  have hGc : ∀ N : ℕ, G.coeff N =
      (if N = 2 then Polynomial.X else 0) + (if N = 1 then 1 else 0) -
        (if N = 0 then Polynomial.X ^ 3 else 0) := fun N => by
    simp only [G, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, mul_ite, mul_one, mul_zero]
    simp only [eq_comm (a := (1 : ℕ))]
  have hG_deg : G.natDegree = 2 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
        rw [hGc]; simp [show N ≠ 2 by omega, show N ≠ 1 by omega, show N ≠ 0 by omega])
      (by rw [hGc]; simp [Polynomial.X_ne_zero])
  have hG_ne : G ≠ 0 := fun h0 => by simp [h0] at hG_deg
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq => ?_⟩
  have hp0 : p ≠ 0 := fun h0 => hG_ne (by rw [hpq, h0, zero_mul])
  have hq0 : q ≠ 0 := fun h0 => hG_ne (by rw [hpq, h0, mul_zero])
  have hsum : p.natDegree + q.natDegree = 2 :=
    (Polynomial.natDegree_mul hp0 hq0).symm.trans (hpq ▸ hG_deg)
  have hG1 : G.coeff 1 = 1 := by rw [hGc]; simp
  rcases (show p.natDegree = 0 ∨ q.natDegree = 0 ∨ (p.natDegree = 1 ∧ q.natDegree = 1) by omega)
    with hpd | hqd | ⟨hpd, hqd⟩
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hpd] at hpq ⊢
    have hc1 := congr_arg (fun r : Polynomial (Polynomial k) => r.coeff 1) hpq
    rw [hG1, Polynomial.coeff_C_mul] at hc1
    exact (isUnit_of_dvd_one ⟨q.coeff 1, hc1⟩).map Polynomial.C
  · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hqd] at hpq ⊢
    have hc1 := congr_arg (fun r : Polynomial (Polynomial k) => r.coeff 1) hpq
    rw [hG1, mul_comm, Polynomial.coeff_C_mul] at hc1
    exact (isUnit_of_dvd_one ⟨p.coeff 1, hc1⟩).map Polynomial.C
  · exfalso
    have hprod : p * q = Polynomial.C (p.coeff 1 * q.coeff 1) * Polynomial.X ^ 2 +
        Polynomial.C (p.coeff 1 * q.coeff 0 + p.coeff 0 * q.coeff 1) * Polynomial.X +
        Polynomial.C (p.coeff 0 * q.coeff 0) := by
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hpd.le,
        Polynomial.eq_X_add_C_of_natDegree_le_one hqd.le]
      simp only [map_add, map_mul]; ring
    have hpc : ∀ N : ℕ, (p * q).coeff N =
        (if N = 2 then p.coeff 1 * q.coeff 1 else 0) +
        (if N = 1 then p.coeff 1 * q.coeff 0 + p.coeff 0 * q.coeff 1 else 0) +
        (if N = 0 then p.coeff 0 * q.coeff 0 else 0) := fun N => by
      rw [hprod]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, mul_ite, mul_one, mul_zero]
      simp only [eq_comm (a := (1 : ℕ))]
    have hc2 : p.coeff 1 * q.coeff 1 = Polynomial.X := by
      have h := congr_arg (fun r : Polynomial (Polynomial k) => r.coeff 2) (hprod ▸ hpq.symm)
      rw [← hprod, hpc 2, hGc 2] at h; simpa using h
    have hc1 : p.coeff 1 * q.coeff 0 + p.coeff 0 * q.coeff 1 = 1 := by
      have h := congr_arg (fun r : Polynomial (Polynomial k) => r.coeff 1) (hprod ▸ hpq.symm)
      rw [← hprod, hpc 1, hGc 1] at h; simpa using h
    have hc0 : p.coeff 0 * q.coeff 0 = -(Polynomial.X ^ 3) := by
      have h := congr_arg (fun r : Polynomial (Polynomial k) => r.coeff 0) (hprod ▸ hpq.symm)
      rw [← hprod, hpc 0, hGc 0] at h; simpa using h
    exact not_sq_four_X_pow_four_add_one (p.coeff 1 * q.coeff 0 - p.coeff 0 * q.coeff 1) (by
      calc (p.coeff 1 * q.coeff 0 - p.coeff 0 * q.coeff 1) ^ 2
          = (p.coeff 1 * q.coeff 0 + p.coeff 0 * q.coeff 1) ^ 2 -
            4 * (p.coeff 1 * q.coeff 1) * (p.coeff 0 * q.coeff 0) := by ring
        _ = 1 ^ 2 - 4 * Polynomial.X * (-(Polynomial.X ^ 3)) := by rw [hc1, hc2, hc0]
        _ = 4 * Polynomial.X ^ 4 + 1 := by ring)

instance instIsDomainA₁ (k : Type u) [Field k] [CharZero k] : IsDomain (A₁ k) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr
    ((Ideal.span_singleton_prime (irreducible_g₁Poly k).ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_g₁Poly k)))

noncomputable def a₂ToLocA₁ (k : Type u) [Field k] [CharZero k] :
    A₂ k →ₐ[k] Localization.Away (wA₁ k) :=
  let Lw := Localization.Away (wA₁ k)
  let invW : Lw := IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k)
  Ideal.Quotient.liftₐ (Ideal.span {g₂Poly k})
    (MvPolynomial.aeval ![algebraMap (A₁ k) Lw (uA₁ k) * invW, invW])
    fun p hp => by
      rw [Ideal.mem_span_singleton] at hp; obtain ⟨t, rfl⟩ := hp
      rw [map_mul, show (MvPolynomial.aeval
          ![algebraMap (A₁ k) Lw (uA₁ k) * invW, invW]) (g₂Poly k) = 0 by
        have hw : algebraMap (A₁ k) Lw (wA₁ k) * invW = 1 :=
          IsLocalization.Away.mul_invSelf (S := Lw) (wA₁ k)
        have hrel : algebraMap (A₁ k) Lw (wA₁ k) - algebraMap (A₁ k) Lw (uA₁ k) ^ 3 +
            algebraMap (A₁ k) Lw (uA₁ k) * algebraMap (A₁ k) Lw (wA₁ k) ^ 2 = 0 := by
          have := congr_arg (algebraMap (A₁ k) Lw) (wA₁_rel k)
          simp only [map_mul, map_add, map_one, map_pow] at this
          linear_combination this
        unfold g₂Poly
        simp only [map_add, map_sub, map_pow, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        set u' := algebraMap (A₁ k) Lw (uA₁ k)
        set w' := algebraMap (A₁ k) Lw (wA₁ k)
        calc invW ^ 2 - (u' * invW) ^ 3 + u' * invW
            = invW ^ 2 * (w' * invW) - u' ^ 3 * invW ^ 3 + u' * invW * (w' * invW) ^ 2 := by
              rw [hw]; ring
          _ = invW ^ 3 * (w' - u' ^ 3 + u' * w' ^ 2) := by ring
          _ = 0 := by rw [hrel, mul_zero], zero_mul]

lemma a₂ToLocA₁_y_isUnit (k : Type u) [Field k] [CharZero k] :
    IsUnit (a₂ToLocA₁ k (yA₂ k)) := by
  have hy : a₂ToLocA₁ k (yA₂ k) =
      IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k) :=
    MvPolynomial.aeval_X _ 1
  rw [hy]
  have hmul : IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k) *
      algebraMap (A₁ k) (Localization.Away (wA₁ k)) (wA₁ k) = 1 := by
    rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (S := Localization.Away (wA₁ k)) (wA₁ k)
  exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩

noncomputable def locA₂ToLocA₁ (k : Type u) [Field k] [CharZero k] :
    Localization.Away (yA₂ k) ≃ₐ[k] Localization.Away (wA₁ k) := by
  let Ly := Localization.Away (yA₂ k)
  let Lw := Localization.Away (wA₁ k)
  let invY : Ly := IsLocalization.Away.invSelf (yA₂ k)
  let invW : Lw := IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k)
  have hiy : algebraMap (A₂ k) Ly (yA₂ k) * invY = 1 :=
    IsLocalization.Away.mul_invSelf (S := Ly) (yA₂ k)
  have hiw : algebraMap (A₁ k) Lw (wA₁ k) * invW = 1 :=
    IsLocalization.Away.mul_invSelf (S := Lw) (wA₁ k)
  let f₁ : A₁ k →ₐ[k] Ly :=
    Ideal.Quotient.liftₐ (Ideal.span {g₁Poly k})
      (MvPolynomial.aeval ![algebraMap (A₂ k) Ly (xA₂ k) * invY, invY])
      fun p hp => by
        rw [Ideal.mem_span_singleton] at hp; obtain ⟨t, rfl⟩ := hp
        rw [map_mul, show (MvPolynomial.aeval
            ![algebraMap (A₂ k) Ly (xA₂ k) * invY, invY]) (g₁Poly k) = 0 by
          have hrel := congr_arg (algebraMap (A₂ k) Ly) (yA₂_sq k)
          simp only [map_sub, map_pow] at hrel
          unfold g₁Poly
          simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          set x' := algebraMap (A₂ k) Ly (xA₂ k)
          set y' := algebraMap (A₂ k) Ly (yA₂ k)
          calc invY - (x' * invY) ^ 3 + x' * invY * invY ^ 2
              = invY * (y' * invY) ^ 2 - x' ^ 3 * invY ^ 3 + x' * invY ^ 3 := by
                rw [hiy]; ring
            _ = invY ^ 3 * (y' ^ 2 - (x' ^ 3 - x')) := by ring
            _ = 0 := by rw [sub_eq_zero.mpr hrel, mul_zero], zero_mul]
  have hf₁w : IsUnit (f₁ (wA₁ k)) := by
    have hw : f₁ (wA₁ k) = invY := MvPolynomial.aeval_X _ 1
    rw [hw]; exact IsUnit.of_mul_eq_one (algebraMap (A₂ k) Ly (yA₂ k)) (by rwa [mul_comm])
  let φ : Ly →ₐ[k] Lw :=
    { toRingHom := IsLocalization.Away.lift (yA₂ k) (g := (a₂ToLocA₁ k).toRingHom)
        (a₂ToLocA₁_y_isUnit k)
      commutes' := fun c =>
        (IsLocalization.Away.lift_eq (yA₂ k) (a₂ToLocA₁_y_isUnit k)
          (algebraMap k (A₂ k) c)).trans ((a₂ToLocA₁ k).commutes c) }
  let ψ : Lw →ₐ[k] Ly :=
    { toRingHom := IsLocalization.Away.lift (wA₁ k) (g := f₁.toRingHom) hf₁w
      commutes' := fun c =>
        (IsLocalization.Away.lift_eq (wA₁ k) hf₁w (algebraMap k (A₁ k) c)).trans (f₁.commutes c) }
  have hψφ : ψ.toRingHom.comp φ.toRingHom = RingHom.id Ly := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (yA₂ k))
    refine RingHom.ext fun z => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change ψ (φ (algebraMap (A₂ k) Ly (Ideal.Quotient.mk _ p))) =
      algebraMap (A₂ k) Ly (Ideal.Quotient.mk _ p)
    have hcomp : ∀ q, ψ (φ (algebraMap (A₂ k) Ly (Ideal.Quotient.mk _ q))) =
        algebraMap (A₂ k) Ly (Ideal.Quotient.mk _ q) := fun q => by
      induction q using MvPolynomial.induction_on with
      | C c => exact (ψ.comp φ).commutes c
      | add q₁ q₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X q₁ i ih =>
        simp only [map_mul, ih]; congr 1
        fin_cases i
        · change ψ (φ (algebraMap (A₂ k) Ly (xA₂ k))) = algebraMap (A₂ k) Ly (xA₂ k)
          have h1 : φ (algebraMap (A₂ k) Ly (xA₂ k)) =
              algebraMap (A₁ k) Lw (uA₁ k) * invW :=
            (IsLocalization.Away.lift_eq (yA₂ k) (a₂ToLocA₁_y_isUnit k) (xA₂ k)).trans
              (MvPolynomial.aeval_X _ 0)
          have h2 : ψ (algebraMap (A₁ k) Lw (uA₁ k)) = algebraMap (A₂ k) Ly (xA₂ k) * invY :=
            (IsLocalization.Away.lift_eq (wA₁ k) hf₁w (uA₁ k)).trans (MvPolynomial.aeval_X _ 0)
          have h3 : ψ invW = algebraMap (A₂ k) Ly (yA₂ k) := by
            have := congr_arg ψ hiw; rw [map_mul, map_one,
              show ψ (algebraMap (A₁ k) Lw (wA₁ k)) = invY from
                (IsLocalization.Away.lift_eq (wA₁ k) hf₁w (wA₁ k)).trans
                  (MvPolynomial.aeval_X _ 1)] at this
            linear_combination algebraMap (A₂ k) Ly (yA₂ k) * this - ψ invW * hiy
          rw [h1, map_mul, h2, h3]; linear_combination algebraMap (A₂ k) Ly (xA₂ k) * hiy
        · change ψ (φ (algebraMap (A₂ k) Ly (yA₂ k))) = algebraMap (A₂ k) Ly (yA₂ k)
          have h1 : φ (algebraMap (A₂ k) Ly (yA₂ k)) = invW :=
            (IsLocalization.Away.lift_eq (yA₂ k) (a₂ToLocA₁_y_isUnit k) (yA₂ k)).trans
              (MvPolynomial.aeval_X _ 1)
          have := congr_arg ψ hiw; rw [map_mul, map_one,
            show ψ (algebraMap (A₁ k) Lw (wA₁ k)) = invY from
              (IsLocalization.Away.lift_eq (wA₁ k) hf₁w (wA₁ k)).trans
                (MvPolynomial.aeval_X _ 1)] at this
          rw [h1]; linear_combination algebraMap (A₂ k) Ly (yA₂ k) * this - ψ invW * hiy
    exact hcomp p
  have hφψ : φ.toRingHom.comp ψ.toRingHom = RingHom.id Lw := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (wA₁ k))
    refine RingHom.ext fun z => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction p using MvPolynomial.induction_on with
    | C c => exact (φ.comp ψ).commutes c
    | add q₁ q₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X q₁ i ih =>
      simp only [map_mul, ih]; congr 1
      fin_cases i
      · change φ (ψ (algebraMap (A₁ k) Lw (uA₁ k))) = algebraMap (A₁ k) Lw (uA₁ k)
        have h1 : ψ (algebraMap (A₁ k) Lw (uA₁ k)) = algebraMap (A₂ k) Ly (xA₂ k) * invY :=
          (IsLocalization.Away.lift_eq (wA₁ k) hf₁w (uA₁ k)).trans (MvPolynomial.aeval_X _ 0)
        have h2 : φ (algebraMap (A₂ k) Ly (xA₂ k)) = algebraMap (A₁ k) Lw (uA₁ k) * invW :=
          (IsLocalization.Away.lift_eq (yA₂ k) (a₂ToLocA₁_y_isUnit k) (xA₂ k)).trans
            (MvPolynomial.aeval_X _ 0)
        have h3 : φ invY = algebraMap (A₁ k) Lw (wA₁ k) := by
          have := congr_arg φ hiy; rw [map_mul, map_one,
            show φ (algebraMap (A₂ k) Ly (yA₂ k)) = invW from
              (IsLocalization.Away.lift_eq (yA₂ k) (a₂ToLocA₁_y_isUnit k) (yA₂ k)).trans
                (MvPolynomial.aeval_X _ 1)] at this
          linear_combination algebraMap (A₁ k) Lw (wA₁ k) * this - φ invY * hiw
        rw [h1, map_mul, h2, h3]; linear_combination algebraMap (A₁ k) Lw (uA₁ k) * hiw
      · change φ (ψ (algebraMap (A₁ k) Lw (wA₁ k))) = algebraMap (A₁ k) Lw (wA₁ k)
        have h1 : ψ (algebraMap (A₁ k) Lw (wA₁ k)) = invY :=
          (IsLocalization.Away.lift_eq (wA₁ k) hf₁w (wA₁ k)).trans (MvPolynomial.aeval_X _ 1)
        have := congr_arg φ hiy; rw [map_mul, map_one,
          show φ (algebraMap (A₂ k) Ly (yA₂ k)) = invW from
            (IsLocalization.Away.lift_eq (yA₂ k) (a₂ToLocA₁_y_isUnit k) (yA₂ k)).trans
              (MvPolynomial.aeval_X _ 1)] at this
        rw [h1]; linear_combination algebraMap (A₁ k) Lw (wA₁ k) * this - φ invY * hiw
  exact AlgEquiv.ofAlgHom φ ψ (AlgHom.ext fun x => RingHom.congr_fun hφψ x)
    (AlgHom.ext fun x => RingHom.congr_fun hψφ x)

lemma locA₂ToLocA₁_x (k : Type u) [Field k] [CharZero k] :
    locA₂ToLocA₁ k (algebraMap (A₂ k) _ (xA₂ k)) =
      algebraMap (A₁ k) _ (uA₁ k) * IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k) :=
  (IsLocalization.Away.lift_eq (yA₂ k) (a₂ToLocA₁_y_isUnit k) (xA₂ k)).trans
    (MvPolynomial.aeval_X _ 0)

lemma locA₂ToLocA₁_y (k : Type u) [Field k] [CharZero k] :
    locA₂ToLocA₁ k (algebraMap (A₂ k) _ (yA₂ k)) =
      IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k) :=
  (IsLocalization.Away.lift_eq (yA₂ k) (a₂ToLocA₁_y_isUnit k) (yA₂ k)).trans
    (MvPolynomial.aeval_X _ 1)

lemma wA₁_ne_zero (k : Type u) [Field k] [CharZero k] : wA₁ k ≠ 0 := fun hw0 => by
  have _ : IsDomain (Localization.Away (yA₂ k)) :=
    IsLocalization.isDomain_localization
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (yA₂_ne_zero k)))
  have _ : Nontrivial (Localization.Away (wA₁ k)) := (locA₂ToLocA₁ k).symm.toEquiv.nontrivial
  exact one_ne_zero (α := Localization.Away (wA₁ k))
    (by rw [← IsLocalization.Away.mul_invSelf (S := Localization.Away (wA₁ k)) (wA₁ k), hw0, map_zero, zero_mul])

lemma uA₁_ne_zero (k : Type u) [Field k] [CharZero k] : uA₁ k ≠ 0 := fun hu0 => by
  have h := wA₁_rel k
  rw [hu0, zero_mul, add_zero, mul_one, zero_pow (by omega)] at h
  exact wA₁_ne_zero k h

noncomputable def augA₁ (k : Type u) [Field k] : A₁ k →+* k :=
  Ideal.Quotient.lift (Ideal.span {g₁Poly k}) (MvPolynomial.eval ![0, 0]) fun p hp => by
    rw [Ideal.mem_span_singleton] at hp; obtain ⟨t, rfl⟩ := hp; simp [g₁Poly]

noncomputable def mO (k : Type u) [Field k] : Ideal (A₁ k) :=
  RingHom.ker (augA₁ k)

lemma mO_eq_span (k : Type u) [Field k] :
    mO k = Ideal.span {uA₁ k, wA₁ k} := by
  refine le_antisymm (fun z hz => ?_) ?_
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change MvPolynomial.eval ![0, 0] p = 0 at hz
    have hmod : ∀ q : MvPolynomial (Fin 2) k,
        Ideal.Quotient.mk (Ideal.span {g₁Poly k}) q -
          algebraMap k (A₁ k) (MvPolynomial.eval ![0, 0] q) ∈
          Ideal.span ({uA₁ k, wA₁ k} : Set (A₁ k)) := fun q => by
      induction q using MvPolynomial.induction_on with
      | C c =>
        change algebraMap k (A₁ k) c - algebraMap k (A₁ k) (MvPolynomial.eval ![0, 0] _) ∈ _
        simp
      | add q₁ q₂ h1 h2 =>
        rw [map_add, map_add, map_add]; convert Ideal.add_mem _ h1 h2 using 1; ring
      | mul_X q₁ i _ =>
        have h0 : MvPolynomial.eval (![0, 0] : Fin 2 → k) (q₁ * MvPolynomial.X i) = 0 := by
          fin_cases i <;> simp
        rw [h0, map_zero, sub_zero, map_mul]
        refine Ideal.mul_mem_left _ _ ?_
        fin_cases i
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    simpa [hz] using hmod p
  · rw [Ideal.span_le]; rintro _ (rfl | rfl) <;> simp [mO, augA₁, uA₁, wA₁]

lemma mO_eq_span_u (k : Type u) [Field k] :
    mO k = Ideal.span {uA₁ k} := by
  rw [mO_eq_span]
  refine le_antisymm ?_ (Ideal.span_mono (by simp))
  rw [Ideal.span_le]; rintro _ (rfl | rfl)
  · exact Ideal.subset_span rfl
  · have hw : wA₁ k = uA₁ k * ((uA₁ k) ^ 2 *
        (1 - uA₁ k * wA₁ k + (uA₁ k) ^ 2 * (wA₁ k) ^ 2 - (wA₁ k) ^ 4)) := by
      calc wA₁ k = wA₁ k * ((1 + uA₁ k * wA₁ k) *
              (1 - uA₁ k * wA₁ k + (uA₁ k) ^ 2 * (wA₁ k) ^ 2 - (wA₁ k) ^ 4)) := by
            rw [one_add_uw_mul_inv, mul_one]
        _ = wA₁ k * (1 + uA₁ k * wA₁ k) *
              (1 - uA₁ k * wA₁ k + (uA₁ k) ^ 2 * (wA₁ k) ^ 2 - (wA₁ k) ^ 4) := by ring
        _ = _ := by rw [wA₁_rel]; ring
    rw [hw]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

lemma mO_isMaximal (k : Type u) [Field k] : (mO k).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _ <|
    (RingHom.quotientKerEquivOfSurjective (f := augA₁ k) fun c =>
      ⟨algebraMap k (A₁ k) c, by change MvPolynomial.eval ![0, 0] (MvPolynomial.C c) = c; simp⟩)
      |>.toMulEquiv.isField (Field.toIsField k)

lemma eq_mO_of_uA₁_mem {k : Type u} [Field k] (p : Ideal (A₁ k)) [p.IsPrime]
    (hu : uA₁ k ∈ p) : p = mO k :=
  ((mO_isMaximal k).eq_of_le ‹p.IsPrime›.ne_top
    (by rw [mO_eq_span_u, Ideal.span_singleton_le_iff_mem]; exact hu)).symm

instance instIsPrimeMO (k : Type u) [Field k] : (mO k).IsPrime :=
  (mO_isMaximal k).isPrime

lemma eq_mO_of_wA₁_mem {k : Type u} [Field k] (p : Ideal (A₁ k)) [p.IsPrime]
    (hw : wA₁ k ∈ p) : p = mO k := by
  have hle : mO k ≤ p := by
    rw [mO_eq_span, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact Ideal.IsPrime.mem_of_pow_mem ‹_› 3 (by rw [← wA₁_rel]; exact p.mul_mem_right _ hw)
    · exact hw
  exact ((mO_isMaximal k).eq_of_le ‹p.IsPrime›.ne_top hle).symm

lemma maximalIdeal_atMO_eq_span_u (k : Type u) [Field k] :
    IsLocalRing.maximalIdeal (Localization.AtPrime (mO k)) =
      Ideal.span {algebraMap (A₁ k) (Localization.AtPrime (mO k)) (uA₁ k)} := by
  refine (Localization.AtPrime.map_eq_maximalIdeal (I := mO k)).symm.trans ?_
  conv_lhs => arg 2; rw [mO_eq_span_u]
  rw [Ideal.map_span, Set.image_singleton]

lemma dvr_of_principal_maximalIdeal {R₀ : Type u} [CommRing R₀] [IsDomain R₀]
    [IsLocalRing R₀] [IsNoetherianRing R₀] (ϖ : R₀) (hϖ0 : ϖ ≠ 0)
    (hmax : IsLocalRing.maximalIdeal R₀ = Ideal.span {ϖ}) :
    IsDiscreteValuationRing R₀ ∧ Irreducible ϖ := by
  classical
  have hϖ_nu : ¬ IsUnit ϖ := fun hu =>
    (IsLocalRing.maximalIdeal.isMaximal R₀).ne_top
      (by rw [hmax, Ideal.span_singleton_eq_top.mpr hu])
  have hmem_of_nu : ∀ a : R₀, ¬ IsUnit a → a ∈ Ideal.span {ϖ} := fun a ha =>
    hmax ▸ (by by_contra hnm; exact ha (IsLocalRing.notMem_maximalIdeal.mp hnm))
  have hϖ_irr : Irreducible ϖ := ⟨hϖ_nu, fun a b hab => by
    by_contra hnot
    obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton.mp (hmem_of_nu a fun h => hnot (Or.inl h))
    obtain ⟨b', rfl⟩ := Ideal.mem_span_singleton.mp (hmem_of_nu b fun h => hnot (Or.inr h))
    have h1 : ϖ * (a' * b') = 1 := mul_left_cancel₀ hϖ0
      (calc ϖ * (ϖ * (a' * b')) = ϖ * a' * (ϖ * b') := by ring
        _ = ϖ := hab.symm
        _ = ϖ * 1 := (mul_one ϖ).symm)
    exact hϖ_nu (IsUnit.of_mul_eq_one (a' * b') h1)⟩
  refine ⟨IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨ϖ, hϖ_irr, fun {x} hx0 => ?_⟩,
    hϖ_irr⟩
  have hpow_ne : ∃ n : ℕ, x ∉ (IsLocalRing.maximalIdeal R₀) ^ n := by
    by_contra hall
    have hmem : x ∈ ⨅ n : ℕ, (IsLocalRing.maximalIdeal R₀) ^ n :=
      Ideal.mem_iInf.mpr fun n => Classical.not_not.mp fun hn => hall ⟨n, hn⟩
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _
      (IsLocalRing.maximalIdeal.isMaximal R₀).ne_top] at hmem
    exact hx0 hmem
  let m := Nat.find hpow_ne
  have hm_not : x ∉ (IsLocalRing.maximalIdeal R₀) ^ m := Nat.find_spec hpow_ne
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · exact (hm_not (by rw [hm0, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)).elim
  · have hm_mem : x ∈ (IsLocalRing.maximalIdeal R₀) ^ (m - 1) :=
      Classical.not_not.mp (Nat.find_min hpow_ne (Nat.sub_lt hmpos one_pos))
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm_mem
    obtain ⟨u, hxu⟩ := hm_mem
    have hu : IsUnit u := by
      by_contra hnu
      obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp (hmem_of_nu u hnu)
      refine hm_not ?_
      rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      refine ⟨v, ?_⟩
      have hpow : ϖ ^ m = ϖ ^ (m - 1) * ϖ := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      rw [hxu, hpow]; ring
    exact ⟨m - 1, hu.unit, by rw [IsUnit.unit_spec, hxu, mul_comm]⟩

instance instIsDVRAtMO (k : Type u) [Field k] [CharZero k] :
    IsDiscreteValuationRing (Localization.AtPrime (mO k)) :=
  have _ : IsNoetherianRing (Localization.AtPrime (mO k)) :=
    IsLocalization.isNoetherianRing (mO k).primeCompl _ inferInstance
  (dvr_of_principal_maximalIdeal
    (algebraMap (A₁ k) (Localization.AtPrime (mO k)) (uA₁ k))
    (fun h0 => uA₁_ne_zero k (IsLocalization.injective (Localization.AtPrime (mO k))
      (mO k).primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm)))
    (maximalIdeal_atMO_eq_span_u k)).1

lemma irreducible_u_atMO (k : Type u) [Field k] [CharZero k] :
    Irreducible (algebraMap (A₁ k) (Localization.AtPrime (mO k)) (uA₁ k)) :=
  have _ : IsNoetherianRing (Localization.AtPrime (mO k)) :=
    IsLocalization.isNoetherianRing (mO k).primeCompl _ inferInstance
  (dvr_of_principal_maximalIdeal
    (algebraMap (A₁ k) (Localization.AtPrime (mO k)) (uA₁ k))
    (fun h0 => uA₁_ne_zero k (IsLocalization.injective (Localization.AtPrime (mO k))
      (mO k).primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm)))
    (maximalIdeal_atMO_eq_span_u k)).2

lemma mem_ideal_of_isIntegrallyClosed_loc {R : Type u} [CommRing R] [IsDomain R]
    (M : Submonoid R) (hM : M ≤ nonZeroDivisors R) (S : Type u) [CommRing S]
    [Algebra R S] [IsLocalization M S] [IsIntegrallyClosed S]
    {ξ : FractionRing R} (hξ : IsIntegral R ξ) :
    ∃ s ∈ M, ∃ a : R,
      algebraMap R (FractionRing R) s * ξ = algebraMap R (FractionRing R) a := by
  have hju : ∀ y : M, IsUnit (algebraMap R (FractionRing R) y.1) := fun y =>
    IsLocalization.map_units (FractionRing R) ⟨y.1, hM y.2⟩
  let j : S →+* FractionRing R :=
    IsLocalization.lift (S := S) (g := algebraMap R (FractionRing R)) hju
  have hcomp : ∀ r : R, j (algebraMap R S r) = algebraMap R (FractionRing R) r := fun r =>
    IsLocalization.lift_eq (S := S) hju r
  have hinj : Function.Injective j := fun x y hxy => by
    obtain ⟨ax, sx, rfl⟩ := IsLocalization.exists_mk'_eq M x
    obtain ⟨ay, sy, rfl⟩ := IsLocalization.exists_mk'_eq M y
    rw [IsLocalization.mk'_eq_iff_eq]
    have h1 : j (algebraMap R S sx.1) * j (IsLocalization.mk' S ax sx) = j (algebraMap R S ax) := by
      rw [← map_mul, IsLocalization.mk'_spec' S ax sx]
    have h2 : j (algebraMap R S sy.1) * j (IsLocalization.mk' S ay sy) = j (algebraMap R S ay) := by
      rw [← map_mul, IsLocalization.mk'_spec' S ay sy]
    rw [hcomp, hcomp] at h1 h2
    have h3 : algebraMap R (FractionRing R) (sy.1 * ax) =
        algebraMap R (FractionRing R) (sx.1 * ay) := by
      rw [map_mul, map_mul, ← h1, ← h2, hxy]; ring
    exact congr_arg (algebraMap R S) (IsFractionRing.injective R (FractionRing R) h3)
  let _ : Algebra S (FractionRing R) := j.toAlgebra
  have _ : IsScalarTower R S (FractionRing R) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r => (hcomp r).symm)
  have _ : IsFractionRing S (FractionRing R) :=
    have _ : IsDomain S := Function.Injective.isDomain j hinj
    ⟨fun ⟨z, hz⟩ => by
        have hne : j z ≠ 0 := fun h0 =>
          mem_nonZeroDivisors_iff_ne_zero.mp hz (hinj (h0.trans j.map_zero.symm))
        exact isUnit_iff_ne_zero.mpr hne,
      fun w => by
        obtain ⟨⟨aw, sw⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) w
        have hsnz : algebraMap R S sw.1 ∈ nonZeroDivisors S :=
          mem_nonZeroDivisors_iff_right.mpr fun t ht => by
            obtain ⟨⟨at', st'⟩, rfl⟩ := IsLocalization.mk'_surjective M t
            have hm := congr_arg (· * algebraMap R S st'.1) ht
            dsimp only at hm
            rw [zero_mul, mul_assoc, mul_comm (algebraMap R S sw.1), ← mul_assoc, show IsLocalization.mk' S at' st' * algebraMap R S st'.1 = algebraMap R S at' from IsLocalization.mk'_spec S at' st', ← map_mul] at hm
            obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff M S (at' * sw.1)).mp hm
            have hu0 : u.1 * at' = 0 := mem_nonZeroDivisors_iff_right.mp sw.2 (u.1 * at')
              (by rwa [mul_assoc])
            have h0 : at' = 0 := mem_nonZeroDivisors_iff_left.mp (hM u.2) at' hu0
            simp [h0]
        refine ⟨(algebraMap R S aw, ⟨algebraMap R S sw.1, hsnz⟩), ?_⟩
        change IsLocalization.mk' (FractionRing R) aw sw * j (algebraMap R S sw.1) =
          j (algebraMap R S aw)
        rw [hcomp, hcomp, IsLocalization.mk'_spec],
      fun h => ⟨1, by rw [OneMemClass.coe_one, one_mul, one_mul]; exact hinj h⟩⟩
  obtain ⟨z, hz⟩ := (isIntegrallyClosed_iff (FractionRing R)).mp ‹IsIntegrallyClosed S›
    (hξ.tower_top (A := S))
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
  refine ⟨s.1, s.2, a, ?_⟩
  rw [← hz]; change _ * j (IsLocalization.mk' S a s) = _
  rw [← hcomp s.1, ← hcomp a, ← map_mul, IsLocalization.mk'_spec' S a s]

instance instIsIntegrallyClosedA₁ (k : Type u) [Field k] [CharZero k] :
    IsIntegrallyClosed (A₁ k) := by
  have hy_le : Submonoid.powers (yA₂ k) ≤ nonZeroDivisors (A₂ k) :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (yA₂_ne_zero k))
  have _ : IsIntegrallyClosed (Localization.Away (yA₂ k)) :=
    isIntegrallyClosed_of_isLocalization (R := A₂ k) (S := Localization.Away (yA₂ k)) (Submonoid.powers (yA₂ k)) hy_le
  have _ : IsIntegrallyClosed (Localization.Away (wA₁ k)) :=
    IsIntegrallyClosed.of_equiv (locA₂ToLocA₁ k).toRingEquiv
  rw [isIntegrallyClosed_iff (FractionRing (A₁ k))]
  intro ξ hξ
  let I : Ideal (A₁ k) :=
    { carrier := {b : A₁ k | ∃ a : A₁ k,
        algebraMap (A₁ k) (FractionRing (A₁ k)) b * ξ =
        algebraMap (A₁ k) (FractionRing (A₁ k)) a}
      add_mem' := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ =>
        ⟨a₁ + a₂, by rw [map_add, add_mul, h₁, h₂, map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c _ ⟨a, ha⟩ =>
        ⟨c * a, by simp only [smul_eq_mul, map_mul, mul_assoc, ha]⟩ }
  have hItop : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm_max, hIm⟩ := Ideal.exists_le_maximal I hne
    have _ : m.IsPrime := hm_max.isPrime
    by_cases hwm : wA₁ k ∈ m
    · rw [eq_mO_of_wA₁_mem m hwm] at hIm
      obtain ⟨s, hs, a, ha⟩ := mem_ideal_of_isIntegrallyClosed_loc
        (mO k).primeCompl (mO k).primeCompl_le_nonZeroDivisors
        (Localization.AtPrime (mO k)) hξ
      exact hs (hIm ⟨a, ha⟩)
    · have hw_le : Submonoid.powers (wA₁ k) ≤ nonZeroDivisors (A₁ k) :=
        Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (wA₁_ne_zero k))
      obtain ⟨_, ⟨n, rfl⟩, a, ha⟩ := mem_ideal_of_isIntegrallyClosed_loc
        (Submonoid.powers (wA₁ k)) hw_le (Localization.Away (wA₁ k)) hξ
      exact hwm (hm_max.isPrime.mem_of_pow_mem n (hIm ⟨a, ha⟩))
  obtain ⟨a, ha⟩ := (Ideal.eq_top_iff_one I).mp hItop
  exact ⟨a, by simpa using ha.symm⟩

instance instIsDedekindDomainA₁ (k : Type u) [Field k] [CharZero k] :
    IsDedekindDomain (A₁ k) := by
  have _ : IsDomain (Localization.Away (yA₂ k)) :=
    IsLocalization.isDomain_localization
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (yA₂_ne_zero k)))
  have hdd_y : IsDedekindDomain (Localization.Away (yA₂ k)) :=
    IsLocalization.isDedekindDomain (A₂ k)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (yA₂_ne_zero k))) _
  have hdim_of_eq : ∀ {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
      (_ : Ring.DimensionLEOne R₁) (e : R₁ ≃+* R₂), Ring.DimensionLEOne R₂ :=
    fun {R₁ R₂} _ _ hdim₁ e =>
    ⟨fun {q} hq0 _ => by
      let q' : Ideal R₁ := q.comap e.toRingHom
      have hq'0 : q' ≠ ⊥ := fun hb => hq0 (le_antisymm (fun z hz => by
        have htq : e.symm z ∈ q' := by change e (e.symm z) ∈ q; rwa [e.apply_symm_apply]
        rw [hb, Ideal.mem_bot] at htq
        rw [← e.apply_symm_apply z, htq, map_zero]; exact Ideal.zero_mem ⊥) bot_le)
      have hmax : q'.IsMaximal := hdim₁.1 hq'0 inferInstance
      have hmap : q = Ideal.map e.toRingHom q' := Ideal.ext fun z =>
        ⟨fun hz => by
          have hm : e.symm z ∈ q' := by change e (e.symm z) ∈ q; rwa [e.apply_symm_apply]
          simpa using Ideal.mem_map_of_mem e.toRingHom hm,
         fun hz => by
          obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hz
          exact hw⟩
      have _ : q'.IsPrime := hmax.isPrime
      exact Ideal.Quotient.maximal_of_isField _ <|
        (Ideal.quotientEquiv q' q e hmap).symm.toMulEquiv.isField
          ((Ideal.Quotient.maximal_ideal_iff_isField_quotient q').mp hmax)⟩
  have _ : Ring.DimensionLEOne (Localization.Away (wA₁ k)) :=
    hdim_of_eq hdd_y.toIsDedekindRing.toDimensionLEOne (locA₂ToLocA₁ k).toRingEquiv
  have _ : Ring.DimensionLEOne (A₁ k) := ⟨fun {p} hp0 hpp => by
    by_cases hwp : wA₁ k ∈ p
    · rw [eq_mO_of_wA₁_mem p hwp]; exact mO_isMaximal k
    · by_contra hnotmax
      obtain ⟨m, hm_max, hpm⟩ := Ideal.exists_le_maximal p hpp.ne_top
      have hlt : p < m := lt_of_le_of_ne hpm fun he => hnotmax (he ▸ hm_max)
      have _ : m.IsPrime := hm_max.isPrime
      by_cases hwm : wA₁ k ∈ m
      · rw [eq_mO_of_wA₁_mem m hwm] at hlt
        have hd0 : Disjoint ((mO k).primeCompl : Set (A₁ k)) (p : Set (A₁ k)) :=
          Set.disjoint_left.mpr fun _ hs hp' => hs (hlt.le hp')
        let p₀ := Ideal.map (algebraMap (A₁ k) (Localization.AtPrime (mO k))) p
        have _ : p₀.IsPrime :=
          IsLocalization.isPrime_of_isPrime_disjoint (mO k).primeCompl _ p hpp hd0
        have hp₀0 : p₀ ≠ ⊥ := fun hb => hp0 (le_antisymm (fun z hz => by
          have hz0 : algebraMap (A₁ k) (Localization.AtPrime (mO k)) z = 0 := by
            have hm : algebraMap (A₁ k) (Localization.AtPrime (mO k)) z ∈ p₀ :=
              Ideal.mem_map_of_mem _ hz
            rwa [hb, Ideal.mem_bot] at hm
          rw [IsLocalization.injective (Localization.AtPrime (mO k))
            (mO k).primeCompl_le_nonZeroDivisors (hz0.trans (map_zero _).symm)]
          exact Ideal.zero_mem _) bot_le)
        have _ : IsNoetherianRing (Localization.AtPrime (mO k)) :=
          IsLocalization.isNoetherianRing (mO k).primeCompl _ inferInstance
        have heq_max : p₀ = Ideal.map (algebraMap (A₁ k) (Localization.AtPrime (mO k))) (mO k) := by
          rw [Localization.AtPrime.map_eq_maximalIdeal]
          have hmax₀ : p₀.IsMaximal :=
            (by
              obtain ⟨x, hxp, hx0⟩ : ∃ x ∈ p₀, x ≠ 0 := by
                by_contra hall; push Not at hall
                exact hp₀0 (le_antisymm (fun x hx => Ideal.mem_bot.mpr (hall x hx)) bot_le)
              obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
                (R := Localization.AtPrime (mO k)) hx0 (irreducible_u_atMO k)
              have hun : n ≠ 0 := fun h0 => ‹p₀.IsPrime›.ne_top
                (Ideal.eq_top_of_isUnit_mem p₀ (by simpa [h0] using hxp) u.isUnit)
              have hu_mem : algebraMap (A₁ k) (Localization.AtPrime (mO k)) (uA₁ k) ∈ p₀ :=
                ‹p₀.IsPrime›.mem_of_pow_mem n (by
                  obtain ⟨v, hv⟩ := u.isUnit.exists_left_inv
                  have := p₀.mul_mem_left v hxp
                  rwa [← mul_assoc, hv, one_mul] at this)
              have hmax_le : IsLocalRing.maximalIdeal (Localization.AtPrime (mO k)) ≤ p₀ := by
                rw [maximalIdeal_atMO_eq_span_u, Ideal.span_le, Set.singleton_subset_iff]
                exact hu_mem
              exact (IsLocalRing.maximalIdeal.isMaximal _).eq_of_le ‹p₀.IsPrime›.ne_top hmax_le ▸
                IsLocalRing.maximalIdeal.isMaximal _)
          exact IsLocalRing.eq_maximalIdeal hmax₀
        have hc : p ≤ mO k ∧ mO k ≤ p := by
          refine ⟨hlt.le, fun z hz => ?_⟩
          have hm : algebraMap (A₁ k) (Localization.AtPrime (mO k)) z ∈ p₀ :=
            heq_max.symm ▸ Ideal.mem_map_of_mem _ hz
          obtain ⟨⟨a, s⟩, has⟩ := (IsLocalization.mem_map_algebraMap_iff (mO k).primeCompl _).mp hm
          have hprod : s.1 * z ∈ p := by
            have h1 := IsLocalization.injective (Localization.AtPrime (mO k))
              (mO k).primeCompl_le_nonZeroDivisors (show algebraMap _ _ (z * s.1) = algebraMap _ _ a.1 by rw [map_mul]; exact has)
            rw [mul_comm, h1]; exact a.2
          exact (hpp.mem_or_mem hprod).resolve_left fun hsp => s.2 (hlt.le hsp)
        exact hlt.not_ge hc.2
      · have hdp : Disjoint (Submonoid.powers (wA₁ k) : Set (A₁ k)) (p : Set (A₁ k)) :=
          Set.disjoint_left.mpr (by rintro _ ⟨N, rfl⟩ hmem; exact hwp (hpp.mem_of_pow_mem N hmem))
        have hdm : Disjoint (Submonoid.powers (wA₁ k) : Set (A₁ k)) (m : Set (A₁ k)) :=
          Set.disjoint_left.mpr (by rintro _ ⟨N, rfl⟩ hmem; exact hwm (hm_max.isPrime.mem_of_pow_mem N hmem))
        let pL := Ideal.map (algebraMap (A₁ k) (Localization.Away (wA₁ k))) p
        let mL := Ideal.map (algebraMap (A₁ k) (Localization.Away (wA₁ k))) m
        have _ : pL.IsPrime :=
          IsLocalization.isPrime_of_isPrime_disjoint _ _ p hpp hdp
        have _ : mL.IsPrime :=
          IsLocalization.isPrime_of_isPrime_disjoint _ _ m inferInstance hdm
        have hwinj := IsLocalization.injective (Localization.Away (wA₁ k))
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (wA₁_ne_zero k)))
        have hpL0 : pL ≠ ⊥ := fun hb => hp0 (le_antisymm (fun z hz => by
          have hm : algebraMap (A₁ k) (Localization.Away (wA₁ k)) z ∈ pL :=
            Ideal.mem_map_of_mem _ hz
          rw [hb, Ideal.mem_bot] at hm
          rw [hwinj (hm.trans (map_zero _).symm)]; exact Ideal.zero_mem _) bot_le)
        have _ : Ring.DimensionLEOne (Localization.Away (wA₁ k)) :=
          ⟨fun {q} hq0 _ => by
            let e := (locA₂ToLocA₁ k).toRingEquiv
            have hqc0 : q.comap e.toRingHom ≠ ⊥ := fun hb => hq0 (le_antisymm (fun y hy => by
              obtain ⟨x, rfl⟩ := e.surjective y
              have : x ∈ (⊥ : Ideal _) := hb ▸ hy
              rw [Ideal.mem_bot.mp this, map_zero]; exact Ideal.mem_bot.mpr rfl) bot_le)
            have hcm : (q.comap e.toRingHom).IsMaximal :=
              have hdd : IsDedekindDomain (Localization.Away (yA₂ k)) :=
                IsLocalization.isDedekindDomain (A₂ k)
                  (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (yA₂_ne_zero k))) _
              @Ring.DimensionLEOne.maximalOfPrime _ _ hdd.toIsDedekindRing.toDimensionLEOne _
                hqc0 (q.comap_isPrime e.toRingHom)
            refine Ideal.isMaximal_iff.mpr ⟨fun h1 => ‹q.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem q h1 isUnit_one),
              fun J y hqJ hyq hyJ => ?_⟩
            obtain ⟨x, rfl⟩ := e.surjective y
            have h1 : (1 : Localization.Away (yA₂ k)) ∈ J.comap e.toRingHom :=
              (Ideal.isMaximal_iff.mp hcm).2 (J.comap e.toRingHom) x
                (fun z hz => hqJ hz) hyq hyJ
            simpa only [Ideal.mem_comap, map_one] using h1⟩
        have heqL : pL = mL := (Ring.DimensionLEOne.maximalOfPrime hpL0 inferInstance).eq_of_le
          ‹mL.IsPrime›.ne_top (Ideal.map_mono hlt.le)
        refine hlt.not_ge fun z hz => ?_
        have hm : algebraMap (A₁ k) (Localization.Away (wA₁ k)) z ∈ pL :=
          heqL.symm ▸ Ideal.mem_map_of_mem _ hz
        obtain ⟨⟨a, _, N, rfl⟩, has⟩ :=
          (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (wA₁ k)) _).mp hm
        have hprod : (wA₁ k) ^ N * z ∈ p := by
          rw [mul_comm, show z * (wA₁ k) ^ N = a.1 from hwinj (by rw [map_mul]; exact has)]; exact a.2
        exact (hpp.mem_or_mem hprod).resolve_left fun hwn => hwp (hpp.mem_of_pow_mem N hwn)⟩
  exact (isDedekindDomain_iff (A₁ k) (FractionRing (A₁ k))).mpr
    ⟨inferInstance, inferInstance, inferInstance,
      fun hx => IsIntegrallyClosed.algebraMap_eq_of_integral hx⟩

lemma poleOrd_le_of_mul_wA₁_pow_mem {k : Type u} [Field k] [CharZero k]
    (α : A₂ k) (m : ℕ) (z : A₁ k)
    (hz : locA₂ToLocA₁ k (algebraMap (A₂ k) _ α) *
      algebraMap (A₁ k) _ ((wA₁ k) ^ m) = algebraMap (A₁ k) _ z) :
    poleOrd α ≤ 3 * m := by
  classical
  let R₀ := Localization.AtPrime (mO k)
  let v := IsDiscreteValuationRing.addVal R₀
  let u₀ : R₀ := algebraMap (A₁ k) R₀ (uA₁ k)
  let w₀ : R₀ := algebraMap (A₁ k) R₀ (wA₁ k)
  have hu_val : v u₀ = 1 := IsDiscreteValuationRing.addVal_uniformizer (irreducible_u_atMO k)
  have h1uw_unit : IsUnit (algebraMap (A₁ k) R₀ (1 + uA₁ k * wA₁ k)) :=
    (isUnit_one_add_uw k).map _
  have hw_val : v w₀ = 3 := by
    have hrel := congr_arg (fun r : A₁ k => v (algebraMap (A₁ k) R₀ r)) (wA₁_rel k)
    simp only [map_mul, map_pow] at hrel
    rw [IsDiscreteValuationRing.addVal_mul,
      show IsDiscreteValuationRing.addVal R₀
          (algebraMap (A₁ k) R₀ (1 + uA₁ k * wA₁ k)) = 0 from
        h1uw_unit.unit_spec ▸ IsDiscreteValuationRing.addVal_eq_zero_of_unit (R := R₀) h1uw_unit.unit, add_zero,
      IsDiscreteValuationRing.addVal_pow, hu_val, nsmul_eq_mul, mul_one] at hrel
    exact hrel
  have hpoly_val : ∀ (P : Polynomial k) (d : ℕ), P ≠ 0 → P.natDegree ≤ d →
      v (∑ i ∈ Finset.range (d + 1),
        algebraMap k R₀ (P.coeff i) * u₀ ^ i * w₀ ^ (d - i)) =
      ((3 * d - 2 * P.natDegree : ℕ) : ℕ∞) := fun P d hP0 hPd => by
    let n := P.natDegree
    have hterm_n : v (algebraMap k R₀ (P.coeff n) * u₀ ^ n * w₀ ^ (d - n)) =
        ((3 * d - 2 * n : ℕ) : ℕ∞) := by
      have hc : IsUnit (algebraMap k R₀ (P.coeff n)) :=
        (Ne.isUnit (show P.coeff n ≠ 0 from Polynomial.leadingCoeff_ne_zero.mpr hP0)).map _
      rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
        show IsDiscreteValuationRing.addVal R₀ (algebraMap k R₀ (P.coeff n)) = 0 from
          hc.unit_spec ▸ IsDiscreteValuationRing.addVal_eq_zero_of_unit (R := R₀) hc.unit, zero_add,
        IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow,
        hu_val, hw_val, nsmul_eq_mul, nsmul_eq_mul]
      norm_cast; omega
    have hrest : ((3 * d - 2 * n + 1 : ℕ) : ℕ∞) ≤
        v (∑ i ∈ (Finset.range (d + 1)).erase n,
          algebraMap k R₀ (P.coeff i) * u₀ ^ i * w₀ ^ (d - i)) := by
      have hsum_le : ∀ (S : Finset ℕ) (fn : ℕ → R₀) (B : ℕ∞),
          (∀ i ∈ S, B ≤ v (fn i)) → B ≤ v (∑ i ∈ S, fn i) := fun S fn B =>
        Finset.induction_on S (fun _ => by simp) fun a S ha ih hB => by
          rw [Finset.sum_insert ha]
          exact le_trans (le_min (hB a (Finset.mem_insert_self a S))
            (ih fun i hi => hB i (Finset.mem_insert_of_mem hi))) (v.map_add _ _)
      refine hsum_le _ _ _ fun i hi => ?_
      rw [Finset.mem_erase, Finset.mem_range] at hi
      by_cases hci : P.coeff i = 0
      · simp [hci]
      · have hilt : i < n := lt_of_le_of_ne (Polynomial.le_natDegree_of_ne_zero hci) hi.1
        have hc : IsUnit (algebraMap k R₀ (P.coeff i)) := (Ne.isUnit hci).map _
        rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
          show IsDiscreteValuationRing.addVal R₀ (algebraMap k R₀ (P.coeff i)) = 0 from
            hc.unit_spec ▸ IsDiscreteValuationRing.addVal_eq_zero_of_unit (R := R₀) hc.unit, zero_add,
          IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow,
          hu_val, hw_val, nsmul_eq_mul, nsmul_eq_mul]
        norm_cast; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega) : n ∈ Finset.range (d + 1))]
    have hlt_v : v (algebraMap k R₀ (P.coeff n) * u₀ ^ n * w₀ ^ (d - n)) <
        v (∑ i ∈ (Finset.range (d + 1)).erase n,
          algebraMap k R₀ (P.coeff i) * u₀ ^ i * w₀ ^ (d - i)) := by
      rw [hterm_n]; exact lt_of_lt_of_le (by norm_cast; omega) hrest
    rw [AddValuation.map_add_of_distinct_val v hlt_v.ne, min_eq_left hlt_v.le, hterm_n]
  obtain ⟨⟨a, b⟩, hab⟩ := (A₂Decomp k).symm.surjective α
  have hα : α = Polynomial.aeval (xA₂ k) a + Polynomial.aeval (xA₂ k) b * yA₂ k := hab.symm
  have hdecomp : A₂Decomp k α = (a, b) := by rw [← hab, (A₂Decomp k).apply_symm_apply]
  let D : ℕ := a.natDegree + b.natDegree + 1
  have hpoly_loc : ∀ (P : Polynomial k) (d : ℕ), P.natDegree ≤ d →
      locA₂ToLocA₁ k (algebraMap (A₂ k) _ (Polynomial.aeval (xA₂ k) P)) *
        algebraMap (A₁ k) _ ((wA₁ k) ^ d) =
      algebraMap (A₁ k) _ (∑ i ∈ Finset.range (d + 1),
        algebraMap k (A₁ k) (P.coeff i) * (uA₁ k) ^ i * (wA₁ k) ^ (d - i)) := fun P d hPd => by
    have hx_im : locA₂ToLocA₁ k (algebraMap (A₂ k) _ (xA₂ k)) =
        algebraMap (A₁ k) _ (uA₁ k) * IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k) := locA₂ToLocA₁_x k
    conv_lhs => rw [Polynomial.as_sum_range' P (d + 1) (by omega)]
    simp only [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow,
      show (locA₂ToLocA₁ k) (algebraMap (A₂ k) (Localization.Away (yA₂ k))
          (algebraMap k (A₂ k) (P.coeff i))) =
        algebraMap k (Localization.Away (wA₁ k)) (P.coeff i) from
        (locA₂ToLocA₁ k).commutes (P.coeff i),
      hx_im, mul_pow, mul_assoc, mul_assoc]
    have hwinv : (IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k)) ^ i *
        algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ d) =
        algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ (d - i)) := by
      have hd : d = i + (d - i) := by omega
      have hmul1 : IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k) *
          algebraMap (A₁ k) (Localization.Away (wA₁ k)) (wA₁ k) = 1 := by
        rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (S := Localization.Away (wA₁ k)) (wA₁ k)
      calc (IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k)) ^ i *
              algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ d)
          = (IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k) *
              algebraMap (A₁ k) (Localization.Away (wA₁ k)) (wA₁ k)) ^ i *
              algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ (d - i)) := by
            conv_lhs => rw [hd, pow_add, map_mul, map_pow]
            ring
        _ = algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ (d - i)) := by
            rw [hmul1, one_pow, one_mul]
    rw [hwinv, ← map_pow, ← map_mul,
      show algebraMap k (Localization.Away (wA₁ k)) (P.coeff i) =
        algebraMap (A₁ k) (Localization.Away (wA₁ k)) (algebraMap k (A₁ k) (P.coeff i)) from rfl,
      ← map_mul, mul_assoc]
  have hy_im : locA₂ToLocA₁ k (algebraMap (A₂ k) _ (yA₂ k)) =
      IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k) := locA₂ToLocA₁_y k
  let Sa : A₁ k := ∑ i ∈ Finset.range (D + 1),
    algebraMap k (A₁ k) (a.coeff i) * (uA₁ k) ^ i * (wA₁ k) ^ (D - i)
  let Sb : A₁ k := ∑ i ∈ Finset.range (D - 1 + 1),
    algebraMap k (A₁ k) (b.coeff i) * (uA₁ k) ^ i * (wA₁ k) ^ (D - 1 - i)
  have hcomb : (Sa + Sb) * (wA₁ k) ^ m = z * (wA₁ k) ^ D := by
    apply IsLocalization.injective (Localization.Away (wA₁ k))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (wA₁_ne_zero k)))
    have hb_term : locA₂ToLocA₁ k (algebraMap (A₂ k) _ (Polynomial.aeval (xA₂ k) b * yA₂ k)) *
        algebraMap (A₁ k) _ ((wA₁ k) ^ D) = algebraMap (A₁ k) _ Sb := by
      rw [map_mul, map_mul, hy_im, mul_assoc]
      have hw1 : IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k) *
          algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ D) =
          algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ (D - 1)) := by
        have hD : D = (D - 1) + 1 := by omega
        have hm1 := IsLocalization.Away.mul_invSelf (S := Localization.Away (wA₁ k)) (wA₁ k)
        calc IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k) *
                algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ D)
            = algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ (D - 1)) *
                (algebraMap (A₁ k) (Localization.Away (wA₁ k)) (wA₁ k) *
                  IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k)) := by
              conv_lhs => rw [hD, pow_succ, map_mul]
              ring
          _ = algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ (D - 1)) := by
              rw [hm1, mul_one]
      rw [hw1]; exact hpoly_loc b (D - 1) (by omega)
    calc algebraMap (A₁ k) _ ((Sa + Sb) * (wA₁ k) ^ m)
        = (algebraMap (A₁ k) _ Sa + algebraMap (A₁ k) _ Sb) *
            algebraMap (A₁ k) _ ((wA₁ k) ^ m) := by simp [map_mul, map_add]
      _ = locA₂ToLocA₁ k (algebraMap (A₂ k) _ α) * algebraMap (A₁ k) _ ((wA₁ k) ^ m) *
            algebraMap (A₁ k) _ ((wA₁ k) ^ D) := by
          rw [← hpoly_loc a D (by omega), ← hb_term, hα, map_add, map_add]; ring
      _ = algebraMap (A₁ k) _ (z * (wA₁ k) ^ D) := by rw [hz, map_mul]
  have hval_eq := congr_arg (fun r : A₁ k => v (algebraMap (A₁ k) R₀ r)) hcomb
  simp only [map_mul, map_pow] at hval_eq
  rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow, hw_val, map_add]
    at hval_eq
  have hSa_val : a ≠ 0 → v (algebraMap (A₁ k) R₀ Sa) = ((3 * D - 2 * a.natDegree : ℕ) : ℕ∞) :=
    fun ha0 => by
      rw [← hpoly_val a D ha0 (by omega)]; congr 1
      dsimp only [Sa]; rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, map_pow, map_pow]; rfl
  have hSb_val : b ≠ 0 →
      v (algebraMap (A₁ k) R₀ Sb) = ((3 * (D - 1) - 2 * b.natDegree : ℕ) : ℕ∞) :=
    fun hb0 => by
      rw [← hpoly_val b (D - 1) hb0 (by omega)]; congr 1
      dsimp only [Sb]; rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, map_pow, map_pow]; rfl
  rw [poleOrd, hdecomp]; dsimp only
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  · rw [if_pos ha0, if_pos hb0, max_self]; exact Nat.zero_le _
  · have hSa0 : Sa = 0 := Finset.sum_eq_zero fun i _ => by
      rw [ha0, Polynomial.coeff_zero, map_zero, zero_mul, zero_mul]
    rw [hSa0, (algebraMap (A₁ k) R₀).map_zero, zero_add, hSb_val hb0] at hval_eq
    have hge : ((3 * D : ℕ) : ℕ∞) ≤
        (((3 * (D - 1) - 2 * b.natDegree) + m * 3 : ℕ) : ℕ∞) := by
      have hm3 : m • (3 : ℕ∞) = ((m * 3 : ℕ) : ℕ∞) := by
        rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [Nat.cast_add, ← hm3, hval_eq]
      exact le_add_left (by rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_comm])
    have hge' : 3 * D ≤ (3 * (D - 1) - 2 * b.natDegree) + m * 3 :=
      ENat.natCast_le_natCast.mp hge
    rw [if_pos ha0, if_neg hb0, max_eq_right (Nat.zero_le _)]; omega
  · have hSb0 : Sb = 0 := Finset.sum_eq_zero fun i _ => by
      rw [hb0, Polynomial.coeff_zero, map_zero, zero_mul, zero_mul]
    rw [hSb0, (algebraMap (A₁ k) R₀).map_zero, add_zero, hSa_val ha0] at hval_eq
    have hge : ((3 * D : ℕ) : ℕ∞) ≤ (((3 * D - 2 * a.natDegree) + m * 3 : ℕ) : ℕ∞) := by
      have hm3 : m • (3 : ℕ∞) = ((m * 3 : ℕ) : ℕ∞) := by
        rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [Nat.cast_add, ← hm3, hval_eq]
      exact le_add_left (by rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_comm])
    have hge' : 3 * D ≤ (3 * D - 2 * a.natDegree) + m * 3 :=
      ENat.natCast_le_natCast.mp hge
    rw [if_neg ha0, if_pos hb0, max_eq_left (Nat.zero_le _)]; omega
  · have hne : v (algebraMap (A₁ k) R₀ Sa) ≠ v (algebraMap (A₁ k) R₀ Sb) := by
      rw [hSa_val ha0, hSb_val hb0]; intro he
      have : 3 * D - 2 * a.natDegree = 3 * (D - 1) - 2 * b.natDegree := by exact_mod_cast he
      omega
    rw [AddValuation.map_add_of_distinct_val v hne, hSa_val ha0, hSb_val hb0] at hval_eq
    have hge' : 3 * D ≤
        min (3 * D - 2 * a.natDegree) (3 * (D - 1) - 2 * b.natDegree) + m * 3 := by
      let m₁ : ℕ := 3 * D - 2 * a.natDegree
      let m₂ : ℕ := 3 * (D - 1) - 2 * b.natDegree
      have hmc : min (m₁ : ℕ∞) (m₂ : ℕ∞) = ((min m₁ m₂ : ℕ) : ℕ∞) := by
        rcases le_total m₁ m₂ with hle | hle
        · rw [min_eq_left hle, min_eq_left (ENat.natCast_le_natCast.mpr hle)]
        · rw [min_eq_right hle, min_eq_right (ENat.natCast_le_natCast.mpr hle)]
      have hm3 : m • (3 : ℕ∞) = ((m * 3 : ℕ) : ℕ∞) := by
        rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      have hge : ((3 * D : ℕ) : ℕ∞) ≤ ((min m₁ m₂ + m * 3 : ℕ) : ℕ∞) := by
        rw [Nat.cast_add, ← hmc, ← hm3, hval_eq]; exact le_add_left (by rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_comm])
      exact ENat.natCast_le_natCast.mp hge
    rw [if_neg ha0, if_neg hb0, max_le_iff]; omega

/-! ### Section 2: The normal affine elliptic cone `X = Spec (RCone k)` -/

noncomputable def x₀Raw (k : Type u) [Field k] : Polynomial (A₂ k) :=
  Polynomial.C (xA₂ k) * Polynomial.X

noncomputable def y₀Raw (k : Type u) [Field k] : Polynomial (A₂ k) :=
  Polynomial.C (yA₂ k) * Polynomial.X

noncomputable def z₀Raw (k : Type u) [Field k] : Polynomial (A₂ k) :=
  Polynomial.X

noncomputable def RCone (k : Type u) [Field k] : Subalgebra k (Polynomial (A₂ k)) :=
  Algebra.adjoin k ({x₀Raw k, y₀Raw k, z₀Raw k} : Set (Polynomial (A₂ k)))

noncomputable instance instCommRingRCone (k : Type u) [Field k] : CommRing (RCone k) :=
  Subalgebra.toCommRing (RCone k)

noncomputable instance instAlgebraRCone (k : Type u) [Field k] : Algebra k (RCone k) :=
  Subalgebra.algebra (RCone k)

noncomputable def x₀R (k : Type u) [Field k] : RCone k :=
  ⟨x₀Raw k, Algebra.subset_adjoin (by simp)⟩

noncomputable def y₀R (k : Type u) [Field k] : RCone k :=
  ⟨y₀Raw k, Algebra.subset_adjoin (by simp)⟩

noncomputable def z₀R (k : Type u) [Field k] : RCone k :=
  ⟨z₀Raw k, Algebra.subset_adjoin (by simp)⟩

def rConeι (k : Type u) [Field k] : RCone k →+* Polynomial (A₂ k) where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma cone_rel (k : Type u) [Field k] :
    (y₀R k) ^ 2 * z₀R k = (x₀R k) ^ 3 - x₀R k * (z₀R k) ^ 2 := by
  apply Subtype.ext
  change (y₀Raw k) ^ 2 * z₀Raw k = (x₀Raw k) ^ 3 - x₀Raw k * (z₀Raw k) ^ 2
  dsimp [x₀Raw, y₀Raw, z₀Raw]
  have h := congr_arg (Polynomial.C : A₂ k →+* Polynomial (A₂ k)) (yA₂_sq k)
  simp only [map_sub, map_pow] at h
  linear_combination Polynomial.X ^ 3 * h

instance instFiniteTypeRCone (k : Type u) [Field k] : Algebra.FiniteType k (RCone k) := by
  let gen : Fin 3 → RCone k := ![x₀R k, y₀R k, z₀R k]
  let S : Finset (RCone k) := (Set.finite_range gen).toFinset
  have hS : (S : Set (RCone k)) = Set.range gen := Set.Finite.coe_toFinset _
  let A : Subalgebra k (RCone k) := Algebra.adjoin k (S : Set (RCone k))
  let B : Subalgebra k (Polynomial (A₂ k)) := A.map (RCone k).val
  have hle : RCone k ≤ B := Algebra.adjoin_le fun g hg => by
    rcases hg with rfl | rfl | rfl
    · exact ⟨x₀R k, Algebra.subset_adjoin (hS ▸ ⟨0, rfl⟩), rfl⟩
    · exact ⟨y₀R k, Algebra.subset_adjoin (hS ▸ ⟨1, rfl⟩), rfl⟩
    · exact ⟨z₀R k, Algebra.subset_adjoin (hS ▸ ⟨2, rfl⟩), rfl⟩
  refine ⟨⟨S, top_unique fun r _ => ?_⟩⟩
  obtain ⟨r', hr', heq⟩ := hle r.2
  have hrr : r' = r := Subtype.ext heq
  exact hrr ▸ hr'

instance instNoetherianRCone (k : Type u) [Field k] : IsNoetherianRing (RCone k) :=
  Algebra.FiniteType.isNoetherianRing k (RCone k)

lemma mem_RCone_of_poleOrd_le {k : Type u} [Field k] (α : A₂ k) (m : ℕ)
    (h : poleOrd α ≤ 3 * m) : Polynomial.C α * Polynomial.X ^ m ∈ RCone k := by
  have hx_pow : ∀ (i d : ℕ), 2 * i ≤ 3 * d →
      Polynomial.C ((xA₂ k) ^ i) * Polynomial.X ^ d ∈ RCone k := fun i d hid => by
    let q := i / 3
    let s := i % 3
    have hi : i = 3 * q + s := by omega
    have hx3 : Polynomial.C ((xA₂ k) ^ 3) * Polynomial.X ^ 2 ∈ RCone k := by
      have heq : Polynomial.C ((xA₂ k) ^ 3) * Polynomial.X ^ 2 =
          (y₀Raw k) ^ 2 + x₀Raw k * z₀Raw k := by
        dsimp [x₀Raw, y₀Raw, z₀Raw]
        rw [map_pow]
        have hy := congr_arg (Polynomial.C : A₂ k →+* Polynomial (A₂ k)) (yA₂_sq k)
        simp only [map_sub, map_pow] at hy
        linear_combination -Polynomial.X ^ 2 * hy
      rw [heq]
      exact (RCone k).add_mem ((RCone k).pow_mem (y₀R k).2 2)
        ((RCone k).mul_mem (x₀R k).2 (z₀R k).2)
    have hfac : Polynomial.C ((xA₂ k) ^ i) * Polynomial.X ^ d =
        (Polynomial.C ((xA₂ k) ^ 3) * Polynomial.X ^ 2) ^ q *
        (x₀Raw k) ^ s * (z₀Raw k) ^ (d - (2 * q + s)) := by
      have hxp : Polynomial.C ((xA₂ k) ^ i) =
          Polynomial.C (xA₂ k) ^ (3 * q) * Polynomial.C (xA₂ k) ^ s := by
        rw [hi, pow_add, map_mul, map_pow, map_pow]
      have hzp : (Polynomial.X : Polynomial (A₂ k)) ^ d =
          (Polynomial.X ^ 2) ^ q * Polynomial.X ^ s * Polynomial.X ^ (d - (2 * q + s)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      rw [hxp, hzp, pow_mul, ← map_pow]; dsimp [x₀Raw, z₀Raw]; ring
    rw [hfac]
    exact (RCone k).mul_mem
      ((RCone k).mul_mem ((RCone k).pow_mem hx3 q) ((RCone k).pow_mem (x₀R k).2 s))
      ((RCone k).pow_mem (z₀R k).2 _)
  have hpoly_x : ∀ (P : Polynomial k) (d : ℕ), (P ≠ 0 → 2 * P.natDegree ≤ 3 * d) →
      Polynomial.C (Polynomial.aeval (xA₂ k) P) * Polynomial.X ^ d ∈ RCone k := fun P d hPd => by
    by_cases hP0 : P = 0
    · simp [hP0]
    · rw [P.as_sum_range]
      simp only [map_sum, Finset.sum_mul]
      refine (RCone k).sum_mem fun i _ => ?_
      by_cases hci : P.coeff i = 0
      · simp [hci]
      · have hi_le : i ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hci
        have _ := hPd hP0
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, map_mul, mul_assoc]
        exact (RCone k).mul_mem ((RCone k).algebraMap_mem (P.coeff i)) (hx_pow i d (by omega))
  set a := (A₂Decomp k α).1
  set b := (A₂Decomp k α).2
  have hα : α = Polynomial.aeval (xA₂ k) a + Polynomial.aeval (xA₂ k) b * yA₂ k := by
    change α = (A₂Decomp k).symm (a, b); exact ((A₂Decomp k).symm_apply_apply α).symm
  classical
  have hmax : (if a = 0 then 0 else 2 * a.natDegree) ≤ 3 * m ∧
      (if b = 0 then 0 else 2 * b.natDegree + 3) ≤ 3 * m := by
    unfold poleOrd at h; convert max_le_iff.mp h
  rw [hα, map_add, add_mul]
  refine (RCone k).add_mem (hpoly_x a m fun ha => by simpa [ha] using hmax.1) ?_
  by_cases hb0 : b = 0
  · simp [hb0]
  · have hb_le : 2 * b.natDegree + 3 ≤ 3 * m := by simpa [hb0] using hmax.2
    have hfac : Polynomial.C (Polynomial.aeval (xA₂ k) b * yA₂ k) * Polynomial.X ^ m =
        (Polynomial.C (Polynomial.aeval (xA₂ k) b) * Polynomial.X ^ (m - 1)) * y₀Raw k := by
      rw [show m = (m - 1) + 1 by omega, pow_succ, map_mul]; dsimp [y₀Raw]; ring
    rw [hfac]
    exact (RCone k).mul_mem (hpoly_x b (m - 1) fun _ => by omega) (y₀R k).2

noncomputable def polyA₂ToPolyLocA₁ (k : Type u) [Field k] [CharZero k] :
    Polynomial (A₂ k) →ₐ[k] Polynomial (Localization.Away (wA₁ k)) :=
  Polynomial.aevalTower
    ((Polynomial.CAlgHom.comp (locA₂ToLocA₁ k).toAlgHom).comp (IsScalarTower.toAlgHom k (A₂ k) _))
    (Polynomial.C (algebraMap (A₁ k) _ (wA₁ k)) * Polynomial.X)

lemma polyA₂ToPolyLocA₁_apply (k : Type u) [Field k] [CharZero k] (P : Polynomial (A₂ k)) :
    polyA₂ToPolyLocA₁ k P = ∑ m ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (locA₂ToLocA₁ k (algebraMap (A₂ k) _ (P.coeff m)) *
        algebraMap (A₁ k) _ ((wA₁ k) ^ m)) * Polynomial.X ^ m := by
  conv_lhs => rw [P.as_sum_range]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    polyA₂ToPolyLocA₁, Polynomial.aevalTower_C, Polynomial.aevalTower_X]
  simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, IsScalarTower.coe_toAlgHom',
    mul_pow, ← mul_assoc, ← map_pow, ← map_mul]; rfl

noncomputable def rConeToPolyA₁ (k : Type u) [Field k] [CharZero k] :
    RCone k →ₐ[k] Polynomial (A₁ k) := by
  let mapAlg := Polynomial.mapAlgHom
    (IsScalarTower.toAlgHom k (A₁ k) (Localization.Away (wA₁ k)))
  have hinj : Function.Injective mapAlg :=
    Polynomial.map_injective _ (IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (wA₁_ne_zero k))))
  have hmem : ∀ r : RCone k, polyA₂ToPolyLocA₁ k r.1 ∈ mapAlg.range := fun ⟨p, hp⟩ => by
    exact Algebra.adjoin_induction (p := fun p _ => polyA₂ToPolyLocA₁ k p ∈ mapAlg.range)
      (fun g hg => by
        rcases hg with rfl | rfl | rfl
        · refine ⟨Polynomial.C (uA₁ k) * Polynomial.X, ?_⟩
          have hx := locA₂ToLocA₁_x k
          have hw := IsLocalization.Away.mul_invSelf (S := Localization.Away (wA₁ k)) (wA₁ k)
          change Polynomial.map (algebraMap (A₁ k) _) (Polynomial.C (uA₁ k) * Polynomial.X) =
            polyA₂ToPolyLocA₁ k (Polynomial.C (xA₂ k) * Polynomial.X)
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_mul,
            polyA₂ToPolyLocA₁, Polynomial.aevalTower_C, Polynomial.aevalTower_X]
          simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, IsScalarTower.coe_toAlgHom']
          change _ = Polynomial.C (locA₂ToLocA₁ k _) * _
          rw [hx, ← mul_assoc, ← map_mul,
            mul_assoc (algebraMap (A₁ k) _ (uA₁ k)),
            mul_comm (IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k)), hw, mul_one]
        · refine ⟨Polynomial.X, ?_⟩
          have hy := locA₂ToLocA₁_y k
          have hw := IsLocalization.Away.mul_invSelf (S := Localization.Away (wA₁ k)) (wA₁ k)
          change Polynomial.map (algebraMap (A₁ k) _) Polynomial.X =
            polyA₂ToPolyLocA₁ k (Polynomial.C (yA₂ k) * Polynomial.X)
          rw [Polynomial.map_X, map_mul, polyA₂ToPolyLocA₁, Polynomial.aevalTower_C,
            Polynomial.aevalTower_X]
          simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, IsScalarTower.coe_toAlgHom']
          change _ = Polynomial.C (locA₂ToLocA₁ k _) * _
          rw [hy, ← mul_assoc, ← map_mul, mul_comm (IsLocalization.Away.invSelf _), hw, map_one, one_mul]
        · refine ⟨Polynomial.C (wA₁ k) * Polynomial.X, ?_⟩
          change Polynomial.map (algebraMap (A₁ k) _) (Polynomial.C (wA₁ k) * Polynomial.X) =
            polyA₂ToPolyLocA₁ k Polynomial.X
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
            polyA₂ToPolyLocA₁, Polynomial.aevalTower_X])
      (fun c => ⟨algebraMap k _ c, (AlgHom.commutes mapAlg c).trans
        (AlgHom.commutes (polyA₂ToPolyLocA₁ k) c).symm⟩)
      (fun _ _ _ _ h1 h2 => by rw [map_add]; exact mapAlg.range.add_mem h1 h2)
      (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact mapAlg.range.mul_mem h1 h2) hp
  exact (AlgEquiv.ofInjective mapAlg hinj).symm.toAlgHom.comp
    (AlgHom.codRestrict ((polyA₂ToPolyLocA₁ k).comp (RCone k).val) mapAlg.range hmem)

lemma map_rConeToPolyA₁ (k : Type u) [Field k] [CharZero k] (r : RCone k) :
    Polynomial.map (algebraMap (A₁ k) (Localization.Away (wA₁ k))) (rConeToPolyA₁ k r) =
      polyA₂ToPolyLocA₁ k r.1 := by
  let mapAlg := Polynomial.mapAlgHom
    (IsScalarTower.toAlgHom k (A₁ k) (Localization.Away (wA₁ k)))
  have hinj : Function.Injective mapAlg :=
    Polynomial.map_injective _ (IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (wA₁_ne_zero k))))
  exact congr_arg Subtype.val ((AlgEquiv.ofInjective mapAlg hinj).apply_symm_apply _)

lemma rConeToPolyA₁_x₀ (k : Type u) [Field k] [CharZero k] :
    rConeToPolyA₁ k (x₀R k) = Polynomial.C (uA₁ k) * Polynomial.X := by
  apply Polynomial.map_injective (algebraMap (A₁ k) (Localization.Away (wA₁ k)))
    (IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (wA₁_ne_zero k))))
  rw [map_rConeToPolyA₁, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  change polyA₂ToPolyLocA₁ k (Polynomial.C (xA₂ k) * Polynomial.X) = _
  rw [map_mul, polyA₂ToPolyLocA₁, Polynomial.aevalTower_C, Polynomial.aevalTower_X]
  simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, IsScalarTower.coe_toAlgHom']
  change Polynomial.C (locA₂ToLocA₁ k _) * _ = _
  rw [locA₂ToLocA₁_x k, ← mul_assoc, ← map_mul, mul_assoc,
    mul_comm (IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k)), IsLocalization.Away.mul_invSelf, mul_one]

lemma rConeToPolyA₁_y₀ (k : Type u) [Field k] [CharZero k] :
    rConeToPolyA₁ k (y₀R k) = Polynomial.X := by
  apply Polynomial.map_injective (algebraMap (A₁ k) (Localization.Away (wA₁ k)))
    (IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (wA₁_ne_zero k))))
  rw [map_rConeToPolyA₁]
  rw [Polynomial.map_X]
  change polyA₂ToPolyLocA₁ k (Polynomial.C (yA₂ k) * Polynomial.X) = Polynomial.X
  rw [map_mul, polyA₂ToPolyLocA₁, Polynomial.aevalTower_C, Polynomial.aevalTower_X]
  simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, IsScalarTower.coe_toAlgHom']
  change Polynomial.C (locA₂ToLocA₁ k _) * _ = _
  rw [locA₂ToLocA₁_y k, ← mul_assoc, ← map_mul,
    mul_comm (IsLocalization.Away.invSelf (S := Localization.Away (wA₁ k)) (wA₁ k)), IsLocalization.Away.mul_invSelf,
    map_one, one_mul]

lemma rConeToPolyA₁_z₀ (k : Type u) [Field k] [CharZero k] :
    rConeToPolyA₁ k (z₀R k) = Polynomial.C (wA₁ k) * Polynomial.X := by
  apply Polynomial.map_injective (algebraMap (A₁ k) (Localization.Away (wA₁ k)))
    (IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (wA₁_ne_zero k))))
  rw [map_rConeToPolyA₁]; simp [z₀R, z₀Raw, polyA₂ToPolyLocA₁]

lemma coeff_polyA₂ToPolyLocA₁ (k : Type u) [Field k] [CharZero k]
    (P : Polynomial (A₂ k)) (m : ℕ) :
    (polyA₂ToPolyLocA₁ k P).coeff m =
      locA₂ToLocA₁ k (algebraMap (A₂ k) _ (P.coeff m)) *
        algebraMap (A₁ k) _ ((wA₁ k) ^ m) := by
  rw [polyA₂ToPolyLocA₁_apply]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, map_zero, zero_mul]

lemma polyA₂ToPolyLocA₁_injective (k : Type u) [Field k] [CharZero k] :
    Function.Injective (polyA₂ToPolyLocA₁ k) := fun P Q hPQ => by
  ext m
  have hm := congr_arg (fun R : Polynomial (Localization.Away (wA₁ k)) => R.coeff m) hPQ
  rw [coeff_polyA₂ToPolyLocA₁, coeff_polyA₂ToPolyLocA₁] at hm
  have hwm_ne : algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ m) ≠ 0 := fun h0 =>
    pow_ne_zero m (wA₁_ne_zero k) (IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (wA₁_ne_zero k)))
      (h0.trans (map_zero _).symm))
  exact IsLocalization.injective (Localization.Away (yA₂ k))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (yA₂_ne_zero k)))
    ((locA₂ToLocA₁ k).injective (mul_right_cancel₀ hwm_ne hm))

lemma rConeToPolyA₁_injective (k : Type u) [Field k] [CharZero k] :
    Function.Injective (rConeToPolyA₁ k) := fun _ _ h =>
  Subtype.ext <| polyA₂ToPolyLocA₁_injective k <| by
    rw [← map_rConeToPolyA₁, ← map_rConeToPolyA₁, h]

lemma mem_RCone_of_polyA₁_eq {k : Type u} [Field k] [CharZero k]
    (P : Polynomial (A₂ k)) (Q : Polynomial (A₁ k))
    (hPQ : polyA₂ToPolyLocA₁ k P =
      Polynomial.map (algebraMap (A₁ k) (Localization.Away (wA₁ k))) Q) :
    P ∈ RCone k := by
  rw [P.as_sum_range]
  refine (RCone k).sum_mem fun m _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  refine mem_RCone_of_poleOrd_le (P.coeff m) m
    (poleOrd_le_of_mul_wA₁_pow_mem (P.coeff m) m (Q.coeff m) ?_)
  have hc := congr_arg (fun R : Polynomial (Localization.Away (wA₁ k)) => R.coeff m) hPQ
  rwa [coeff_polyA₂ToPolyLocA₁, Polynomial.coeff_map] at hc

instance instIsIntegrallyClosedRCone (k : Type u) [Field k] [CharZero k] :
    IsIntegrallyClosed (RCone k) := by
  rw [isIntegrallyClosed_iff (FractionRing (RCone k))]
  intro ξ hξ
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := RCone k) ξ
  have hmkd : algebraMap (RCone k) (FractionRing (RCone k)) a / algebraMap (RCone k) _ b = IsLocalization.mk' (FractionRing (RCone k)) a ⟨b, hb⟩ := (IsLocalization.eq_mk'_iff_mul_eq.mpr (div_mul_cancel₀ _ fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp hb (IsFractionRing.injective (RCone k) (FractionRing (RCone k)) (h0.trans (map_zero _).symm))))
  rw [hmkd] at hξ ⊢
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  let ι₂ : RCone k →+* Polynomial (A₂ k) := rConeι k
  have hι₂ : Submonoid.map ι₂ (nonZeroDivisors (RCone k)) ≤
      nonZeroDivisors (Polynomial (A₂ k)) := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 =>
      mem_nonZeroDivisors_iff_ne_zero.mp hs (Subtype.ext h0)
  let g₂F : RCone k →+* FractionRing (Polynomial (A₂ k)) :=
    (algebraMap (Polynomial (A₂ k)) (FractionRing (Polynomial (A₂ k)))).comp ι₂
  have hι₂u : ∀ y : nonZeroDivisors (RCone k), IsUnit (g₂F y.1) := fun y =>
    IsLocalization.map_units (FractionRing (Polynomial (A₂ k))) ⟨ι₂ y.1, hι₂ ⟨y.1, y.2, rfl⟩⟩
  let emb₂ : FractionRing (RCone k) →+* FractionRing (Polynomial (A₂ k)) :=
    IsLocalization.lift (S := FractionRing (RCone k)) (g := g₂F) hι₂u
  have hemb₂ : ∀ r : RCone k, emb₂ (algebraMap (RCone k) (FractionRing (RCone k)) r) =
      algebraMap (Polynomial (A₂ k)) (FractionRing (Polynomial (A₂ k))) r.1 := fun r =>
    IsLocalization.lift_eq (S := FractionRing (RCone k)) (g := g₂F) hι₂u r
  have hint₂ : IsIntegral (Polynomial (A₂ k))
      (emb₂ (IsLocalization.mk' (FractionRing (RCone k)) a ⟨b, hb⟩)) := by
    obtain ⟨F, hFm, hF0⟩ := hξ
    refine ⟨F.map ι₂, hFm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap (Polynomial (A₂ k)) (FractionRing (Polynomial (A₂ k)))).comp ι₂ =
        emb₂.comp (algebraMap (RCone k) (FractionRing (RCone k))) :=
      RingHom.ext fun r => (hemb₂ r).symm
    rw [hc, ← Polynomial.hom_eval₂ F (algebraMap (RCone k) (FractionRing (RCone k))) emb₂ _,
      hF0, map_zero]
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint₂
  have haP : a.1 = P * b.1 := by
    have hm := congr_arg (· * emb₂ (algebraMap (RCone k) (FractionRing (RCone k)) b)) hP
    rw [← emb₂.map_mul, IsLocalization.mk'_spec, hemb₂, hemb₂, ← map_mul] at hm
    exact IsFractionRing.injective (Polynomial (A₂ k)) (FractionRing (Polynomial (A₂ k))) hm.symm
  let g₁F : RCone k →+* FractionRing (Polynomial (A₁ k)) :=
    (algebraMap (Polynomial (A₁ k)) (FractionRing (Polynomial (A₁ k)))).comp
      (rConeToPolyA₁ k).toRingHom
  have hι₁u : ∀ y : nonZeroDivisors (RCone k), IsUnit (g₁F y.1) := fun y =>
    IsLocalization.map_units (FractionRing (Polynomial (A₁ k)))
      ⟨rConeToPolyA₁ k y.1, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 =>
        mem_nonZeroDivisors_iff_ne_zero.mp y.2
          (rConeToPolyA₁_injective k (h0.trans (rConeToPolyA₁ k).map_zero.symm))⟩
  let emb₁ : FractionRing (RCone k) →+* FractionRing (Polynomial (A₁ k)) :=
    IsLocalization.lift (S := FractionRing (RCone k)) (g := g₁F) hι₁u
  have hemb₁ : ∀ r : RCone k, emb₁ (algebraMap (RCone k) (FractionRing (RCone k)) r) =
      algebraMap (Polynomial (A₁ k)) (FractionRing (Polynomial (A₁ k))) (rConeToPolyA₁ k r) :=
    fun r => IsLocalization.lift_eq (S := FractionRing (RCone k)) (g := g₁F) hι₁u r
  have hint₁ : IsIntegral (Polynomial (A₁ k))
      (emb₁ (IsLocalization.mk' (FractionRing (RCone k)) a ⟨b, hb⟩)) := by
    obtain ⟨F, hFm, hF0⟩ := hξ
    refine ⟨F.map (rConeToPolyA₁ k).toRingHom, hFm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : g₁F = emb₁.comp (algebraMap (RCone k) (FractionRing (RCone k))) :=
      RingHom.ext fun r => (hemb₁ r).symm
    change Polynomial.eval₂ g₁F _ F = 0
    rw [hc, ← Polynomial.hom_eval₂ F (algebraMap (RCone k) (FractionRing (RCone k))) emb₁ _,
      hF0, map_zero]
  obtain ⟨Q, hQ⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint₁
  have haQ : rConeToPolyA₁ k a = Q * rConeToPolyA₁ k b := by
    have hm := congr_arg (· * emb₁ (algebraMap (RCone k) (FractionRing (RCone k)) b)) hQ
    rw [← emb₁.map_mul, IsLocalization.mk'_spec, hemb₁, hemb₁, ← map_mul] at hm
    exact IsFractionRing.injective (Polynomial (A₁ k)) (FractionRing (Polynomial (A₁ k))) hm.symm
  have hb_ne : polyA₂ToPolyLocA₁ k b.1 ≠ 0 := fun h0 =>
    hb0 (Subtype.ext (polyA₂ToPolyLocA₁_injective k
      (h0.trans (polyA₂ToPolyLocA₁ k).map_zero.symm)))
  have hPQ : polyA₂ToPolyLocA₁ k P =
      Polynomial.map (algebraMap (A₁ k) (Localization.Away (wA₁ k))) Q :=
    mul_right_cancel₀ hb_ne (by
      rw [← map_mul, ← haP, ← map_rConeToPolyA₁, haQ, Polynomial.map_mul, map_rConeToPolyA₁])
  refine ⟨⟨P, mem_RCone_of_polyA₁_eq P Q hPQ⟩, ?_⟩
  symm; rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]; congr 1; exact Subtype.ext haP

/-- On the punctured cone, `IsLocalization.Away z₀` of `RCone k` agrees with `IsLocalization.Away X`
of `(A₂ k)[X]`, and `IsLocalization.Away y₀` agrees with `IsLocalization.Away X` of `(A₁ k)[X]`! -/
lemma bijective_loc_z₀ {k : Type u} [Field k] {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂]
    [Algebra (RCone k) S₁] [IsLocalization.Away (z₀R k) S₁]
    [Algebra (Polynomial (A₂ k)) S₂] [IsLocalization.Away (Polynomial.X : Polynomial (A₂ k)) S₂]
    (hz_u : IsUnit (((algebraMap (Polynomial (A₂ k)) S₂).comp (rConeι k)) (z₀R k))) :
    Function.Bijective (IsLocalization.Away.lift (S := S₁) (z₀R k)
      (g := (algebraMap (Polynomial (A₂ k)) S₂).comp (rConeι k)) hz_u) := by
  let g₂ : RCone k →+* S₂ := (algebraMap (Polynomial (A₂ k)) S₂).comp (rConeι k)
  have hg₂ : ∀ r : RCone k, g₂ r = algebraMap (Polynomial (A₂ k)) S₂ r.1 := fun _ => rfl
  let φ : S₁ →+* S₂ := IsLocalization.Away.lift (z₀R k) (g := g₂) hz_u
  let invZ₀ : S₁ := IsLocalization.Away.invSelf (S := S₁) (z₀R k)
  have hzinv : algebraMap (RCone k) S₁ (z₀R k) * invZ₀ = 1 :=
    IsLocalization.Away.mul_invSelf (z₀R k)
  let _ : Algebra k S₁ := RingHom.toAlgebra
    ((algebraMap (RCone k) S₁).comp (algebraMap k (RCone k)))
  let cMap : A₂ k →ₐ[k] S₁ :=
    Ideal.Quotient.liftₐ (Ideal.span {g₂Poly k})
      (MvPolynomial.aeval ![algebraMap (RCone k) S₁ (x₀R k) * invZ₀,
        algebraMap (RCone k) S₁ (y₀R k) * invZ₀]) fun p hp => by
        rw [Ideal.mem_span_singleton] at hp; obtain ⟨t, rfl⟩ := hp
        rw [map_mul, show (MvPolynomial.aeval ![algebraMap (RCone k) S₁ (x₀R k) * invZ₀,
          algebraMap (RCone k) S₁ (y₀R k) * invZ₀]) (g₂Poly k) = 0 by
          simp only [g₂Poly, map_add, map_sub, map_pow, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          have hrel := congr_arg (algebraMap (RCone k) S₁) (cone_rel k)
          simp only [map_mul, map_sub, map_pow] at hrel
          have hz2 : algebraMap (RCone k) S₁ (z₀R k) ^ 2 * invZ₀ ^ 2 = 1 := by
            rw [← mul_pow, hzinv, one_pow]
          linear_combination invZ₀ ^ 3 * hrel -
            algebraMap (RCone k) S₁ (y₀R k) ^ 2 * invZ₀ ^ 2 * hzinv -
            algebraMap (RCone k) S₁ (x₀R k) * invZ₀ * hz2,
          zero_mul]
  let ψ0 : Polynomial (A₂ k) →ₐ[k] S₁ :=
    Polynomial.aevalTower cMap (algebraMap (RCone k) S₁ (z₀R k))
  have hψX : IsUnit (ψ0 Polynomial.X) := by
    rw [Polynomial.aevalTower_X]; exact IsLocalization.Away.algebraMap_isUnit (z₀R k)
  let ψ : S₂ →+* S₁ := IsLocalization.Away.lift (Polynomial.X : Polynomial (A₂ k))
    (g := ψ0.toRingHom) hψX
  have hψφ : ψ.comp φ = RingHom.id S₁ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (z₀R k))
    apply RingHom.ext; rintro ⟨r, hr⟩
    have h1 : φ (algebraMap (RCone k) S₁ ⟨r, hr⟩) = algebraMap (Polynomial (A₂ k)) S₂ r :=
      IsLocalization.Away.lift_eq (z₀R k) (g := g₂) hz_u ⟨r, hr⟩
    have h2 : ψ (algebraMap (Polynomial (A₂ k)) S₂ r) = ψ0 r :=
      IsLocalization.Away.lift_eq (Polynomial.X : Polynomial (A₂ k)) (g := ψ0.toRingHom) hψX r
    change ψ (φ (algebraMap (RCone k) S₁ ⟨r, hr⟩)) = algebraMap (RCone k) S₁ ⟨r, hr⟩
    rw [h1, h2]
    refine Algebra.adjoin_induction
      (p := fun p hp => ψ0 p = algebraMap (RCone k) S₁ ⟨p, hp⟩) (fun g hg => ?_)
      (fun c => ψ0.commutes c)
      (fun p₁ p₂ hp₁ hp₂ ih₁ ih₂ => by
        rw [map_add, ih₁, ih₂]; exact (map_add (algebraMap (RCone k) S₁) ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩).symm)
      (fun p₁ p₂ hp₁ hp₂ ih₁ ih₂ => by
        rw [map_mul, ih₁, ih₂]; exact (map_mul (algebraMap (RCone k) S₁) ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩).symm)
      hr
    rcases hg with rfl | rfl | rfl
    · change ψ0 (Polynomial.C (xA₂ k) * Polynomial.X) = algebraMap (RCone k) S₁ (x₀R k)
      rw [map_mul, Polynomial.aevalTower_C, Polynomial.aevalTower_X]
      have hx : cMap (xA₂ k) = algebraMap (RCone k) S₁ (x₀R k) * invZ₀ := by
        exact MvPolynomial.aeval_X (![algebraMap (RCone k) S₁ (x₀R k) * invZ₀, algebraMap (RCone k) S₁ (y₀R k) * invZ₀] : Fin 2 → S₁) 0
      rw [hx, mul_assoc, mul_comm invZ₀, hzinv, mul_one]
    · change ψ0 (Polynomial.C (yA₂ k) * Polynomial.X) = algebraMap (RCone k) S₁ (y₀R k)
      rw [map_mul, Polynomial.aevalTower_C, Polynomial.aevalTower_X]
      have hy : cMap (yA₂ k) = algebraMap (RCone k) S₁ (y₀R k) * invZ₀ := by
        exact MvPolynomial.aeval_X (![algebraMap (RCone k) S₁ (x₀R k) * invZ₀, algebraMap (RCone k) S₁ (y₀R k) * invZ₀] : Fin 2 → S₁) 1
      rw [hy, mul_assoc, mul_comm invZ₀, hzinv, mul_one]
    · exact Polynomial.aevalTower_X _ _
  have hφψ : φ.comp ψ = RingHom.id S₂ := by
    have hφ_inv : φ invZ₀ = IsLocalization.Away.invSelf (S := S₂) (Polynomial.X : Polynomial (A₂ k)) := by
      apply hz_u.mul_left_cancel
      have h1 : φ (algebraMap (RCone k) S₁ (z₀R k)) * φ invZ₀ = 1 := by
        rw [← map_mul, hzinv, map_one]
      have h2 : φ (algebraMap (RCone k) S₁ (z₀R k)) =
          algebraMap (Polynomial (A₂ k)) S₂ (z₀R k).1 :=
        ((IsLocalization.Away.lift_eq (z₀R k) (g := g₂) hz_u (z₀R k)).trans (hg₂ (z₀R k)))
      rw [h2] at h1; exact h1.trans (IsLocalization.Away.mul_invSelf (S := S₂) Polynomial.X).symm
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial (A₂ k)))
    apply RingHom.ext; intro P
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, ψ,
      IsLocalization.Away.lift_eq]
    change φ (ψ0 P) = algebraMap (Polynomial (A₂ k)) S₂ P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial m α =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_C,
        Polynomial.aevalTower_X, map_mul, map_pow, map_mul, map_pow]
      have hX : φ (algebraMap (RCone k) S₁ (z₀R k)) =
          algebraMap (Polynomial (A₂ k)) S₂ Polynomial.X :=
        ((IsLocalization.Away.lift_eq (z₀R k) (g := g₂) hz_u (z₀R k)).trans (hg₂ (z₀R k)))
      rw [hX]; congr 1
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective α
      induction q using MvPolynomial.induction_on with
      | C c =>
        have hc : cMap (Ideal.Quotient.mk (Ideal.span {g₂Poly k}) (MvPolynomial.C c)) =
            algebraMap (RCone k) S₁ (algebraMap k (RCone k) c) := MvPolynomial.aeval_C _ c
        rw [hc]
        exact ((IsLocalization.Away.lift_eq (z₀R k) (g := g₂) hz_u (algebraMap k (RCone k) c)).trans (hg₂ (algebraMap k (RCone k) c)))
      | add q₁ q₂ h1 h2 => simp only [map_add, h1, h2]
      | mul_X q₁ i ih =>
        simp only [map_mul, ih]; congr 1
        fin_cases i
        · have hxi : cMap (xA₂ k) = algebraMap (RCone k) S₁ (x₀R k) * invZ₀ :=
            MvPolynomial.aeval_X (![algebraMap (RCone k) S₁ (x₀R k) * invZ₀, algebraMap (RCone k) S₁ (y₀R k) * invZ₀] : Fin 2 → S₁) 0
          change φ (cMap (xA₂ k)) = algebraMap (Polynomial (A₂ k)) S₂ (Polynomial.C (xA₂ k))
          rw [hxi]
          rw [map_mul, hφ_inv, show φ (algebraMap (RCone k) S₁ (x₀R k)) = _ from
            ((IsLocalization.Away.lift_eq (z₀R k) (g := g₂) hz_u (x₀R k)).trans (hg₂ (x₀R k)))]
          change algebraMap _ S₂ (x₀Raw k) * _ = _
          dsimp [x₀Raw]; rw [map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]
        · have hyi : cMap (yA₂ k) = algebraMap (RCone k) S₁ (y₀R k) * invZ₀ :=
            MvPolynomial.aeval_X (![algebraMap (RCone k) S₁ (x₀R k) * invZ₀, algebraMap (RCone k) S₁ (y₀R k) * invZ₀] : Fin 2 → S₁) 1
          change φ (cMap (yA₂ k)) = algebraMap (Polynomial (A₂ k)) S₂ (Polynomial.C (yA₂ k))
          rw [hyi]
          rw [map_mul, hφ_inv, show φ (algebraMap (RCone k) S₁ (y₀R k)) = _ from
            ((IsLocalization.Away.lift_eq (z₀R k) (g := g₂) hz_u (y₀R k)).trans (hg₂ (y₀R k)))]
          change algebraMap _ S₂ (y₀Raw k) * _ = _
          dsimp [y₀Raw]; rw [map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]
  have hL : Function.LeftInverse ψ φ := fun t => RingHom.congr_fun hψφ t
  have hR : Function.RightInverse ψ φ := fun t => RingHom.congr_fun hφψ t
  exact ⟨hL.injective, hR.surjective⟩

lemma bijective_loc_y₀ {k : Type u} [Field k] [CharZero k] {S₁ S₂ : Type u}
    [CommRing S₁] [CommRing S₂]
    [Algebra (RCone k) S₁] [IsLocalization.Away (y₀R k) S₁]
    [Algebra (Polynomial (A₁ k)) S₂] [IsLocalization.Away (Polynomial.X : Polynomial (A₁ k)) S₂]
    (hy_u : IsUnit (algebraMap (Polynomial (A₁ k)) S₂ (rConeToPolyA₁ k (y₀R k)))) :
    Function.Bijective (IsLocalization.Away.lift (S := S₁) (y₀R k)
      (g := (algebraMap (Polynomial (A₁ k)) S₂).comp
        ((rConeToPolyA₁ k).toRingHom)) hy_u) := by
  let g₁ : RCone k →+* S₂ :=
    (algebraMap (Polynomial (A₁ k)) S₂).comp ((rConeToPolyA₁ k).toRingHom)
  let φ : S₁ →+* S₂ := IsLocalization.Away.lift (y₀R k) (g := g₁) hy_u
  let invY₀ : S₁ := IsLocalization.Away.invSelf (S := S₁) (y₀R k)
  have hyinv : algebraMap (RCone k) S₁ (y₀R k) * invY₀ = 1 :=
    IsLocalization.Away.mul_invSelf (y₀R k)
  let _ : Algebra k S₁ := RingHom.toAlgebra
    ((algebraMap (RCone k) S₁).comp (algebraMap k (RCone k)))
  let cMap : A₁ k →ₐ[k] S₁ :=
    Ideal.Quotient.liftₐ (Ideal.span {g₁Poly k})
      (MvPolynomial.aeval ![algebraMap (RCone k) S₁ (x₀R k) * invY₀,
        algebraMap (RCone k) S₁ (z₀R k) * invY₀]) fun p hp => by
        rw [Ideal.mem_span_singleton] at hp; obtain ⟨t, rfl⟩ := hp
        rw [map_mul, show (MvPolynomial.aeval ![algebraMap (RCone k) S₁ (x₀R k) * invY₀,
          algebraMap (RCone k) S₁ (z₀R k) * invY₀]) (g₁Poly k) = 0 by
          simp only [g₁Poly, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          have hrel := congr_arg (algebraMap (RCone k) S₁) (cone_rel k)
          simp only [map_mul, map_sub, map_pow] at hrel
          have hy2 : algebraMap (RCone k) S₁ (y₀R k) ^ 2 * invY₀ ^ 2 = 1 := by
            rw [← mul_pow, hyinv, one_pow]
          linear_combination invY₀ ^ 3 * hrel -
            algebraMap (RCone k) S₁ (z₀R k) * invY₀ * hy2,
          zero_mul]
  let ψ0 : Polynomial (A₁ k) →ₐ[k] S₁ :=
    Polynomial.aevalTower cMap (algebraMap (RCone k) S₁ (y₀R k))
  have hψX : IsUnit (ψ0 Polynomial.X) := by
    rw [Polynomial.aevalTower_X]; exact IsLocalization.Away.algebraMap_isUnit (y₀R k)
  let ψ : S₂ →+* S₁ := IsLocalization.Away.lift (Polynomial.X : Polynomial (A₁ k))
    (g := ψ0.toRingHom) hψX
  have hψφ : ψ.comp φ = RingHom.id S₁ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (y₀R k))
    apply RingHom.ext; rintro ⟨r, hr⟩
    have h1 : φ (algebraMap (RCone k) S₁ ⟨r, hr⟩) =
        algebraMap (Polynomial (A₁ k)) S₂ (rConeToPolyA₁ k ⟨r, hr⟩) :=
      IsLocalization.Away.lift_eq (S := S₁) (y₀R k) (g := g₁) hy_u ⟨r, hr⟩
    have h2 : ψ (algebraMap (Polynomial (A₁ k)) S₂ (rConeToPolyA₁ k ⟨r, hr⟩)) =
        ψ0 (rConeToPolyA₁ k ⟨r, hr⟩) :=
      IsLocalization.Away.lift_eq (Polynomial.X : Polynomial (A₁ k)) (g := ψ0.toRingHom) hψX _
    change ψ (φ (algebraMap (RCone k) S₁ ⟨r, hr⟩)) = algebraMap (RCone k) S₁ ⟨r, hr⟩
    rw [h1, h2]
    refine Algebra.adjoin_induction
      (p := fun p hp => ψ0 (rConeToPolyA₁ k ⟨p, hp⟩) = algebraMap (RCone k) S₁ ⟨p, hp⟩)
      (fun g hg => ?_)
      (fun c => by
        change ψ0 (rConeToPolyA₁ k (algebraMap k (RCone k) c)) = _
        rw [AlgHom.commutes, AlgHom.commutes]; rfl)
      (fun p₁ p₂ hp₁ hp₂ ih₁ ih₂ => by
        change ψ0 (rConeToPolyA₁ k (⟨p₁, hp₁⟩ + ⟨p₂, hp₂⟩)) = _
        rw [map_add, map_add, ih₁, ih₂]; exact (map_add (algebraMap (RCone k) S₁) ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩).symm)
      (fun p₁ p₂ hp₁ hp₂ ih₁ ih₂ => by
        change ψ0 (rConeToPolyA₁ k (⟨p₁, hp₁⟩ * ⟨p₂, hp₂⟩)) = _
        rw [map_mul, map_mul, ih₁, ih₂]; exact (map_mul (algebraMap (RCone k) S₁) ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩).symm) hr
    rcases hg with rfl | rfl | rfl
    · change ψ0 (rConeToPolyA₁ k (x₀R k)) = algebraMap (RCone k) S₁ (x₀R k)
      rw [rConeToPolyA₁_x₀, map_mul, Polynomial.aevalTower_C, Polynomial.aevalTower_X]
      have hu : cMap (uA₁ k) = algebraMap (RCone k) S₁ (x₀R k) * invY₀ := by
        exact MvPolynomial.aeval_X (![algebraMap (RCone k) S₁ (x₀R k) * invY₀, algebraMap (RCone k) S₁ (z₀R k) * invY₀] : Fin 2 → S₁) 0
      rw [hu, mul_assoc, mul_comm invY₀, hyinv, mul_one]
    · change ψ0 (rConeToPolyA₁ k (y₀R k)) = algebraMap (RCone k) S₁ (y₀R k)
      rw [rConeToPolyA₁_y₀, Polynomial.aevalTower_X]
    · change ψ0 (rConeToPolyA₁ k (z₀R k)) = algebraMap (RCone k) S₁ (z₀R k)
      rw [rConeToPolyA₁_z₀, map_mul, Polynomial.aevalTower_C, Polynomial.aevalTower_X]
      have hw : cMap (wA₁ k) = algebraMap (RCone k) S₁ (z₀R k) * invY₀ := by
        exact MvPolynomial.aeval_X (![algebraMap (RCone k) S₁ (x₀R k) * invY₀, algebraMap (RCone k) S₁ (z₀R k) * invY₀] : Fin 2 → S₁) 1
      rw [hw, mul_assoc, mul_comm invY₀, hyinv, mul_one]
  have hφψ : φ.comp ψ = RingHom.id S₂ := by
    have hφ_y : φ (algebraMap (RCone k) S₁ (y₀R k)) =
        algebraMap (Polynomial (A₁ k)) S₂ Polynomial.X := by
      rw [show φ (algebraMap (RCone k) S₁ (y₀R k)) = g₁ (y₀R k) from
        IsLocalization.Away.lift_eq (S := S₁) (y₀R k) (g := g₁) hy_u (y₀R k)]
      change algebraMap (Polynomial (A₁ k)) S₂ (rConeToPolyA₁ k (y₀R k)) = _
      rw [rConeToPolyA₁_y₀]
    have hφ_inv : φ invY₀ = IsLocalization.Away.invSelf (S := S₂) (Polynomial.X : Polynomial (A₁ k)) := by
      apply (IsLocalization.Away.algebraMap_isUnit (S := S₂) (Polynomial.X : Polynomial (A₁ k))).mul_left_cancel
      have h1 : φ (algebraMap (RCone k) S₁ (y₀R k)) * φ invY₀ = 1 := by
        rw [← map_mul, hyinv, map_one]
      rw [hφ_y] at h1
      exact h1.trans (IsLocalization.Away.mul_invSelf (S := S₂) Polynomial.X).symm
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial (A₁ k)))
    apply RingHom.ext; intro P
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, ψ,
      IsLocalization.Away.lift_eq]
    change φ (ψ0 P) = algebraMap (Polynomial (A₁ k)) S₂ P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial m α =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_C,
        Polynomial.aevalTower_X, map_mul, map_pow, map_mul, map_pow, hφ_y]; congr 1
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective α
      induction q using MvPolynomial.induction_on with
      | C c =>
        have hc : cMap (Ideal.Quotient.mk (Ideal.span {g₁Poly k}) (MvPolynomial.C c)) =
            algebraMap (RCone k) S₁ (algebraMap k (RCone k) c) := MvPolynomial.aeval_C _ c
        rw [hc]
        exact (IsLocalization.Away.lift_eq (S := S₁) (y₀R k) (g := g₁) hy_u (algebraMap k (RCone k) c)).trans (by change algebraMap _ S₂ (rConeToPolyA₁ k (algebraMap k (RCone k) c)) = _; rw [AlgHom.commutes]; rfl)
      | add q₁ q₂ h1 h2 => simp only [map_add, h1, h2]
      | mul_X q₁ i ih =>
        simp only [map_mul, ih]; congr 1
        fin_cases i
        · have hxi : cMap (uA₁ k) = algebraMap (RCone k) S₁ (x₀R k) * invY₀ :=
            MvPolynomial.aeval_X (![algebraMap (RCone k) S₁ (x₀R k) * invY₀, algebraMap (RCone k) S₁ (z₀R k) * invY₀] : Fin 2 → S₁) 0
          change φ (cMap (uA₁ k)) = algebraMap (Polynomial (A₁ k)) S₂ (Polynomial.C (uA₁ k))
          rw [hxi]
          rw [map_mul, hφ_inv]
          have hx : φ (algebraMap (RCone k) S₁ (x₀R k)) =
              algebraMap (Polynomial (A₁ k)) S₂ (Polynomial.C (uA₁ k) * Polynomial.X) := by
            exact (IsLocalization.Away.lift_eq (S := S₁) (y₀R k) (g := g₁) hy_u (x₀R k)).trans (by change algebraMap _ S₂ (rConeToPolyA₁ k (x₀R k)) = _; rw [rConeToPolyA₁_x₀])
          rw [hx, map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]
        · have hzi : cMap (wA₁ k) = algebraMap (RCone k) S₁ (z₀R k) * invY₀ :=
            MvPolynomial.aeval_X (![algebraMap (RCone k) S₁ (x₀R k) * invY₀, algebraMap (RCone k) S₁ (z₀R k) * invY₀] : Fin 2 → S₁) 1
          change φ (cMap (wA₁ k)) = algebraMap (Polynomial (A₁ k)) S₂ (Polynomial.C (wA₁ k))
          rw [hzi]
          rw [map_mul, hφ_inv]
          have hz : φ (algebraMap (RCone k) S₁ (z₀R k)) =
              algebraMap (Polynomial (A₁ k)) S₂ (Polynomial.C (wA₁ k) * Polynomial.X) := by
            exact (IsLocalization.Away.lift_eq (S := S₁) (y₀R k) (g := g₁) hy_u (z₀R k)).trans (by change algebraMap _ S₂ (rConeToPolyA₁ k (z₀R k)) = _; rw [rConeToPolyA₁_z₀])
          rw [hz, map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]
  have hL : Function.LeftInverse ψ φ := fun t => RingHom.congr_fun hψφ t
  have hR : Function.RightInverse ψ φ := fun t => RingHom.congr_fun hφψ t
  exact ⟨hL.injective, hR.surjective⟩

/-! #### The vertex `m₀ = (x₀, y₀, z₀)` and scheme `XSch k = Spec (RCone k)` -/

noncomputable def augA₂ (k : Type u) [Field k] : A₂ k →+* k :=
  Ideal.Quotient.lift (Ideal.span {g₂Poly k}) (MvPolynomial.eval ![0, 0]) fun p hp => by
    rw [Ideal.mem_span_singleton] at hp; obtain ⟨t, rfl⟩ := hp; simp [g₂Poly]

noncomputable def augR (k : Type u) [Field k] : RCone k →+* k :=
  (augA₂ k).comp ((Polynomial.evalRingHom 0).comp (rConeι k))

lemma augR_algebraMap (k : Type u) [Field k] (c : k) :
    augR k (algebraMap k (RCone k) c) = c := by
  change augA₂ k (Polynomial.eval 0 (Polynomial.C (algebraMap k (A₂ k) c))) = c
  rw [Polynomial.eval_C]; change MvPolynomial.eval ![0, 0] (MvPolynomial.C c) = c; simp

lemma augR_surjective (k : Type u) [Field k] : Function.Surjective (augR k) :=
  fun c => ⟨algebraMap k (RCone k) c, augR_algebraMap k c⟩

noncomputable def m₀Ideal (k : Type u) [Field k] : Ideal (RCone k) :=
  Ideal.span ({x₀R k, y₀R k, z₀R k} : Set (RCone k))

lemma m₀Ideal_eq_ker (k : Type u) [Field k] : m₀Ideal k = RingHom.ker (augR k) := by
  refine le_antisymm ?_ ?_
  · rw [m₀Ideal, Ideal.span_le]
    rintro _ (rfl | rfl | rfl) <;> simp [augR, rConeι, x₀R, y₀R, z₀R, x₀Raw, y₀Raw, z₀Raw]
  · intro ⟨r, hr⟩ hker
    have hmod : (⟨r, hr⟩ : RCone k) - algebraMap k (RCone k) (augR k ⟨r, hr⟩) ∈ m₀Ideal k :=
      Algebra.adjoin_induction
        (p := fun p hp =>
          (⟨p, hp⟩ : RCone k) - algebraMap k (RCone k) (augR k ⟨p, hp⟩) ∈ m₀Ideal k)
        (fun g hg => by
          rcases hg with rfl | rfl | rfl
          · change x₀R k - algebraMap k (RCone k) (augR k (x₀R k)) ∈ m₀Ideal k
            have h0 : augR k (x₀R k) = 0 := by simp [augR, rConeι, x₀R, x₀Raw]
            rw [h0, map_zero, sub_zero]
            exact Ideal.subset_span (Set.mem_insert _ _)
          · change y₀R k - algebraMap k (RCone k) (augR k (y₀R k)) ∈ m₀Ideal k
            have h0 : augR k (y₀R k) = 0 := by simp [augR, rConeι, y₀R, y₀Raw]
            rw [h0, map_zero, sub_zero]
            exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          · change z₀R k - algebraMap k (RCone k) (augR k (z₀R k)) ∈ m₀Ideal k
            have h0 : augR k (z₀R k) = 0 := by simp [augR, rConeι, z₀R, z₀Raw]
            rw [h0, map_zero, sub_zero]
            exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
        (fun c => by
          change algebraMap k (RCone k) c -
            algebraMap k (RCone k) (augR k (algebraMap k (RCone k) c)) ∈ m₀Ideal k
          rw [augR_algebraMap, sub_self]; exact Ideal.zero_mem _)
        (fun p₁ p₂ hp₁ hp₂ ih₁ ih₂ => by
          change (⟨p₁, hp₁⟩ + ⟨p₂, hp₂⟩ : RCone k) -
            algebraMap k (RCone k) (augR k (⟨p₁, hp₁⟩ + ⟨p₂, hp₂⟩)) ∈ m₀Ideal k
          rw [map_add, map_add]; convert Ideal.add_mem _ ih₁ ih₂ using 1; ring)
        (fun p₁ p₂ hp₁ hp₂ ih₁ ih₂ => by
          set u₁ : RCone k := ⟨p₁, hp₁⟩
          set u₂ : RCone k := ⟨p₂, hp₂⟩
          change u₁ * u₂ - algebraMap k (RCone k) (augR k (u₁ * u₂)) ∈ m₀Ideal k
          rw [map_mul, map_mul]
          have hdecomp : u₁ * u₂ -
              algebraMap k (RCone k) (augR k u₁) * algebraMap k (RCone k) (augR k u₂) =
              u₁ * (u₂ - algebraMap k (RCone k) (augR k u₂)) +
              algebraMap k (RCone k) (augR k u₂) *
                (u₁ - algebraMap k (RCone k) (augR k u₁)) := by ring
          rw [hdecomp]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih₂) (Ideal.mul_mem_left _ _ ih₁)) hr
    have h0 : augR k ⟨r, hr⟩ = 0 := hker
    rwa [h0, map_zero, sub_zero] at hmod

lemma m₀Ideal_isMaximal (k : Type u) [Field k] : (m₀Ideal k).IsMaximal := by
  rw [m₀Ideal_eq_ker]
  exact Ideal.Quotient.maximal_of_isField (RingHom.ker (augR k)) <|
    (RingHom.quotientKerEquivOfSurjective (augR_surjective k)).toMulEquiv.isField
      (Field.toIsField k)

instance instIsPrimeM₀ (k : Type u) [Field k] : (m₀Ideal k).IsPrime :=
  @Ideal.IsMaximal.isPrime (RCone k) _ (m₀Ideal k) (m₀Ideal_isMaximal k)

lemma eq_m₀Ideal_of_y₀_z₀_mem {k : Type u} [Field k] (p : Ideal (RCone k)) [p.IsPrime]
    (hy : y₀R k ∈ p) (hz : z₀R k ∈ p) : p = m₀Ideal k := by
  have hx : x₀R k ∈ p := Ideal.IsPrime.mem_of_pow_mem ‹_› 3 (by
    have h : (x₀R k) ^ 3 = (y₀R k) ^ 2 * z₀R k + x₀R k * (z₀R k) ^ 2 := by
      linear_combination -(cone_rel k)
    rw [h]; exact p.add_mem (p.mul_mem_left _ hz) (p.mul_mem_left _ (p.pow_mem_of_mem hz 2 two_pos)))
  exact ((m₀Ideal_isMaximal k).eq_of_le ‹p.IsPrime›.ne_top (by
    rw [m₀Ideal, Ideal.span_le]; rintro _ (rfl | rfl | rfl) <;> assumption)).symm

noncomputable abbrev XSch (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of (RCone k))

noncomputable def πX (k : Type u) [Field k] : XSch k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (RCone k)))

noncomputable def originPt (k : Type u) [Field k] : XSch k :=
  (⟨m₀Ideal k, inferInstance⟩ : PrimeSpectrum (RCone k))

instance instIsIntegralXSch (k : Type u) [Field k] : IsIntegral (XSch k) := by
  have _ : IsDomain Γ(XSch k, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (RCone k))).commRingCatIsoToRingEquiv.toMulEquiv.isDomain
      (RCone k)
  exact isIntegral_of_isAffine_of_isDomain (XSch k)

lemma isNormalVarietyOver_πX (k : Type u) [Field k] [CharZero k] :
    IsNormalVarietyOver (πX k) := by
  refine ⟨inferInstance, inferInstance, ?_, inferInstance, fun p => ?_⟩
  · rw [πX, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k (RCone k))
  · let p' : PrimeSpectrum (RCone k) := p
    have _ : IsIntegrallyClosed (Localization.AtPrime p'.asIdeal) :=
      isIntegrallyClosed_of_isLocalization (R := RCone k)
        (S := Localization.AtPrime p'.asIdeal) p'.asIdeal.primeCompl
        p'.asIdeal.primeCompl_le_nonZeroDivisors
    exact IsIntegrallyClosed.of_equiv
      (Spec.stalkIso (CommRingCat.of (RCone k)) p').commRingCatIsoToRingEquiv.symm

lemma two_le_coheight_originPt (k : Type u) [Field k] :
    2 ≤ Order.coheight (originPt k) := by
  let evLine : RCone k →+* Polynomial k :=
    (Polynomial.mapRingHom (augA₂ k)).comp (RCone k).val.toRingHom
  let pLine : Ideal (RCone k) := RingHom.ker evLine
  have _ : pLine.IsPrime := RingHom.ker_isPrime evLine
  have h1 : (⊥ : PrimeSpectrum (RCone k)) < ⟨pLine, inferInstance⟩ := by
    refine lt_of_le_of_ne bot_le fun heq => ?_
    have hx_mem : x₀R k ∈ pLine := by
      change Polynomial.map (augA₂ k) (Polynomial.C (xA₂ k) * Polynomial.X) = 0
      have h0 : augA₂ k (xA₂ k) = 0 := by simp [augA₂, xA₂]
      simp [h0]
    have hx0 : x₀R k = 0 := by
      have heqI : (⊥ : Ideal (RCone k)) = pLine := congr_arg PrimeSpectrum.asIdeal heq
      rw [← heqI, Ideal.mem_bot] at hx_mem; exact hx_mem
    exact xA₂_ne_zero k (by simpa [x₀R, x₀Raw] using congr_arg (fun r : RCone k => r.1.coeff 1) hx0)
  have h2 : (⟨pLine, inferInstance⟩ : PrimeSpectrum (RCone k)) < ⟨m₀Ideal k, inferInstance⟩ := by
    have hle : pLine ≤ m₀Ideal k := fun r hr => by
      rw [m₀Ideal_eq_ker]
      change augA₂ k (Polynomial.eval 0 r.1) = 0
      have h0 : Polynomial.eval 0 (Polynomial.map (augA₂ k) r.1) = 0 := by
        rw [show Polynomial.map (augA₂ k) r.1 = 0 from hr, Polynomial.eval_zero]
      rwa [Polynomial.eval_map, Polynomial.eval₂_at_zero,
        Polynomial.coeff_zero_eq_eval_zero] at h0
    refine lt_of_le_of_ne hle fun heq => Polynomial.X_ne_zero (R := k) ?_
    have heqI : pLine = m₀Ideal k := congr_arg PrimeSpectrum.asIdeal heq
    have hz_mem : z₀R k ∈ pLine := heqI.symm ▸
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    change Polynomial.map (augA₂ k) Polynomial.X = 0 at hz_mem
    rwa [Polynomial.map_X] at hz_mem
  let p₀ : PrimeSpectrum (RCone k) := ⟨m₀Ideal k, inferInstance⟩
  let p₁ : PrimeSpectrum (RCone k) := ⟨pLine, inferInstance⟩
  have h1' : (⊥ : PrimeSpectrum (RCone k)) < p₁ := h1
  have h2' : p₁ < p₀ := h2
  rw [← Order.coheight_orderIso (specOrderIsoPrimeSpectrum (CommRingCat.of (RCone k))) (originPt k)]
  have hdual : Order.coheight ((specOrderIsoPrimeSpectrum (CommRingCat.of (RCone k))) (originPt k)) =
      Order.height p₀ := Order.coheight_toDual p₀
  rw [hdual]
  have hlt : (1 : ℕ∞) < Order.height p₀ :=
    Order.one_lt_height_iff.mpr ⟨p₁, ⊥, h1', h2'⟩
  exact (ENat.add_one_le_iff ENat.one_ne_top).mpr hlt

/-! ### Section 3: Blowup log resolution `fMor : X'Sch = Proj(reesAlgebra m₀) ⟶ XSch` -/

noncomputable abbrev ReesR (k : Type u) [Field k] : Type u :=
  ↥(reesAlgebra (R := RCone k) (m₀Ideal k))

noncomputable instance instCommRingReesR (k : Type u) [Field k] : CommRing (ReesR k) :=
  Subalgebra.toCommRing (reesAlgebra (R := RCone k) (m₀Ideal k))

noncomputable instance instAlgebraReesR (k : Type u) [Field k] : Algebra (RCone k) (ReesR k) :=
  Subalgebra.algebra (reesAlgebra (R := RCone k) (m₀Ideal k))

noncomputable def ℬCone (k : Type u) [Field k] (d : ℕ) :
    Submodule (RCone k) (ReesR k) :=
  { carrier := {f : ReesR k | ∃ r ∈ (m₀Ideal k) ^ d, f.1 = Polynomial.monomial d r}
    add_mem' := fun ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ =>
      ⟨r₁ + r₂, Ideal.add_mem _ hr₁ hr₂, by ext i; simp [h₁, h₂, map_add (Polynomial.monomial _)]⟩
    zero_mem' := ⟨0, Ideal.zero_mem _, by simp⟩
    smul_mem' := fun c _ ⟨r, hr, h⟩ =>
      ⟨c * r, Ideal.mul_mem_left _ c hr, by
        change c • _ = _; rw [h, Polynomial.smul_monomial, smul_eq_mul]⟩ }

lemma m₀Ideal_pow_add (k : Type u) [Field k] (i j : ℕ) :
    (m₀Ideal k) ^ (i + j) = (m₀Ideal k) ^ i * (m₀Ideal k) ^ j := by
  induction j with
  | zero =>
    rw [add_zero, Submodule.pow_zero]
    refine le_antisymm (fun x hx => ?_) (Submodule.mul_le.mpr fun x hx y _ => ?_)
    · rw [← mul_one x]
      exact Submodule.mul_mem_mul hx (by rw [Ideal.one_eq_top]; exact Submodule.mem_top)
    · exact Ideal.mul_mem_right y _ hx
  | succ j ih =>
    rw [← Nat.add_assoc, Submodule.pow_succ, ih, Submodule.pow_succ]
    refine le_antisymm (Submodule.mul_le.mpr fun xy hxy w hw =>
      Submodule.mul_induction_on hxy
        (fun x hx y hy => by
          rw [mul_assoc]
          exact Submodule.mul_mem_mul hx (Submodule.mul_mem_mul hy hw))
        (fun u₁ u₂ h₁ h₂ => by
          rw [add_mul]; exact Submodule.add_mem _ h₁ h₂))
      (Submodule.mul_le.mpr fun x hx yw hyw =>
        Submodule.mul_induction_on hyw
          (fun y hy w hw => by
            rw [← mul_assoc]
            exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hx hy) hw)
          (fun z₁ z₂ h₁ h₂ => by
            rw [mul_add]; exact Submodule.add_mem _ h₁ h₂))

noncomputable instance instAddCommGroupℬCone (k : Type u) [Field k] (d : ℕ) :
    AddCommGroup ↥(ℬCone k d) :=
  Submodule.addCommGroup (ℬCone k d)

noncomputable def ℬConeProj (k : Type u) [Field k] (d : ℕ) : ReesR k →+ ↥(ℬCone k d) where
  toFun f := ⟨⟨Polynomial.monomial d (f.1.coeff d),
      reesAlgebra.monomial_mem.mpr ((mem_reesAlgebra_iff (m₀Ideal k) f.1).mp f.2 d)⟩,
      f.1.coeff d, (mem_reesAlgebra_iff (m₀Ideal k) f.1).mp f.2 d, rfl⟩
  map_zero' := Subtype.ext (Subtype.ext (by
    change Polynomial.monomial d ((0 : Polynomial (RCone k)).coeff d) = 0
    rw [Polynomial.coeff_zero, map_zero]))
  map_add' a b := Subtype.ext (Subtype.ext (by
    change Polynomial.monomial d ((a.1 + b.1).coeff d) =
      Polynomial.monomial d (a.1.coeff d) + Polynomial.monomial d (b.1.coeff d)
    rw [Polynomial.coeff_add, map_add]))

lemma ℬConeProj_of_lt {k : Type u} [Field k] {d : ℕ} {c : ReesR k}
    (hlt : c.1.natDegree < d) : ℬConeProj k d c = 0 :=
  Subtype.ext (Subtype.ext (by
    change Polynomial.monomial d (c.1.coeff d) = 0
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]))

noncomputable def ℬConeSum (k : Type u) [Field k] (N : ℕ) :
    ReesR k →+ DirectSum ℕ (fun d => ↥(ℬCone k d)) :=
  ∑ d ∈ Finset.range N, (DirectSum.of (fun i => ↥(ℬCone k i)) d).comp (ℬConeProj k d)

lemma ℬConeSum_apply (k : Type u) [Field k] (N : ℕ) (c : ReesR k) :
    ℬConeSum k N c = ∑ d ∈ Finset.range N,
      DirectSum.of (fun i => ↥(ℬCone k i)) d (ℬConeProj k d c) := by
  unfold ℬConeSum; rw [AddMonoidHom.finsetSum_apply]; rfl

lemma ℬConeSum_eq_of_le {k : Type u} [Field k] {N : ℕ} (c : ReesR k)
    (hc : c.1.natDegree + 1 ≤ N) :
    ℬConeSum k (c.1.natDegree + 1) c = ℬConeSum k N c := by
  rw [ℬConeSum_apply, ℬConeSum_apply]
  refine Finset.sum_subset (Finset.range_mono hc) fun d _ hd => ?_
  have hlt : c.1.natDegree < d := by rw [Finset.mem_range] at hd; omega
  rw [ℬConeProj_of_lt hlt, (DirectSum.of (fun i => ↥(ℬCone k i)) d).map_zero]

lemma ℬConeDecomp_zero (k : Type u) [Field k] :
    ℬConeSum k (((0 : ReesR k).1).natDegree + 1) 0 = 0 :=
  (ℬConeSum k _).toZeroHom.map_zero'

lemma ℬConeDecomp_add (k : Type u) [Field k] (a b : ReesR k) :
    ℬConeSum k (((a + b).1).natDegree + 1) (a + b) =
      ℬConeSum k (a.1.natDegree + 1) a + ℬConeSum k (b.1.natDegree + 1) b := by
  let N : ℕ := max (a.1.natDegree + 1) (max (b.1.natDegree + 1) ((a + b).1.natDegree + 1))
  have h1 := ℬConeSum_eq_of_le (N := N) (a + b) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h2 := ℬConeSum_eq_of_le (N := N) a (le_max_left _ _)
  have h3 := ℬConeSum_eq_of_le (N := N) b (le_trans (le_max_left _ _) (le_max_right _ _))
  exact h1.trans ((AddMonoidHom.map_add' (ℬConeSum k N) a b).trans
    (congr_arg₂ (· + ·) h2.symm h3.symm))

noncomputable def ℬConeDecomp (k : Type u) [Field k] :
    ReesR k →+ DirectSum ℕ (fun d => ↥(ℬCone k d)) where
  toFun f := ℬConeSum k (f.1.natDegree + 1) f
  map_zero' := ℬConeDecomp_zero k
  map_add' := ℬConeDecomp_add k

lemma ℬConeDecomp_of (k : Type u) [Field k] (d : ℕ) (g : ↥(ℬCone k d)) :
    ℬConeDecomp k g.1 = DirectSum.of (fun i => ↥(ℬCone k i)) d g := by
  obtain ⟨r, _, hp_eq⟩ := g.2
  by_cases hr0 : r = 0
  · have hg0 : g = 0 := Subtype.ext (Subtype.ext (by
      change g.1.1 = 0; rw [hp_eq, hr0, map_zero]))
    have hv0 : g.1 = 0 := Subtype.ext (by change g.1.1 = 0; rw [hp_eq, hr0, map_zero])
    rw [hv0, hg0]
    exact (ℬConeDecomp_zero k).trans
      (DirectSum.of (fun i => ↥(ℬCone k i)) d).toZeroHom.map_zero'.symm
  · change ℬConeSum k (g.1.1.natDegree + 1) g.1 = _
    rw [ℬConeSum_apply]
    have hmem : d ∈ Finset.range (g.1.1.natDegree + 1) := by
      rw [Finset.mem_range, hp_eq, Polynomial.natDegree_monomial_eq d hr0]; omega
    refine (Finset.sum_eq_single d
      (fun i _ hid => ?_) (fun hn => (hn hmem).elim)).trans ?_
    · have hz : ℬConeProj k i g.1 = 0 := Subtype.ext (Subtype.ext (by
        change Polynomial.monomial i (g.1.1.coeff i) = 0
        rw [hp_eq, Polynomial.coeff_monomial, if_neg hid.symm, map_zero]))
      exact (congr_arg (DirectSum.of (fun j => ↥(ℬCone k j)) i) hz).trans
        (DirectSum.of (fun j => ↥(ℬCone k j)) i).toZeroHom.map_zero'
    · refine congr_arg (DirectSum.of (fun i => ↥(ℬCone k i)) d) (Subtype.ext (Subtype.ext ?_))
      change Polynomial.monomial d (g.1.1.coeff d) = g.1.1
      rw [hp_eq, Polynomial.coeff_monomial_same]

lemma ℬConeDecomp_right_inv (k : Type u) [Field k]
    (x : DirectSum ℕ (fun d => ↥(ℬCone k d))) :
    ℬConeDecomp k (DirectSum.coeAddMonoidHom (ℬCone k) x) = x := by
  let Φ := (ℬConeDecomp k).comp (DirectSum.coeAddMonoidHom (ℬCone k))
  change Φ x = x
  induction x using DirectSum.induction_on with
  | zero => exact Φ.toZeroHom.map_zero'
  | add x₁ x₂ ih₁ ih₂ =>
    exact (AddMonoidHom.map_add' Φ x₁ x₂).trans (congr_arg₂ (· + ·) ih₁ ih₂)
  | of d g =>
    exact (congr_arg (ℬConeDecomp k) (DirectSum.coeAddMonoidHom_of (ℬCone k) d g)).trans
      (ℬConeDecomp_of k d g)

noncomputable instance instGradedRingℬCone (k : Type u) [Field k] :
    GradedRing (ℬCone k) where
  one_mem := ⟨1, by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, rfl⟩
  mul_mem {_ _} a₁ a₂ := fun ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ =>
    ⟨r₁ * r₂, by rw [m₀Ideal_pow_add]; exact Submodule.mul_mem_mul hr₁ hr₂,
      by change a₁.1 * a₂.1 = _; rw [h₁, h₂, Polynomial.monomial_mul_monomial]⟩
  decompose' := ℬConeDecomp k
  left_inv f := by
    apply Subtype.ext
    have h1 : DirectSum.coeAddMonoidHom (ℬCone k) (ℬConeDecomp k f) =
        ∑ d ∈ Finset.range (f.1.natDegree + 1), (ℬConeProj k d f : ReesR k) := by
      change DirectSum.coeAddMonoidHom (ℬCone k) (ℬConeSum k (f.1.natDegree + 1) f) = _
      rw [ℬConeSum_apply, map_sum]
      exact Finset.sum_congr rfl fun d _ => DirectSum.coeAddMonoidHom_of (ℬCone k) d _
    rw [h1, AddSubmonoidClass.coe_finsetSum]
    exact (f.1.as_sum_range).symm
  right_inv := ℬConeDecomp_right_inv k

lemma proj_zero_coeff_zero {k : Type u} [Field k] (f : ReesR k) :
    (GradedRing.proj (ℬCone k) 0 f).1.coeff 0 = f.1.coeff 0 := by
  have hpr : GradedRing.proj (ℬCone k) 0 f = (ℬConeSum k (f.1.natDegree + 1) f 0 : ↥(ℬCone k 0)) := rfl
  rw [hpr]
  rw [ℬConeSum_apply, DFinsupp.finsetSum_apply]
  have hmem : (0 : ℕ) ∈ Finset.range (f.1.natDegree + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
  rw [Finset.sum_eq_single 0
    (fun d _ hd => by rw [DirectSum.of_eq_of_ne d 0 _ hd.symm])
    (fun hn => (hn hmem).elim), DirectSum.of_eq_same]
  change (Polynomial.monomial 0 (f.1.coeff 0)).coeff 0 = f.1.coeff 0
  exact Polynomial.coeff_monomial_same 0 (f.1.coeff 0)

noncomputable def ℬZeroEquiv (k : Type u) [Field k] : ↥(ℬCone k 0) ≃+* RCone k where
  toFun g := g.1.1.coeff 0
  invFun r := ⟨⟨Polynomial.C r, reesAlgebra.monomial_mem.mpr
    (by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)⟩,
    r, by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, rfl⟩
  left_inv g := by
    rcases g with ⟨⟨p, _⟩, r, _, hp_eq⟩
    apply Subtype.ext; apply Subtype.ext; dsimp only at hp_eq ⊢
    rw [hp_eq, Polynomial.coeff_monomial_same, Polynomial.monomial_zero_left]
  right_inv r := Polynomial.coeff_C_zero
  map_mul' g₁ g₂ := Polynomial.mul_coeff_zero g₁.1.1 g₂.1.1
  map_add' g₁ g₂ := Polynomial.coeff_add g₁.1.1 g₂.1.1 0

instance instFiniteTypeℬZero (k : Type u) [Field k] :
    Algebra.FiniteType ↥(ℬCone k 0) (ReesR k) := by
  obtain ⟨S, hS⟩ := (inferInstance : Algebra.FiniteType (RCone k) (ReesR k)).out
  refine ⟨⟨S, top_unique fun f _ => ?_⟩⟩
  have hf : f ∈ Algebra.adjoin (RCone k) (S : Set (ReesR k)) := hS ▸ Algebra.mem_top
  refine Algebra.adjoin_induction
    (p := fun f _ => f ∈ Algebra.adjoin ↥(ℬCone k 0) (S : Set (ReesR k)))
    (fun s hs => Algebra.subset_adjoin hs)
    (fun r => Subalgebra.algebraMap_mem _ ((ℬZeroEquiv k).symm r))
    (fun _ _ _ _ h1 h2 => Subalgebra.add_mem _ h1 h2)
    (fun _ _ _ _ h1 h2 => Subalgebra.mul_mem _ h1 h2) hf

noncomputable def T₀ (k : Type u) [Field k] : ReesR k :=
  ⟨Polynomial.monomial 1 (x₀R k),
    reesAlgebra.monomial_mem.mpr (by rw [Submodule.pow_one]; exact Ideal.subset_span (by simp))⟩

noncomputable def T₁ (k : Type u) [Field k] : ReesR k :=
  ⟨Polynomial.monomial 1 (y₀R k),
    reesAlgebra.monomial_mem.mpr (by rw [Submodule.pow_one]; exact Ideal.subset_span (by simp))⟩

noncomputable def T₂ (k : Type u) [Field k] : ReesR k :=
  ⟨Polynomial.monomial 1 (z₀R k),
    reesAlgebra.monomial_mem.mpr (by rw [Submodule.pow_one]; exact Ideal.subset_span (by simp))⟩

lemma T₀_mem (k : Type u) [Field k] : T₀ k ∈ ℬCone k 1 :=
  ⟨x₀R k, by rw [show (m₀Ideal k) ^ 1 = m₀Ideal k from Submodule.pow_one _]; exact Ideal.subset_span (by simp), rfl⟩

lemma T₁_mem (k : Type u) [Field k] : T₁ k ∈ ℬCone k 1 :=
  ⟨y₀R k, by rw [show (m₀Ideal k) ^ 1 = m₀Ideal k from Submodule.pow_one _]; exact Ideal.subset_span (by simp), rfl⟩

lemma T₂_mem (k : Type u) [Field k] : T₂ k ∈ ℬCone k 1 :=
  ⟨z₀R k, by rw [show (m₀Ideal k) ^ 1 = m₀Ideal k from Submodule.pow_one _]; exact Ideal.subset_span (by simp), rfl⟩

lemma T_cone_rel (k : Type u) [Field k] :
    (T₁ k) ^ 2 * T₂ k = (T₀ k) ^ 3 - T₀ k * (T₂ k) ^ 2 := by
  apply Subtype.ext
  change Polynomial.monomial 1 (y₀R k) ^ 2 * Polynomial.monomial 1 (z₀R k) =
    Polynomial.monomial 1 (x₀R k) ^ 3 -
      Polynomial.monomial 1 (x₀R k) * Polynomial.monomial 1 (z₀R k) ^ 2
  simp only [Polynomial.monomial_pow, Polynomial.monomial_mul_monomial, ← map_sub]
  rw [cone_rel]

noncomputable abbrev X'Sch (k : Type u) [Field k] : Scheme.{u} :=
  Proj (ℬCone k)

noncomputable def rConeToℬZero (k : Type u) [Field k] : RCone k →+* ↥(ℬCone k 0) where
  toFun := (ℬZeroEquiv k).symm
  map_one' := map_one (ℬZeroEquiv k).symm
  map_mul' := map_mul (ℬZeroEquiv k).symm
  map_zero' := map_zero (ℬZeroEquiv k).symm
  map_add' := map_add (ℬZeroEquiv k).symm

noncomputable def fMor (k : Type u) [Field k] : X'Sch k ⟶ XSch k :=
  Proj.toSpecZero (ℬCone k) ≫ Spec.map (CommRingCat.ofHom (rConeToℬZero k))

noncomputable def πX' (k : Type u) [Field k] : X'Sch k ⟶ Spec (CommRingCat.of k) :=
  fMor k ≫ πX k

instance instIsIsoSpecℬZero (k : Type u) [Field k] :
    IsIso (Spec.map (CommRingCat.ofHom (rConeToℬZero k))) := by
  let inv : ↥(ℬCone k 0) →+* RCone k :=
    { toFun := ℬZeroEquiv k
      map_one' := map_one (ℬZeroEquiv k)
      map_mul' := map_mul (ℬZeroEquiv k)
      map_zero' := map_zero (ℬZeroEquiv k)
      map_add' := map_add (ℬZeroEquiv k) }
  refine ⟨⟨Spec.map (CommRingCat.ofHom inv), ?_, ?_⟩⟩
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (rConeToℬZero k).comp inv = RingHom.id _ from
        RingHom.ext fun x => (ℬZeroEquiv k).symm_apply_apply x,
      CommRingCat.ofHom_id, Spec.map_id]
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show inv.comp (rConeToℬZero k) = RingHom.id _ from
        RingHom.ext fun x => (ℬZeroEquiv k).apply_symm_apply x,
      CommRingCat.ofHom_id, Spec.map_id]

instance instIsProperFMor (k : Type u) [Field k] : IsProper (fMor k) := by
  unfold fMor; infer_instance

instance instIsSeparatedPiX' (k : Type u) [Field k] : IsSeparated (πX' k) := by
  unfold πX' fMor; infer_instance

instance instLocallyOfFiniteTypePiX' (k : Type u) [Field k] : LocallyOfFiniteType (πX' k) := by
  have _ : LocallyOfFiniteType (πX k) := by
    rw [πX, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k (RCone k))
  unfold πX' fMor; infer_instance

instance instQuasiCompactPiX' (k : Type u) [Field k] : QuasiCompact (πX' k) := by
  unfold πX' fMor; infer_instance

noncomputable def U₂Open (k : Type u) [Field k] : (X'Sch k).Opens :=
  Proj.basicOpen (ℬCone k) (T₂ k)

noncomputable def U₁Open (k : Type u) [Field k] : (X'Sch k).Opens :=
  Proj.basicOpen (ℬCone k) (T₁ k)

lemma U₂_sup_U₁_eq_top (k : Type u) [Field k] : U₂Open k ⊔ U₁Open k = ⊤ := by
  rw [eq_top_iff]
  intro (p : ProjectiveSpectrum (ℬCone k)) _
  by_contra hnot
  have hT₂ : T₂ k ∈ p.asHomogeneousIdeal := by
    by_contra h2; exact hnot (Or.inl h2)
  have hT₁ : T₁ k ∈ p.asHomogeneousIdeal := by
    by_contra h1; exact hnot (Or.inr h1)
  have hT₀ : T₀ k ∈ p.asHomogeneousIdeal := p.isPrime.mem_of_pow_mem 3 (by
    have h : (T₀ k) ^ 3 = (T₁ k) ^ 2 * T₂ k + T₀ k * (T₂ k) ^ 2 := by
      linear_combination -(T_cone_rel k)
    rw [h]
    exact p.asHomogeneousIdeal.toIdeal.add_mem
      (p.asHomogeneousIdeal.toIdeal.mul_mem_left _ hT₂)
      (p.asHomogeneousIdeal.toIdeal.mul_mem_left _
        (p.asHomogeneousIdeal.toIdeal.pow_mem_of_mem hT₂ 2 two_pos)))
  have hdeg1 : ∀ s ∈ m₀Ideal k, ∀ hs : Polynomial.monomial 1 s ∈ reesAlgebra (R := RCone k) (m₀Ideal k),
      (⟨Polynomial.monomial 1 s, hs⟩ : ReesR k) ∈ p.asHomogeneousIdeal.toIdeal := fun s hs =>
    Submodule.span_induction
      (fun g hg _ => by rcases hg with rfl | rfl | rfl; exact hT₀; exact hT₁; exact hT₂)
      (fun _ => by convert p.asHomogeneousIdeal.toIdeal.zero_mem; ext; simp)
      (fun s₁ s₂ hs₁ hs₂ ih₁ ih₂ _ => by
        have h1₁ := reesAlgebra.monomial_mem.mpr
          (show s₁ ∈ (m₀Ideal k) ^ 1 by rwa [show (m₀Ideal k) ^ 1 = m₀Ideal k from Submodule.pow_one _])
        have h1₂ := reesAlgebra.monomial_mem.mpr
          (show s₂ ∈ (m₀Ideal k) ^ 1 by rwa [show (m₀Ideal k) ^ 1 = m₀Ideal k from Submodule.pow_one _])
        have hsum := p.asHomogeneousIdeal.toIdeal.add_mem (ih₁ h1₁) (ih₂ h1₂)
        convert hsum using 1; apply Subtype.ext; exact map_add (Polynomial.monomial 1) s₁ s₂)
      (fun c s₁ hs₁ ih₁ _ => by
        have h1 := reesAlgebra.monomial_mem.mpr
          (show s₁ ∈ (m₀Ideal k) ^ 1 by rwa [show (m₀Ideal k) ^ 1 = m₀Ideal k from Submodule.pow_one _])
        have hc0 : Polynomial.C c ∈ reesAlgebra (R := RCone k) (m₀Ideal k) :=
          reesAlgebra.monomial_mem.mpr
            (by rw [show (m₀Ideal k) ^ 0 = 1 from Submodule.pow_zero _, Ideal.one_eq_top]; exact Submodule.mem_top)
        have hmul := p.asHomogeneousIdeal.toIdeal.mul_mem_left (⟨Polynomial.C c, hc0⟩ : ReesR k) (ih₁ h1)
        convert hmul using 1; apply Subtype.ext
        change Polynomial.monomial 1 (c * s₁) = Polynomial.monomial 0 c * Polynomial.monomial 1 s₁
        rw [Polynomial.monomial_mul_monomial, zero_add]) hs
  have hpow : ∀ d : ℕ, 1 ≤ d → (ℬCone k d : Set (ReesR k)) ⊆ p.asHomogeneousIdeal := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base =>
      rintro f ⟨r, hr, hf⟩; rw [show (m₀Ideal k) ^ 1 = m₀Ideal k from Submodule.pow_one _] at hr
      exact (show (⟨Polynomial.monomial 1 r, hf ▸ f.2⟩ : ReesR k) = f from Subtype.ext hf.symm) ▸ hdeg1 r hr (hf ▸ f.2)
    | succ d _ ih =>
      rintro f ⟨r, hr, hf⟩; rw [show (m₀Ideal k) ^ (d + 1) = (m₀Ideal k) ^ d * m₀Ideal k from Submodule.pow_succ (m₀Ideal k)] at hr
      have hm : ∀ s ∈ (m₀Ideal k) ^ d * m₀Ideal k,
          ∃ g : ReesR k, g.1 = Polynomial.monomial (d + 1) s ∧
            g ∈ p.asHomogeneousIdeal.toIdeal := fun s hs =>
        Submodule.mul_induction_on hs
          (fun a ha b hb => by
            let fa : ReesR k := ⟨Polynomial.monomial d a, reesAlgebra.monomial_mem.mpr ha⟩
            let fb : ReesR k := ⟨Polynomial.monomial 1 b,
              reesAlgebra.monomial_mem.mpr (by rwa [Submodule.pow_one])⟩
            refine ⟨fa * fb, ?_, p.asHomogeneousIdeal.toIdeal.mul_mem_right fb (ih ⟨a, ha, rfl⟩)⟩
            change Polynomial.monomial d a * Polynomial.monomial 1 b = _
            rw [Polynomial.monomial_mul_monomial])
          (fun s₁ s₂ ⟨g₁, hg₁, hp₁⟩ ⟨g₂, hg₂, hp₂⟩ =>
            ⟨g₁ + g₂, by change g₁.1 + g₂.1 = _; rw [hg₁, hg₂, map_add],
              p.asHomogeneousIdeal.toIdeal.add_mem hp₁ hp₂⟩)
      obtain ⟨g, hg, hgp⟩ := hm r hr
      exact (show g = f from Subtype.ext (hg.trans hf.symm)) ▸ hgp
  refine p.not_irrelevant_le fun f hf => ?_
  have hsum : f = ∑ d ∈ f.1.support,
      (⟨Polynomial.monomial d (f.1.coeff d),
        reesAlgebra.monomial_mem.mpr ((mem_reesAlgebra_iff (m₀Ideal k) f.1).mp f.2 d)⟩ : ReesR k) := by
    apply Subtype.ext
    have hc : (∑ d ∈ f.1.support,
        (⟨Polynomial.monomial d (f.1.coeff d),
          reesAlgebra.monomial_mem.mpr ((mem_reesAlgebra_iff (m₀Ideal k) f.1).mp f.2 d)⟩ : ReesR k)).1 =
        ∑ d ∈ f.1.support, Polynomial.monomial d (f.1.coeff d) := by
      change (reesAlgebra (R := RCone k) (m₀Ideal k)).val _ = _; rw [map_sum]; rfl
    rw [hc, ← f.1.as_sum_support]
  rw [hsum]
  refine p.asHomogeneousIdeal.toIdeal.sum_mem fun d hd => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have hproj : GradedRing.proj (ℬCone k) 0 f = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff (ℬCone k) f).mp hf
    have h0 : f.1.coeff 0 = 0 := by rw [← proj_zero_coeff_zero, hproj]; rfl
    exact (Polynomial.notMem_support_iff.mpr h0 hd).elim
  · exact hpow d hdpos ⟨f.1.coeff d, (mem_reesAlgebra_iff (m₀Ideal k) f.1).mp f.2 d, rfl⟩

lemma mem_U₂_or_U₁ (k : Type u) [Field k] (x : X'Sch k) :
    x ∈ U₂Open k ∨ x ∈ U₁Open k := by
  have hx : x ∈ U₂Open k ⊔ U₁Open k := by rw [U₂_sup_U₁_eq_top]; trivial
  exact hx

lemma m₀_pow_div_z₀_pow {k : Type u} [Field k] (d : ℕ) {r : RCone k}
    (hr : r ∈ (m₀Ideal k) ^ d) :
    ∃ P : Polynomial (A₂ k), r.1 = P * Polynomial.X ^ d := by
  induction d generalizing r with
  | zero => exact ⟨r.1, by simp⟩
  | succ d ih =>
    rw [show (m₀Ideal k) ^ (d + 1) = (m₀Ideal k) ^ d * m₀Ideal k from Submodule.pow_succ (m₀Ideal k)] at hr
    refine Submodule.mul_induction_on hr
      (fun a ha b hb => by
        obtain ⟨Pa, hPa⟩ := ih ha
        obtain ⟨Pb, hPb⟩ : ∃ Pb : Polynomial (A₂ k), b.1 = Pb * Polynomial.X :=
          Submodule.span_induction
            (fun g hg => by
              rcases hg with rfl | rfl | rfl
              · exact ⟨Polynomial.C (xA₂ k), rfl⟩
              · exact ⟨Polynomial.C (yA₂ k), rfl⟩
              · exact ⟨1, by simp [z₀R, z₀Raw]⟩)
            ⟨0, by simp⟩
            (fun b₁ b₂ _ _ ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ =>
              ⟨P₁ + P₂, by change b₁.1 + b₂.1 = _; rw [h₁, h₂, add_mul]⟩)
            (fun c b₁ _ ⟨P₁, h₁⟩ =>
              ⟨c.1 * P₁, by change c.1 * b₁.1 = _; rw [h₁, mul_assoc]⟩) hb
        exact ⟨Pa * Pb, by change a.1 * b.1 = _; rw [hPa, hPb, pow_succ]; ring⟩)
      (fun r₁ r₂ ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ =>
        ⟨P₁ + P₂, by change r₁.1 + r₂.1 = _; rw [h₁, h₂, add_mul]⟩)

lemma m₀_pow_div_y₀_pow {k : Type u} [Field k] [CharZero k] (d : ℕ) {r : RCone k}
    (hr : r ∈ (m₀Ideal k) ^ d) :
    ∃ Q : Polynomial (A₁ k), rConeToPolyA₁ k r = Q * Polynomial.X ^ d := by
  induction d generalizing r with
  | zero => exact ⟨rConeToPolyA₁ k r, by simp⟩
  | succ d ih =>
    rw [show (m₀Ideal k) ^ (d + 1) = (m₀Ideal k) ^ d * m₀Ideal k from Submodule.pow_succ (m₀Ideal k)] at hr
    refine Submodule.mul_induction_on hr
      (fun a ha b hb => by
        obtain ⟨Qa, hQa⟩ := ih ha
        obtain ⟨Qb, hQb⟩ : ∃ Qb : Polynomial (A₁ k), rConeToPolyA₁ k b = Qb * Polynomial.X :=
          Submodule.span_induction
            (fun g hg => by
              rcases hg with rfl | rfl | rfl
              · exact ⟨Polynomial.C (uA₁ k), rConeToPolyA₁_x₀ k⟩
              · exact ⟨1, by simp [rConeToPolyA₁_y₀]⟩
              · exact ⟨Polynomial.C (wA₁ k), rConeToPolyA₁_z₀ k⟩)
            ⟨0, by simp⟩
            (fun _ _ _ _ ⟨Q₁, h₁⟩ ⟨Q₂, h₂⟩ => ⟨Q₁ + Q₂, by rw [map_add, h₁, h₂, add_mul]⟩)
            (fun c b₁ _ ⟨Q₁, h₁⟩ => ⟨rConeToPolyA₁ k c * Q₁, by change rConeToPolyA₁ k (c * b₁) = _; rw [map_mul, h₁, mul_assoc]⟩) hb
        exact ⟨Qa * Qb, by rw [map_mul, hQa, hQb, pow_succ]; ring⟩)
      (fun _ _ ⟨Q₁, h₁⟩ ⟨Q₂, h₂⟩ => ⟨Q₁ + Q₂, by rw [map_add, h₁, h₂, add_mul]⟩)

/-- Factored evaluation `Away (ℬCone k) (T₂ k) →+* Localization.Away (X : A₂[X])` (`T ↦ X⁻¹`). -/
def reesι (k : Type u) [Field k] : ReesR k →+* Polynomial (RCone k) where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable abbrev LocXA₂ (k : Type u) [Field k] : Type u :=
  Localization.Away (Polynomial.X : Polynomial (A₂ k))

noncomputable abbrev LocXA₁ (k : Type u) [Field k] : Type u :=
  Localization.Away (Polynomial.X : Polynomial (A₁ k))

noncomputable def evReesT₂ (k : Type u) [Field k] : ReesR k →+* LocXA₂ k :=
  (Polynomial.eval₂RingHom ((algebraMap (Polynomial (A₂ k)) (LocXA₂ k)).comp (rConeι k))
    (IsLocalization.Away.invSelf (S := LocXA₂ k) (Polynomial.X : Polynomial (A₂ k)))).comp
    (reesι k)

lemma evReesT₂_T₂ (k : Type u) [Field k] : evReesT₂ k (T₂ k) = 1 := by
  change Polynomial.eval₂ _ _ (Polynomial.monomial 1 (z₀R k)) = 1
  rw [Polynomial.eval₂_monomial, pow_one]
  exact IsLocalization.Away.mul_invSelf (S := LocXA₂ k) (Polynomial.X : Polynomial (A₂ k))

noncomputable def evAwayT₂ (k : Type u) [Field k] :
    HomogeneousLocalization.Away (ℬCone k) (T₂ k) →+* LocXA₂ k :=
  (IsLocalization.Away.lift (T₂ k) (g := evReesT₂ k)
    ((evReesT₂_T₂ k).symm ▸ isUnit_one)).comp
    (algebraMap (HomogeneousLocalization.Away (ℬCone k) (T₂ k)) (Localization.Away (T₂ k)))

lemma evAwayT₂_mk (k : Type u) [Field k] (n : ℕ) (a : ReesR k) (ha : a ∈ ℬCone k (n • 1))
    (r : RCone k) (har : a.1 = Polynomial.monomial n r) :
    evAwayT₂ k (HomogeneousLocalization.Away.mk (ℬCone k) (T₂_mem k) n a ha) =
      algebraMap (Polynomial (A₂ k)) (LocXA₂ k) r.1 *
        (IsLocalization.Away.invSelf (S := LocXA₂ k) (Polynomial.X : Polynomial (A₂ k))) ^ n := by
  have hu : IsUnit (evReesT₂ k (T₂ k)) := (evReesT₂_T₂ k).symm ▸ isUnit_one
  change IsLocalization.Away.lift (T₂ k) (g := evReesT₂ k) hu
    (HomogeneousLocalization.Away.mk (ℬCone k) (T₂_mem k) n a ha).val = _
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
  refine (IsLocalization.lift_mk'_spec (S := Localization.Away (T₂ k)) _ _ _ _).mpr ?_
  show evReesT₂ k a = evReesT₂ k ((T₂ k) ^ n) * _
  rw [map_pow, evReesT₂_T₂, one_pow, one_mul]
  change Polynomial.eval₂ _ _ a.1 = _
  rw [har, Polynomial.eval₂_monomial]; rfl

lemma evAwayT₂_fromZero (k : Type u) [Field k] (r : RCone k) :
    evAwayT₂ k (HomogeneousLocalization.fromZeroRingHom (ℬCone k) _
      ((ℬZeroEquiv k).symm r)) =
      algebraMap (Polynomial (A₂ k)) (LocXA₂ k) r.1 := by
  have hu : IsUnit (evReesT₂ k (T₂ k)) := (evReesT₂_T₂ k).symm ▸ isUnit_one
  change IsLocalization.Away.lift (T₂ k) (g := evReesT₂ k) hu
    (Localization.mk ((ℬZeroEquiv k).symm r).1 1) = _
  rw [Localization.mk_one_eq_algebraMap,
    IsLocalization.Away.lift_eq (T₂ k) (g := evReesT₂ k) hu]
  change Polynomial.eval₂ _ _ (Polynomial.C r) = _
  rw [Polynomial.eval₂_C]; rfl

lemma evAwayT₂_range (k : Type u) [Field k]
    (z : HomogeneousLocalization.Away (ℬCone k) (T₂ k)) :
    ∃ P : Polynomial (A₂ k),
      evAwayT₂ k z = algebraMap (Polynomial (A₂ k)) (LocXA₂ k) P := by
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (ℬCone k) (T₂_mem k) z
  have ha' : a ∈ ℬCone k n := by rwa [smul_eq_mul, mul_one] at ha
  obtain ⟨r, hr, har⟩ := ha'
  obtain ⟨P, hP⟩ := m₀_pow_div_z₀_pow n hr
  refine ⟨P, ?_⟩
  rw [evAwayT₂_mk k n a ha r har, hP, map_mul, mul_assoc, map_pow, ← mul_pow,
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

noncomputable def awayT₂Hom (k : Type u) [Field k] :
    HomogeneousLocalization.Away (ℬCone k) (T₂ k) →+* Polynomial (A₂ k) :=
  have hinj : Function.Injective (algebraMap (Polynomial (A₂ k)) (LocXA₂ k)) :=
    IsLocalization.injective (LocXA₂ k)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
  have hfn : ∀ z, algebraMap (Polynomial (A₂ k)) (LocXA₂ k)
      (Classical.choose (evAwayT₂_range k z)) = evAwayT₂ k z :=
    fun z => (Classical.choose_spec (evAwayT₂_range k z)).symm
  { toFun := fun z => Classical.choose (evAwayT₂_range k z)
    map_one' := hinj ((hfn 1).trans ((evAwayT₂ k).map_one.trans (RingHom.map_one _).symm))
    map_mul' := fun z₁ z₂ => hinj ((hfn _).trans (((evAwayT₂ k).map_mul z₁ z₂).trans
      ((congr_arg₂ (· * ·) (hfn z₁).symm (hfn z₂).symm).trans (RingHom.map_mul _ _ _).symm)))
    map_zero' := hinj ((hfn 0).trans ((evAwayT₂ k).map_zero.trans (RingHom.map_zero _).symm))
    map_add' := fun z₁ z₂ => hinj ((hfn _).trans (((evAwayT₂ k).map_add z₁ z₂).trans
      ((congr_arg₂ (· + ·) (hfn z₁).symm (hfn z₂).symm).trans (RingHom.map_add _ _ _).symm))) }

lemma awayT₂Hom_spec (k : Type u) [Field k]
    (z : HomogeneousLocalization.Away (ℬCone k) (T₂ k)) :
    algebraMap (Polynomial (A₂ k)) (LocXA₂ k) (awayT₂Hom k z) = evAwayT₂ k z :=
  (Classical.choose_spec (evAwayT₂_range k z)).symm

lemma awayT₂Hom_bijective (k : Type u) [Field k] :
    Function.Bijective (awayT₂Hom k) := by
  have hinjL : Function.Injective (algebraMap (Polynomial (A₂ k)) (LocXA₂ k)) :=
    IsLocalization.injective (LocXA₂ k)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
  let φ := awayT₂Hom k
  have hspec := awayT₂Hom_spec k
  refine ⟨fun z₁ z₂ h => ?_, ?_⟩
  · have hev : evAwayT₂ k z₁ = evAwayT₂ k z₂ := by rw [← hspec, ← hspec, h]
    obtain ⟨n₁, a₁, ha₁, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (ℬCone k) (T₂_mem k) z₁
    obtain ⟨n₂, a₂, ha₂, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (ℬCone k) (T₂_mem k) z₂
    obtain ⟨r₁, _, h₁⟩ : a₁ ∈ ℬCone k n₁ := by rwa [smul_eq_mul, mul_one] at ha₁
    obtain ⟨r₂, _, h₂⟩ : a₂ ∈ ℬCone k n₂ := by rwa [smul_eq_mul, mul_one] at ha₂
    rw [evAwayT₂_mk k n₁ a₁ ha₁ r₁ h₁, evAwayT₂_mk k n₂ a₂ ha₂ r₂ h₂] at hev
    have hcancel : ∀ (P : Polynomial (A₂ k)) (a b : ℕ),
        algebraMap (Polynomial (A₂ k)) (LocXA₂ k) P *
          (IsLocalization.Away.invSelf  Polynomial.X) ^ a *
          algebraMap (Polynomial (A₂ k)) (LocXA₂ k) (Polynomial.X ^ (a + b)) =
        algebraMap (Polynomial (A₂ k)) (LocXA₂ k) (P * Polynomial.X ^ b) := fun P a b => by
      rw [pow_add, map_mul, ← mul_assoc, mul_assoc (algebraMap _ _ P), map_pow, ← mul_pow,
        mul_comm (IsLocalization.Away.invSelf (S := LocXA₂ k) (Polynomial.X : Polynomial (A₂ k))), IsLocalization.Away.mul_invSelf (S := LocXA₂ k) (Polynomial.X : Polynomial (A₂ k)), one_pow, mul_one, map_mul]
    have hr_eq : r₁ * (z₀R k) ^ n₂ = r₂ * (z₀R k) ^ n₁ := Subtype.ext <| hinjL <| by
      have hc := congr_arg (· * algebraMap (Polynomial (A₂ k)) (LocXA₂ k) (Polynomial.X ^ (n₁ + n₂))) hev
      rwa [hcancel r₁.1 n₁ n₂, add_comm n₁ n₂, hcancel r₂.1 n₂ n₁] at hc
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    rw [mul_comm ((T₂ k) ^ n₂), mul_comm ((T₂ k) ^ n₁)]
    apply Subtype.ext
    show a₁.1 * (T₂ k).1 ^ n₂ = a₂.1 * (T₂ k).1 ^ n₁
    rw [h₁, h₂]; change Polynomial.monomial n₁ r₁ * (Polynomial.monomial 1 (z₀R k)) ^ n₂ =
      Polynomial.monomial n₂ r₂ * (Polynomial.monomial 1 (z₀R k)) ^ n₁
    simp only [Polynomial.monomial_pow, Polynomial.monomial_mul_monomial, one_mul]
    rw [add_comm n₂ n₁, hr_eq]
  · let mk1 : ∀ (r : RCone k), r ∈ m₀Ideal k →
        HomogeneousLocalization.Away (ℬCone k) (T₂ k) := fun r hr =>
      HomogeneousLocalization.Away.mk (ℬCone k) (T₂_mem k) 1
        ⟨Polynomial.monomial 1 r, reesAlgebra.monomial_mem.mpr (by rwa [show (m₀Ideal k) ^ 1 = m₀Ideal k from Submodule.pow_one _])⟩
        ⟨r, by rwa [smul_eq_mul, mul_one, pow_one], rfl⟩
    have hmk1 : ∀ (r : RCone k) (hr : r ∈ m₀Ideal k) (P : Polynomial (A₂ k)),
        r.1 = P * Polynomial.X → φ (mk1 r hr) = P := fun r hr P hP => hinjL (by
      rw [hspec, show evAwayT₂ k (mk1 r hr) = _ from evAwayT₂_mk k 1 _ _ r rfl, pow_one, hP, map_mul, mul_assoc,
        IsLocalization.Away.mul_invSelf, mul_one])
    have hZ : (Polynomial.X : Polynomial (A₂ k)) ∈ φ.range :=
      ⟨HomogeneousLocalization.fromZeroRingHom (ℬCone k) _ ((ℬZeroEquiv k).symm (z₀R k)),
        hinjL (by rw [hspec, evAwayT₂_fromZero]; rfl)⟩
    intro P
    induction P using Polynomial.induction_on' with
    | add _ _ h1 h2 => exact φ.range.add_mem h1 h2
    | monomial m α =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      refine φ.range.mul_mem ?_ (φ.range.pow_mem hZ m)
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective α
      induction q using MvPolynomial.induction_on with
      | C c =>
        exact ⟨HomogeneousLocalization.fromZeroRingHom (ℬCone k) _
          ((ℬZeroEquiv k).symm (algebraMap k (RCone k) c)),
          hinjL (by rw [hspec, evAwayT₂_fromZero]; rfl)⟩
      | add _ _ h1 h2 => rw [map_add, map_add]; exact φ.range.add_mem h1 h2
      | mul_X _ i ih =>
        rw [map_mul, map_mul]; refine φ.range.mul_mem ih ?_
        fin_cases i
        · exact ⟨mk1 (x₀R k) (Ideal.subset_span (by simp)), hmk1 (x₀R k) (Ideal.subset_span (by simp)) _ rfl⟩
        · exact ⟨mk1 (y₀R k) (Ideal.subset_span (by simp)), hmk1 (y₀R k) (Ideal.subset_span (by simp)) _ rfl⟩

noncomputable def awayT₂Equiv (k : Type u) [Field k] :
    HomogeneousLocalization.Away (ℬCone k) (T₂ k) ≃+* Polynomial (A₂ k) :=
  RingEquiv.ofBijective (awayT₂Hom k) (awayT₂Hom_bijective k)

lemma algebraMap_awayT₂Equiv (k : Type u) [Field k]
    (z : HomogeneousLocalization.Away (ℬCone k) (T₂ k)) :
    algebraMap (Polynomial (A₂ k)) (LocXA₂ k)
      (awayT₂Equiv k z) = evAwayT₂ k z := by
  exact (Classical.choose_spec (_ : ∃ P : Polynomial (A₂ k),
    evAwayT₂ k z = algebraMap (Polynomial (A₂ k)) _ P)).symm

lemma awayT₂Equiv_fromZero (k : Type u) [Field k] (r : RCone k) :
    awayT₂Equiv k (HomogeneousLocalization.fromZeroRingHom (ℬCone k) _
      ((ℬZeroEquiv k).symm r)) = r.1 :=
  IsLocalization.injective (LocXA₂ k)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
    ((algebraMap_awayT₂Equiv k _).trans (evAwayT₂_fromZero k r))

/-- Factored evaluation `Away (ℬCone k) (T₁ k) →+* Localization.Away (X : A₁[X])` (`T ↦ X⁻¹`). -/
noncomputable def evReesT₁ (k : Type u) [Field k] [CharZero k] : ReesR k →+* LocXA₁ k :=
  (Polynomial.eval₂RingHom
    ((algebraMap (Polynomial (A₁ k)) (LocXA₁ k)).comp (rConeToPolyA₁ k).toRingHom)
    (IsLocalization.Away.invSelf (S := LocXA₁ k) (Polynomial.X : Polynomial (A₁ k)))).comp
    (reesι k)

lemma evReesT₁_T₁ (k : Type u) [Field k] [CharZero k] : evReesT₁ k (T₁ k) = 1 := by
  change Polynomial.eval₂ _ _ (Polynomial.monomial 1 (y₀R k)) = 1
  rw [Polynomial.eval₂_monomial, pow_one]
  change algebraMap (Polynomial (A₁ k)) (LocXA₁ k) (rConeToPolyA₁ k (y₀R k)) * _ = 1
  rw [rConeToPolyA₁_y₀]
  exact IsLocalization.Away.mul_invSelf (S := LocXA₁ k) (Polynomial.X : Polynomial (A₁ k))

noncomputable def evAwayT₁ (k : Type u) [Field k] [CharZero k] :
    HomogeneousLocalization.Away (ℬCone k) (T₁ k) →+* LocXA₁ k :=
  (IsLocalization.Away.lift (T₁ k) (g := evReesT₁ k)
    ((evReesT₁_T₁ k).symm ▸ isUnit_one)).comp
    (algebraMap (HomogeneousLocalization.Away (ℬCone k) (T₁ k)) (Localization.Away (T₁ k)))

lemma evAwayT₁_mk (k : Type u) [Field k] [CharZero k] (n : ℕ) (a : ReesR k)
    (ha : a ∈ ℬCone k (n • 1)) (r : RCone k) (har : a.1 = Polynomial.monomial n r) :
    evAwayT₁ k (HomogeneousLocalization.Away.mk (ℬCone k) (T₁_mem k) n a ha) =
      algebraMap (Polynomial (A₁ k)) (LocXA₁ k) (rConeToPolyA₁ k r) *
        (IsLocalization.Away.invSelf (S := LocXA₁ k) (Polynomial.X : Polynomial (A₁ k))) ^ n := by
  have hu : IsUnit (evReesT₁ k (T₁ k)) := (evReesT₁_T₁ k).symm ▸ isUnit_one
  change IsLocalization.Away.lift (T₁ k) (g := evReesT₁ k) hu
    (HomogeneousLocalization.Away.mk (ℬCone k) (T₁_mem k) n a ha).val = _
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
  refine (IsLocalization.lift_mk'_spec (S := Localization.Away (T₁ k)) _ _ _ _).mpr ?_
  show evReesT₁ k a = evReesT₁ k ((T₁ k) ^ n) * _
  rw [map_pow, evReesT₁_T₁, one_pow, one_mul]
  change Polynomial.eval₂ _ _ a.1 = _
  rw [har, Polynomial.eval₂_monomial]; rfl

lemma evAwayT₁_fromZero (k : Type u) [Field k] [CharZero k] (r : RCone k) :
    evAwayT₁ k (HomogeneousLocalization.fromZeroRingHom (ℬCone k) _
      ((ℬZeroEquiv k).symm r)) =
      algebraMap (Polynomial (A₁ k)) (LocXA₁ k) (rConeToPolyA₁ k r) := by
  have hu : IsUnit (evReesT₁ k (T₁ k)) := (evReesT₁_T₁ k).symm ▸ isUnit_one
  change IsLocalization.Away.lift (T₁ k) (g := evReesT₁ k) hu
    (Localization.mk ((ℬZeroEquiv k).symm r).1 1) = _
  rw [Localization.mk_one_eq_algebraMap,
    IsLocalization.Away.lift_eq (T₁ k) (g := evReesT₁ k) hu]
  change Polynomial.eval₂ _ _ (Polynomial.C r) = _
  rw [Polynomial.eval₂_C]; rfl

lemma evAwayT₁_range (k : Type u) [Field k] [CharZero k]
    (z : HomogeneousLocalization.Away (ℬCone k) (T₁ k)) :
    ∃ Q : Polynomial (A₁ k),
      evAwayT₁ k z = algebraMap (Polynomial (A₁ k)) (LocXA₁ k) Q := by
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (ℬCone k) (T₁_mem k) z
  have ha' : a ∈ ℬCone k n := by rwa [smul_eq_mul, mul_one] at ha
  obtain ⟨r, hr, har⟩ := ha'
  obtain ⟨Q, hQ⟩ := m₀_pow_div_y₀_pow n hr
  refine ⟨Q, ?_⟩
  rw [evAwayT₁_mk k n a ha r har, hQ, map_mul, mul_assoc, map_pow, ← mul_pow,
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

noncomputable def awayT₁Hom (k : Type u) [Field k] [CharZero k] :
    HomogeneousLocalization.Away (ℬCone k) (T₁ k) →+* Polynomial (A₁ k) :=
  have hinj : Function.Injective (algebraMap (Polynomial (A₁ k)) (LocXA₁ k)) :=
    IsLocalization.injective (LocXA₁ k)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
  have hfn : ∀ z, algebraMap (Polynomial (A₁ k)) (LocXA₁ k)
      (Classical.choose (evAwayT₁_range k z)) = evAwayT₁ k z :=
    fun z => (Classical.choose_spec (evAwayT₁_range k z)).symm
  { toFun := fun z => Classical.choose (evAwayT₁_range k z)
    map_one' := hinj ((hfn 1).trans ((evAwayT₁ k).map_one.trans (RingHom.map_one _).symm))
    map_mul' := fun z₁ z₂ => hinj ((hfn _).trans (((evAwayT₁ k).map_mul z₁ z₂).trans
      ((congr_arg₂ (· * ·) (hfn z₁).symm (hfn z₂).symm).trans (RingHom.map_mul _ _ _).symm)))
    map_zero' := hinj ((hfn 0).trans ((evAwayT₁ k).map_zero.trans (RingHom.map_zero _).symm))
    map_add' := fun z₁ z₂ => hinj ((hfn _).trans (((evAwayT₁ k).map_add z₁ z₂).trans
      ((congr_arg₂ (· + ·) (hfn z₁).symm (hfn z₂).symm).trans (RingHom.map_add _ _ _).symm))) }

lemma awayT₁Hom_spec (k : Type u) [Field k] [CharZero k]
    (z : HomogeneousLocalization.Away (ℬCone k) (T₁ k)) :
    algebraMap (Polynomial (A₁ k)) (LocXA₁ k) (awayT₁Hom k z) = evAwayT₁ k z :=
  (Classical.choose_spec (evAwayT₁_range k z)).symm

lemma awayT₁Hom_bijective (k : Type u) [Field k] [CharZero k] :
    Function.Bijective (awayT₁Hom k) := by
  have hinjL : Function.Injective (algebraMap (Polynomial (A₁ k)) (LocXA₁ k)) :=
    IsLocalization.injective (LocXA₁ k)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
  let φ := awayT₁Hom k
  have hspec := awayT₁Hom_spec k
  refine ⟨fun z₁ z₂ h => ?_, ?_⟩
  · have hev : evAwayT₁ k z₁ = evAwayT₁ k z₂ := by rw [← hspec, ← hspec, h]
    obtain ⟨n₁, a₁, ha₁, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (ℬCone k) (T₁_mem k) z₁
    obtain ⟨n₂, a₂, ha₂, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (ℬCone k) (T₁_mem k) z₂
    obtain ⟨r₁, _, h₁⟩ : a₁ ∈ ℬCone k n₁ := by rwa [smul_eq_mul, mul_one] at ha₁
    obtain ⟨r₂, _, h₂⟩ : a₂ ∈ ℬCone k n₂ := by rwa [smul_eq_mul, mul_one] at ha₂
    rw [evAwayT₁_mk k n₁ a₁ ha₁ r₁ h₁, evAwayT₁_mk k n₂ a₂ ha₂ r₂ h₂] at hev
    have hcancel : ∀ (Q : Polynomial (A₁ k)) (a b : ℕ),
        algebraMap (Polynomial (A₁ k)) (LocXA₁ k) Q *
          (IsLocalization.Away.invSelf  Polynomial.X) ^ a *
          algebraMap (Polynomial (A₁ k)) (LocXA₁ k) (Polynomial.X ^ (a + b)) =
        algebraMap (Polynomial (A₁ k)) (LocXA₁ k) (Q * Polynomial.X ^ b) := fun Q a b => by
      rw [pow_add, map_mul, ← mul_assoc, mul_assoc (algebraMap _ _ Q), map_pow, ← mul_pow,
        mul_comm (IsLocalization.Away.invSelf (S := LocXA₁ k) (Polynomial.X : Polynomial (A₁ k))), IsLocalization.Away.mul_invSelf (S := LocXA₁ k) (Polynomial.X : Polynomial (A₁ k)), one_pow, mul_one, map_mul]
    have hmul : rConeToPolyA₁ k r₁ * Polynomial.X ^ n₂ =
        rConeToPolyA₁ k r₂ * Polynomial.X ^ n₁ := hinjL (by
      have hc := congr_arg (· * algebraMap (Polynomial (A₁ k)) (LocXA₁ k) (Polynomial.X ^ (n₁ + n₂))) hev
      rwa [hcancel _ n₁ n₂, add_comm n₁ n₂, hcancel _ n₂ n₁] at hc)
    have hr_eq : r₁ * (y₀R k) ^ n₂ = r₂ * (y₀R k) ^ n₁ :=
      rConeToPolyA₁_injective k (by simp only [map_mul, map_pow, rConeToPolyA₁_y₀]; exact hmul)
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    rw [mul_comm ((T₁ k) ^ n₂), mul_comm ((T₁ k) ^ n₁)]
    apply Subtype.ext
    show a₁.1 * (T₁ k).1 ^ n₂ = a₂.1 * (T₁ k).1 ^ n₁
    rw [h₁, h₂]; change Polynomial.monomial n₁ r₁ * (Polynomial.monomial 1 (y₀R k)) ^ n₂ =
      Polynomial.monomial n₂ r₂ * (Polynomial.monomial 1 (y₀R k)) ^ n₁
    simp only [Polynomial.monomial_pow, Polynomial.monomial_mul_monomial, one_mul]
    rw [add_comm n₂ n₁, hr_eq]
  · let mk1 : ∀ (r : RCone k), r ∈ m₀Ideal k →
        HomogeneousLocalization.Away (ℬCone k) (T₁ k) := fun r hr =>
      HomogeneousLocalization.Away.mk (ℬCone k) (T₁_mem k) 1
        ⟨Polynomial.monomial 1 r, reesAlgebra.monomial_mem.mpr (by rwa [show (m₀Ideal k) ^ 1 = m₀Ideal k from Submodule.pow_one _])⟩
        ⟨r, by rwa [smul_eq_mul, mul_one, pow_one], rfl⟩
    have hmk1 : ∀ (r : RCone k) (hr : r ∈ m₀Ideal k) (Q : Polynomial (A₁ k)),
        rConeToPolyA₁ k r = Q * Polynomial.X → φ (mk1 r hr) = Q := fun r hr Q hQ => hinjL (by
      rw [hspec, show evAwayT₁ k (mk1 r hr) = _ from evAwayT₁_mk k 1 _ _ r rfl, pow_one, hQ, map_mul, mul_assoc,
        IsLocalization.Away.mul_invSelf, mul_one])
    have hY : (Polynomial.X : Polynomial (A₁ k)) ∈ φ.range :=
      ⟨HomogeneousLocalization.fromZeroRingHom (ℬCone k) _ ((ℬZeroEquiv k).symm (y₀R k)),
        hinjL (by rw [hspec, evAwayT₁_fromZero, rConeToPolyA₁_y₀])⟩
    intro Q
    induction Q using Polynomial.induction_on' with
    | add _ _ h1 h2 => exact φ.range.add_mem h1 h2
    | monomial m α =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      refine φ.range.mul_mem ?_ (φ.range.pow_mem hY m)
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective α
      induction q using MvPolynomial.induction_on with
      | C c =>
        exact ⟨HomogeneousLocalization.fromZeroRingHom (ℬCone k) _
          ((ℬZeroEquiv k).symm (algebraMap k (RCone k) c)),
          hinjL (by rw [hspec, evAwayT₁_fromZero, AlgHom.commutes]; rfl)⟩
      | add _ _ h1 h2 => rw [map_add, map_add]; exact φ.range.add_mem h1 h2
      | mul_X _ i ih =>
        rw [map_mul, map_mul]; refine φ.range.mul_mem ih ?_
        fin_cases i
        · exact ⟨mk1 (x₀R k) (Ideal.subset_span (by simp)), hmk1 (x₀R k) (Ideal.subset_span (by simp)) _ (rConeToPolyA₁_x₀ k)⟩
        · exact ⟨mk1 (z₀R k) (Ideal.subset_span (by simp)), hmk1 (z₀R k) (Ideal.subset_span (by simp)) _ (rConeToPolyA₁_z₀ k)⟩

noncomputable def awayT₁Equiv (k : Type u) [Field k] [CharZero k] :
    HomogeneousLocalization.Away (ℬCone k) (T₁ k) ≃+* Polynomial (A₁ k) :=
  RingEquiv.ofBijective (awayT₁Hom k) (awayT₁Hom_bijective k)

lemma awayT₁Equiv_fromZero (k : Type u) [Field k] [CharZero k] (r : RCone k) :
    awayT₁Equiv k (HomogeneousLocalization.fromZeroRingHom (ℬCone k) _
      ((ℬZeroEquiv k).symm r)) = rConeToPolyA₁ k r :=
  IsLocalization.injective (LocXA₁ k)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
    ((Classical.choose_spec (_ : ∃ Q : Polynomial (A₁ k),
      evAwayT₁ k _ = algebraMap (Polynomial (A₁ k)) _ Q)).symm.trans (evAwayT₁_fromZero k r))

/-- Chart isomorphisms `U₂ ≅ Spec A₂[Z]`, `U₁ ≅ Spec A₁[Y₁]` and `fMor` compatibility! -/
noncomputable def u₂Iso (k : Type u) [Field k] :
    (U₂Open k).toScheme ≅ Spec (CommRingCat.of (Polynomial (A₂ k))) :=
  Proj.basicOpenIsoSpec (ℬCone k) (T₂ k) (T₂_mem k) one_pos ≪≫
    Scheme.Spec.mapIso (awayT₂Equiv k).symm.toCommRingCatIso.op

noncomputable def u₁Iso (k : Type u) [Field k] [CharZero k] :
    (U₁Open k).toScheme ≅ Spec (CommRingCat.of (Polynomial (A₁ k))) :=
  Proj.basicOpenIsoSpec (ℬCone k) (T₁ k) (T₁_mem k) one_pos ≪≫
    Scheme.Spec.mapIso (awayT₁Equiv k).symm.toCommRingCatIso.op

lemma isAffineOpen_U₂ (k : Type u) [Field k] : IsAffineOpen (U₂Open k) :=
  IsAffine.of_isIso (u₂Iso k).hom

lemma isAffineOpen_U₁ (k : Type u) [Field k] [CharZero k] : IsAffineOpen (U₁Open k) :=
  IsAffine.of_isIso (u₁Iso k).hom

lemma isNoetherianRing_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    [IsNoetherianRing A] (e : A ≃+* B) : IsNoetherianRing B :=
  isNoetherianRing_of_surjective A B e.toRingHom e.surjective

noncomputable def twoOpenCover {X : Scheme.{u}} (V₀ V₁ : X.Opens) (h : V₀ ⊔ V₁ = ⊤) :
    X.OpenCover where
  I₀ := ULift.{u} Bool
  X b := (if b.down then V₀ else V₁).toScheme
  f b := (if b.down then V₀ else V₁).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun b => by cases b with | up b => cases b <;> dsimp <;> infer_instance⟩
    have hx : x ∈ V₀ ⊔ V₁ := by rw [h]; trivial
    rcases hx with h0 | h1
    · exact ⟨⟨true⟩, ⟨x, h0⟩, rfl⟩
    · exact ⟨⟨false⟩, ⟨x, h1⟩, rfl⟩

instance instIsLocallyNoetherianX'Sch (k : Type u) [Field k] [CharZero k] :
    IsLocallyNoetherian (X'Sch k) := by
  refine (isLocallyNoetherian_iff_openCover
    (twoOpenCover (U₂Open k) (U₁Open k) (U₂_sup_U₁_eq_top k))).mpr ?_
  rintro ⟨_ | _⟩
  · change IsLocallyNoetherian (U₁Open k).toScheme
    have _ : IsNoetherianRing Γ(Spec (CommRingCat.of (Polynomial (A₁ k))), ⊤) :=
      isNoetherianRing_of_ringEquiv
        (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (A₁ k)))).commRingCatIsoToRingEquiv.symm
    exact isLocallyNoetherian_of_isOpenImmersion (u₁Iso k).hom
  · change IsLocallyNoetherian (U₂Open k).toScheme
    have _ : IsNoetherianRing Γ(Spec (CommRingCat.of (Polynomial (A₂ k))), ⊤) :=
      isNoetherianRing_of_ringEquiv
        (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (A₂ k)))).commRingCatIsoToRingEquiv.symm
    exact isLocallyNoetherian_of_isOpenImmersion (u₂Iso k).hom

lemma u₂Iso_inv_fMor (k : Type u) [Field k] :
    (u₂Iso k).inv ≫ (U₂Open k).ι ≫ fMor k =
      Spec.map (CommRingCat.ofHom (rConeι k)) := by
  have h1 : (u₂Iso k).inv ≫ (U₂Open k).ι =
      Spec.map (CommRingCat.ofHom (awayT₂Equiv k).toRingHom) ≫
        Proj.awayι (ℬCone k) (T₂ k) (T₂_mem k) one_pos := by
    rfl
  rw [← Category.assoc, h1, fMor, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext (awayT₂Equiv_fromZero k)))

lemma u₁Iso_inv_fMor (k : Type u) [Field k] [CharZero k] :
    (u₁Iso k).inv ≫ (U₁Open k).ι ≫ fMor k =
      Spec.map (CommRingCat.ofHom (rConeToPolyA₁ k).toRingHom) := by
  have h1 : (u₁Iso k).inv ≫ (U₁Open k).ι =
      Spec.map (CommRingCat.ofHom (awayT₁Equiv k).toRingHom) ≫
        Proj.awayι (ℬCone k) (T₁ k) (T₁_mem k) one_pos := by
    rfl
  rw [← Category.assoc, h1, fMor, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext (awayT₁Equiv_fromZero k)))

/-- Smoothness and integrality of `X'Sch k`. -/
noncomputable def polyQuotAlgEquiv {k : Type u} [Field k] (g : MvPolynomial (Fin 2) k) :
    Polynomial (MvPolynomial (Fin 2) k ⧸ Ideal.span {g}) ≃ₐ[k]
      MvPolynomial (Fin 3) k ⧸ Ideal.span {MvPolynomial.rename Fin.castSucc g} := by
  let emb : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.rename Fin.castSucc
  let J := Ideal.span {emb g}
  let mkJ := Ideal.Quotient.mkₐ k J
  let mkG := Ideal.Quotient.mkₐ k (Ideal.span {g})
  let cMap := Ideal.Quotient.liftₐ (Ideal.span {g}) (mkJ.comp emb) fun p hp => by
    rw [Ideal.mem_span_singleton] at hp; obtain ⟨t, rfl⟩ := hp
    rw [map_mul, show (mkJ.comp emb) g = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul]
  let φ := Polynomial.aevalTower cMap (mkJ (MvPolynomial.X 2))
  let ψ0 : MvPolynomial (Fin 3) k →ₐ[k]
      Polynomial (MvPolynomial (Fin 2) k ⧸ Ideal.span {g}) :=
    MvPolynomial.aeval ![Polynomial.C (mkG (MvPolynomial.X 0)),
      Polynomial.C (mkG (MvPolynomial.X 1)), Polynomial.X]
  have hψ0_emb : ∀ p : MvPolynomial (Fin 2) k, ψ0 (emb p) = Polynomial.C (mkG p) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp [emb, ψ0]
    | add _ _ h1 h2 => simp only [map_add, h1, h2]
    | mul_X _ i ih => simp only [map_mul, ih]; congr 1; fin_cases i <;> simp [emb, ψ0]
  let ψ := Ideal.Quotient.liftₐ J ψ0 fun p hp => by
    rw [Ideal.mem_span_singleton] at hp; obtain ⟨t, rfl⟩ := hp
    rw [map_mul, hψ0_emb, show mkG g = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero, zero_mul]
  refine AlgEquiv.ofAlgHom φ ψ (AlgHom.ext fun z => ?_) (AlgHom.ext fun P => ?_)
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction p using MvPolynomial.induction_on with
    | C c => change φ (ψ (algebraMap k _ c)) = algebraMap k _ c; rw [ψ.commutes, φ.commutes]
    | add _ _ h1 h2 => simp only [map_add, h1, h2]
    | mul_X _ i ih =>
      simp only [map_mul, ih]; congr 1
      fin_cases i
      · change φ (ψ0 (MvPolynomial.X 0)) = mkJ (MvPolynomial.X 0)
        simp only [ψ0, MvPolynomial.aeval_X, Matrix.cons_val_zero, φ, Polynomial.aevalTower_C]
        change mkJ (emb (MvPolynomial.X 0)) = mkJ (MvPolynomial.X 0); simp [emb]
      · change φ (ψ0 (MvPolynomial.X 1)) = mkJ (MvPolynomial.X 1)
        simp only [ψ0, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
          φ, Polynomial.aevalTower_C]
        change mkJ (emb (MvPolynomial.X 1)) = mkJ (MvPolynomial.X 1); simp [emb]
      · change φ (ψ0 (MvPolynomial.X 2)) = mkJ (MvPolynomial.X 2)
        simp [ψ0, φ]
  · induction P using Polynomial.induction_on' with
    | add _ _ h1 h2 => simp only [map_add, h1, h2]
    | monomial m α =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      change ψ (φ (Polynomial.C α * Polynomial.X ^ m)) = Polynomial.C α * Polynomial.X ^ m
      rw [map_mul, map_pow, map_mul, map_pow,
        show φ (Polynomial.C α) = cMap α from Polynomial.aevalTower_C _ _ α,
        show φ Polynomial.X = mkJ (MvPolynomial.X 2) from Polynomial.aevalTower_X _ _,
        show ψ (mkJ (MvPolynomial.X 2)) = Polynomial.X by
          change ψ0 (MvPolynomial.X 2) = _; simp [ψ0]]; congr 1
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective α
      change ψ (mkJ (emb q)) = Polynomial.C (mkG q)
      exact hψ0_emb q

lemma smooth_spec_poly_quot {k : Type u} [Field k] (g : MvPolynomial (Fin 2) k)
    (hcov : Ideal.span (Set.range fun j : Fin 2 =>
      Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.pderiv j g)) = ⊤)
    {P : Type u} [CommRing P] [Algebra k P]
    (eP : P ≃ₐ[k] MvPolynomial (Fin 3) k ⧸ Ideal.span {MvPolynomial.rename Fin.castSucc g}) :
    @AlgebraicGeometry.Smooth.{u} _ _ (Spec.map (CommRingCat.ofHom (algebraMap k P))) := by
  let emb : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.rename Fin.castSucc
  refine smooth_spec_of_algEquiv (emb g) ?_ eP
  rw [Ideal.eq_top_iff_one]
  let liftEmb : MvPolynomial (Fin 2) k ⧸ Ideal.span {g} →+*
      MvPolynomial (Fin 3) k ⧸ Ideal.span {emb g} :=
    Ideal.Quotient.lift (Ideal.span {g})
      ((Ideal.Quotient.mk (Ideal.span {emb g})).comp emb.toRingHom) fun p hp => by
        rw [Ideal.mem_span_singleton] at hp; obtain ⟨t, rfl⟩ := hp
        change Ideal.Quotient.mk _ (emb (g * t)) = 0
        rw [map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul]
  have hpderiv_cast : ∀ (j : Fin 2) (p : MvPolynomial (Fin 2) k),
      MvPolynomial.pderiv j.castSucc (emb p) = emb (MvPolynomial.pderiv j p) := fun j p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp [emb]
    | add _ _ h1 h2 => simp [map_add, h1, h2]
    | mul_X _ l ih =>
      simp only [emb, map_mul, MvPolynomial.rename_X, Derivation.leibniz, ih, MvPolynomial.pderiv_X]
      by_cases hlj : l = j
      · subst hlj; simp
      · have hne : l.castSucc ≠ j.castSucc := fun hc => hlj (Fin.castSucc_inj.mp hc)
        simp [Pi.single_eq_of_ne hlj, Pi.single_eq_of_ne hne]
  have hmem : ∀ z ∈ Ideal.span (Set.range fun j : Fin 2 =>
      Ideal.Quotient.mk (Ideal.span {g}) (MvPolynomial.pderiv j g)),
      liftEmb z ∈ Ideal.span (Set.range fun j : Fin 3 =>
        Ideal.Quotient.mk (Ideal.span {emb g}) (MvPolynomial.pderiv j (emb g))) := fun z hz =>
    Submodule.span_induction
      (fun _ hz' => by
        rcases hz' with ⟨j, rfl⟩
        change Ideal.Quotient.mk _ (emb (MvPolynomial.pderiv j g)) ∈ _
        rw [← hpderiv_cast j g]; exact Ideal.subset_span ⟨j.castSucc, rfl⟩)
      (by simp)
      (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Ideal.add_mem _ h1 h2)
      (fun _ _ _ ih => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ih) hz
  simpa using hmem 1 ((Ideal.eq_top_iff_one _).mp hcov)

lemma iSup_two_opens {X : Scheme.{u}} (V₀ V₁ : X.Opens) (h : V₀ ⊔ V₁ = ⊤) :
    (⨆ i : Fin 2, (![V₀, V₁] : Fin 2 → X.Opens) i) = ⊤ := by
  rw [← h]
  exact le_antisymm (iSup_le fun i => by fin_cases i <;> simp)
    (sup_le (le_iSup (![V₀, V₁]) 0) (le_iSup (![V₀, V₁]) 1))

lemma smooth_πX' (k : Type u) [Field k] [CharZero k] : @AlgebraicGeometry.Smooth.{u} _ _ (πX' k) := by
  let 𝒰 := twoOpenCover (U₂Open k) (U₁Open k) (U₂_sup_U₁_eq_top k)
  have _ : ∀ i : 𝒰.I₀, IsAffine (𝒰.X i) := fun ⟨b⟩ => by
    cases b
    · exact isAffineOpen_U₁ k
    · exact isAffineOpen_U₂ k
  refine HasRingHomProperty.of_source_openCover (P := @AlgebraicGeometry.Smooth.{u}) 𝒰 ?_
  rintro ⟨b⟩; cases b; swap
  · dsimp only [𝒰, twoOpenCover]
    have heq : (u₂Iso k).inv ≫ (U₂Open k).ι ≫ πX' k =
        Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial (A₂ k)))) := by
      rw [πX', ← Category.assoc (U₂Open k).ι, ← Category.assoc (u₂Iso k).inv,
        u₂Iso_inv_fMor, πX, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]; rfl
    have _ : AlgebraicGeometry.Smooth ((u₂Iso k).inv ≫ (U₂Open k).ι ≫ πX' k) := by
      rw [heq]; exact smooth_spec_poly_quot (g₂Poly k) (jacobian_g₂_eq_top k) (polyQuotAlgEquiv (g₂Poly k))
    have hcomp : AlgebraicGeometry.Smooth ((u₂Iso k).hom ≫ (u₂Iso k).inv ≫ (U₂Open k).ι ≫ πX' k) :=
      inferInstance
    rw [Iso.hom_inv_id_assoc] at hcomp
    have _ : IsAffine (U₂Open k).toScheme := IsAffine.of_isIso (u₂Iso k).hom
    exact (HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.Smooth.{u}) (f := (U₂Open k).ι ≫ πX' k)).mp hcomp
  · dsimp only [𝒰, twoOpenCover]
    have heq : (u₁Iso k).inv ≫ (U₁Open k).ι ≫ πX' k =
        Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial (A₁ k)))) := by
      rw [πX', ← Category.assoc (U₁Open k).ι, ← Category.assoc (u₁Iso k).inv,
        u₁Iso_inv_fMor, πX, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => (rConeToPolyA₁ k).commutes c))
    have _ : AlgebraicGeometry.Smooth ((u₁Iso k).inv ≫ (U₁Open k).ι ≫ πX' k) := by
      rw [heq]; exact smooth_spec_poly_quot (g₁Poly k) (jacobian_g₁_eq_top k) (polyQuotAlgEquiv (g₁Poly k))
    have hcomp : AlgebraicGeometry.Smooth ((u₁Iso k).hom ≫ (u₁Iso k).inv ≫ (U₁Open k).ι ≫ πX' k) :=
      inferInstance
    rw [Iso.hom_inv_id_assoc] at hcomp
    have _ : IsAffine (U₁Open k).toScheme := IsAffine.of_isIso (u₁Iso k).hom
    exact (HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.Smooth.{u}) (f := (U₁Open k).ι ≫ πX' k)).mp hcomp

/-- General helper: a scheme covered by two intersecting integral open subschemes is integral! -/
lemma isIntegral_of_two_opens {X : Scheme.{u}} (V₀ V₁ : X.Opens)
    [IsIntegral V₀.toScheme] [IsIntegral V₁.toScheme]
    (hcov : V₀ ⊔ V₁ = ⊤) (hmeet : ((V₀ : Set X) ∩ (V₁ : Set X)).Nonempty) :
    IsIntegral X := by
  have hirr : ∀ (V : X.Opens) [IsIntegral V.toScheme], IsIrreducible (V : Set X) := fun V _ => by
    simpa using (IrreducibleSpace.isIrreducible_univ V.toScheme).image V.ι.base
      V.ι.continuous.continuousOn
  have h0 := hirr V₀; have h1 := hirr V₁
  have hpre : IsPreirreducible (Set.univ : Set X) := fun W₁ W₂ hW₁ hW₂ hne₁ hne₂ => by
    have hV₀ : ∀ W : Set X, IsOpen W → (Set.univ ∩ W).Nonempty → ((V₀ : Set X) ∩ W).Nonempty :=
      fun W hW ⟨x, _, hxW⟩ => by
        have hx : x ∈ V₀ ⊔ V₁ := by rw [hcov]; trivial
        rcases hx with hx0 | hx1
        · exact ⟨x, hx0, hxW⟩
        · have hm' : ((V₁ : Set X) ∩ (V₀ : Set X)).Nonempty := Set.inter_comm (V₀ : Set X) _ ▸ hmeet
          obtain ⟨z, _, hz0, hzW⟩ := h1.2 _ _ V₀.isOpen hW hm' ⟨x, hx1, hxW⟩
          exact ⟨z, hz0, hzW⟩
    obtain ⟨z, _, hz1, hz2⟩ := h0.2 _ _ hW₁ hW₂ (hV₀ W₁ hW₁ hne₁) (hV₀ W₂ hW₂ hne₂)
    exact ⟨z, trivial, hz1, hz2⟩
  have _ : IrreducibleSpace X :=
    { isPreirreducible_univ := hpre
      toNonempty := ⟨hmeet.choose⟩ }
  have _ : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    obtain ⟨b, y, rfl⟩ := (twoOpenCover V₀ V₁ hcov).exists_eq x
    have _ : IsReduced ((twoOpenCover V₀ V₁ hcov).X b) := by
      cases b with | up b => cases b <;> dsimp [twoOpenCover] <;> infer_instance
    have hst : _root_.IsReduced (((twoOpenCover V₀ V₁ hcov).X b).presheaf.stalk y) := inferInstance
    let e := (asIso (((twoOpenCover V₀ V₁ hcov).f b).stalkMap y)).commRingCatIsoToRingEquiv
    have _ := hst
    exact ⟨fun r ⟨n, hn⟩ => e.injective
      ((IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩).trans (map_zero e).symm)⟩
  have _ : IsReduced X := isReduced_of_isReduced_stalk X
  exact isIntegral_of_irreducibleSpace_of_isReduced X

lemma isIntegral_spec_of_isDomain (A : Type u) [CommRing A] [IsDomain A] :
    IsIntegral (Spec (CommRingCat.of A)) := by
  have _ : IsDomain Γ(Spec (CommRingCat.of A), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain A
  exact isIntegral_of_isAffine_of_isDomain _

instance instIsIntegralX'Sch (k : Type u) [Field k] [CharZero k] : IsIntegral (X'Sch k) := by
  have _ : IsIntegral (Spec (CommRingCat.of (Polynomial (A₂ k)))) :=
    isIntegral_spec_of_isDomain _
  have _ : IsIntegral (Spec (CommRingCat.of (Polynomial (A₁ k)))) :=
    isIntegral_spec_of_isDomain _
  have _ : Nonempty (U₂Open k).toScheme := ⟨(u₂Iso k).inv.base (⊥ : PrimeSpectrum _)⟩
  have _ : Nonempty (U₁Open k).toScheme := ⟨(u₁Iso k).inv.base (⊥ : PrimeSpectrum _)⟩
  have _ : IsIntegral (U₂Open k).toScheme := isIntegral_of_isOpenImmersion (u₂Iso k).hom
  have _ : IsIntegral (U₁Open k).toScheme := isIntegral_of_isOpenImmersion (u₁Iso k).hom
  have hT₂0 : T₂ k ≠ 0 := fun h0 => by
    have := congr_arg (fun f : ReesR k => (f.1.coeff 1).1.coeff 1) h0
    simp [T₂, z₀R, z₀Raw] at this
  have hT₁0 : T₁ k ≠ 0 := fun h0 => by
    have hc : ((T₁ k).1.coeff 1).1.coeff 1 = 0 := by rw [h0]; rfl
    exact yA₂_ne_zero k (by simpa [T₁, y₀R, y₀Raw] using hc)
  let η : X'Sch k :=
    { asHomogeneousIdeal := ⊥
      isPrime := Ideal.isPrime_bot
      not_irrelevant_le := fun hle => hT₂0 (hle (by
        rw [HomogeneousIdeal.mem_irrelevant_iff]
        have h0 : GradedRing.proj (ℬCone k) 0 (T₂ k) ∈ ℬCone k 0 := SetLike.coe_mem _
        obtain ⟨r, _, hr⟩ := h0
        apply Subtype.ext
        have hr0 : r = 0 := by
          have := proj_zero_coeff_zero (T₂ k)
          rw [hr] at this; simpa [T₂] using this
        rw [hr, hr0]; simp)) }
  exact isIntegral_of_two_opens (U₂Open k) (U₁Open k) (U₂_sup_U₁_eq_top k) ⟨η, hT₂0, hT₁0⟩

lemma primeSpectrum_isGenericPoint_bot (A : Type u) [CommRing A] [IsDomain A] :
    IsGenericPoint (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) Set.univ := by
  rw [isGenericPoint_def]
  refine Dense.closure_eq fun p => mem_closure_iff.mpr fun W hW hpW => ?_
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hpf, hfW⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hpW hW
  have hf0 : f ≠ 0 := fun h0 => hpf (h0 ▸ p.asIdeal.zero_mem)
  exact ⟨⟨⊥, Ideal.isPrime_bot⟩, hfW (fun h => hf0 (Ideal.mem_bot.mp h)), rfl⟩

lemma openImmersion_genericPoint {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (j : Y ⟶ X) [IsOpenImmersion j] :
    j.base (genericPoint Y) = genericPoint X := by
  symm; apply (genericPoint_spec X).eq
  rw [isGenericPoint_def]
  refine Dense.closure_eq fun p => mem_closure_iff.mpr fun W hW hpW => ?_
  obtain ⟨_, _, hqW, y, rfl⟩ := (IrreducibleSpace.isIrreducible_univ (X := X)).2 _ _ hW j.opensRange.isOpen
    ⟨p, trivial, hpW⟩ ⟨j.base (genericPoint Y), trivial, genericPoint Y, rfl⟩
  exact ⟨j.base (genericPoint Y),
    ((genericPoint_spec Y).mem_open_set_iff (j.continuous.isOpen_preimage W hW)).mpr ⟨y, trivial, hqW⟩,
    rfl⟩

lemma hgen_fMor (k : Type u) [Field k] [CharZero k] :
    (fMor k).base (genericPoint (X'Sch k)) = genericPoint (XSch k) := by
  have _ : IsIntegral (Spec (CommRingCat.of (Polynomial (A₂ k)))) :=
    isIntegral_spec_of_isDomain _
  rw [← openImmersion_genericPoint ((u₂Iso k).inv ≫ (U₂Open k).ι)]
  change ((u₂Iso k).inv ≫ (U₂Open k).ι ≫ fMor k).base _ = _
  have hg1 : genericPoint (Spec (CommRingCat.of (Polynomial (A₂ k)))) =
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial (A₂ k))) :=
    (genericPoint_spec (Spec (CommRingCat.of (Polynomial (A₂ k))))).eq
      (primeSpectrum_isGenericPoint_bot (Polynomial (A₂ k)))
  have hg2 : genericPoint (XSch k) = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (RCone k)) :=
    (genericPoint_spec (XSch k)).eq (primeSpectrum_isGenericPoint_bot (RCone k))
  rw [u₂Iso_inv_fMor, hg1, hg2]
  refine PrimeSpectrum.ext ?_
  ext ⟨r, _⟩; change r ∈ (⊥ : Ideal (Polynomial (A₂ k))) ↔ _; simp [Subtype.ext_iff]

/-- Helper: if `g : Spec B ⟶ Spec A` is `Spec.map φ` and `IsLocalization.Away a` → `IsLocalization.Away (φ a)`
is bijective, then `g ∣_ D(a)` is an isomorphism! -/
lemma isIso_specMap_restrict_basicOpen {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (a : A)
    (hbij : Function.Bijective (IsLocalization.Away.lift (S := Localization.Away a) a
      (g := (algebraMap B (Localization.Away (φ a))).comp φ)
      (IsLocalization.Away.algebraMap_isUnit (φ a)))) :
    IsIso (Spec.map (CommRingCat.ofHom φ) ∣_ PrimeSpectrum.basicOpen a) := by
  let g := Spec.map (CommRingCat.ofHom φ)
  let U : (Spec (CommRingCat.of A)).Opens := PrimeSpectrum.basicOpen a
  let iA : Spec (CommRingCat.of (Localization.Away a)) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))
  let iB : Spec (CommRingCat.of (Localization.Away (φ a))) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (φ a))))
  have _ : IsOpenImmersion iA := IsOpenImmersion.of_isLocalization (S := Localization.Away a) a
  have _ : IsOpenImmersion iB := IsOpenImmersion.of_isLocalization (S := Localization.Away (φ a)) (φ a)
  have hrA : Set.range iA.base = (U : Set (Spec (CommRingCat.of A))) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away a) a
  have hrB : Set.range iB.base = ((g ⁻¹ᵁ U) : Set (Spec (CommRingCat.of B))) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away (φ a)) (φ a)
  let eA : Spec (CommRingCat.of (Localization.Away a)) ≅ U.toScheme :=
    IsOpenImmersion.isoOfRangeEq iA U.ι (hrA.trans Subtype.range_coe.symm)
  let eB : Spec (CommRingCat.of (Localization.Away (φ a))) ≅ (g ⁻¹ᵁ U).toScheme :=
    IsOpenImmersion.isoOfRangeEq iB (g ⁻¹ᵁ U).ι (hrB.trans Subtype.range_coe.symm)
  let ψ := RingEquiv.ofBijective _ hbij
  have hfac : eB.hom ≫ (g ∣_ U) = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ eA.hom := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    refine congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => ?_))
    exact (IsLocalization.Away.lift_eq (S := Localization.Away a) a (g := (algebraMap B (Localization.Away (φ a))).comp φ) (IsLocalization.Away.algebraMap_isUnit (φ a)) x).symm
  have _ : IsIso (Spec.map (CommRingCat.ofHom ψ.toRingHom)) :=
    ⟨Spec.map (CommRingCat.ofHom ψ.symm.toRingHom),
      by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; exact (congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => ψ.apply_symm_apply x))).trans (Spec.map_id (CommRingCat.of _)),
      by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; exact (congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => ψ.symm_apply_apply x))).trans (Spec.map_id (CommRingCat.of _))⟩
  have _ : IsIso (eB.hom ≫ (g ∣_ U)) := hfac.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left eB.hom (g ∣_ U)

lemma isIso_fMor_restrict_of_chart {k : Type u} [Field k] {B : Type u} [CommRing B]
    (Uchart : (X'Sch k).Opens) (eChart : Uchart.toScheme ≅ Spec (CommRingCat.of B))
    (φ : RCone k →+* B) (hchart : eChart.inv ≫ Uchart.ι ≫ fMor k = Spec.map (CommRingCat.ofHom φ))
    (a : RCone k) (hle : (fMor k) ⁻¹ᵁ PrimeSpectrum.basicOpen a ≤ Uchart)
    (hiso : IsIso (Spec.map (CommRingCat.ofHom φ) ∣_ PrimeSpectrum.basicOpen a)) :
    IsIso (fMor k ∣_ PrimeSpectrum.basicOpen a) := by
  let U : (XSch k).Opens := PrimeSpectrum.basicOpen a
  let g := Spec.map (CommRingCat.ofHom φ)
  let j : (g ⁻¹ᵁ U).toScheme ⟶ X'Sch k := (g ⁻¹ᵁ U).ι ≫ eChart.inv ≫ Uchart.ι
  have hrng : Set.range j.base = (((fMor k) ⁻¹ᵁ U) : Set (X'Sch k)) := by
    ext p; constructor
    · rintro ⟨⟨q, hq⟩, rfl⟩
      change (eChart.inv ≫ Uchart.ι ≫ fMor k).base q ∈ U
      rw [hchart]; exact hq
    · intro hp
      refine ⟨⟨eChart.hom.base ⟨p, hle hp⟩, ?_⟩, ?_⟩
      · show (Spec.map (CommRingCat.ofHom φ)).base (eChart.hom.base ⟨p, hle hp⟩) ∈ U
        rw [← hchart]
        change (eChart.hom ≫ eChart.inv ≫ Uchart.ι ≫ fMor k).base ⟨p, hle hp⟩ ∈ U
        rw [Iso.hom_inv_id_assoc]; exact hp
      · change (eChart.hom ≫ eChart.inv ≫ Uchart.ι).base ⟨p, hle hp⟩ = p
        rw [Iso.hom_inv_id_assoc]; rfl
  let eV : (g ⁻¹ᵁ U).toScheme ≅ ((fMor k) ⁻¹ᵁ U).toScheme :=
    IsOpenImmersion.isoOfRangeEq j ((fMor k) ⁻¹ᵁ U).ι (hrng.trans Subtype.range_coe.symm)
  have hcomp : eV.hom ≫ (fMor k ∣_ U) = g ∣_ U := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι]
    calc eV.hom ≫ ((fMor k) ⁻¹ᵁ U).ι ≫ fMor k = j ≫ fMor k :=
          IsOpenImmersion.isoOfRangeEq_hom_fac_assoc j ((fMor k) ⁻¹ᵁ U).ι _ (fMor k)
      _ = (g ⁻¹ᵁ U).ι ≫ (eChart.inv ≫ Uchart.ι ≫ fMor k) := by simp only [j, Category.assoc]
      _ = (g ⁻¹ᵁ U).ι ≫ g := by rw [hchart]
  have _ : IsIso (eV.hom ≫ (fMor k ∣_ U)) := hcomp.symm ▸ hiso
  exact IsIso.of_isIso_comp_left eV.hom (fMor k ∣_ U)

lemma preimage_basicOpen_z₀_le_U₂ (k : Type u) [Field k] [CharZero k] :
    (fMor k) ⁻¹ᵁ PrimeSpectrum.basicOpen (z₀R k) ≤ U₂Open k := fun p hp => by
  rcases mem_U₂_or_U₁ k p with hp2 | hp1
  · exact hp2
  · let q : PrimeSpectrum (Polynomial (A₁ k)) := (u₁Iso k).hom.base ⟨p, hp1⟩
    have hp_eq : ((u₁Iso k).inv ≫ (U₁Open k).ι).base q = p := by
      change ((u₁Iso k).hom ≫ (u₁Iso k).inv ≫ (U₁Open k).ι).base ⟨p, hp1⟩ = p
      rw [Iso.hom_inv_id_assoc]; rfl
    have hzq : rConeToPolyA₁ k (z₀R k) ∉ q.asIdeal := by
      have h1 : ((u₁Iso k).inv ≫ (U₁Open k).ι ≫ fMor k).base q ∈
          PrimeSpectrum.basicOpen (z₀R k) := by
        change (fMor k).base (((u₁Iso k).inv ≫ (U₁Open k).ι).base q) ∈ _; rwa [hp_eq]
      rwa [u₁Iso_inv_fMor] at h1
    rw [rConeToPolyA₁_z₀] at hzq
    have hwq : Polynomial.C (wA₁ k) ∉ q.asIdeal := fun h => hzq (q.asIdeal.mul_mem_right _ h)
    have hmk : awayT₁Equiv k (HomogeneousLocalization.Away.isLocalizationElem (T₁_mem k) (T₂_mem k)) =
        Polynomial.C (wA₁ k) :=
      IsLocalization.injective (LocXA₁ k)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
        ((awayT₁Hom_spec k _).trans (by
          rw [evAwayT₁_mk k 1 (T₂ k ^ 1) _ (z₀R k) (by rw [pow_one]; rfl),
            rConeToPolyA₁_z₀, pow_one, map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]))
    let pSpec : PrimeSpectrum (HomogeneousLocalization.Away (ℬCone k) (T₁ k)) :=
      (Spec.map (CommRingCat.ofHom (awayT₁Equiv k).toRingHom)).base q
    have hpre : pSpec ∈ (Proj.awayι (ℬCone k) (T₁ k) (T₁_mem k) one_pos) ⁻¹ᵁ U₂Open k := by
      rw [U₂Open, Proj.awayι_preimage_basicOpen (ℬCone k) (T₁_mem k) one_pos (T₂_mem k) one_pos]
      intro hm; exact hwq (by rw [← hmk]; exact hm)
    rw [← hp_eq]; exact hpre

lemma preimage_basicOpen_y₀_le_U₁ (k : Type u) [Field k] :
    (fMor k) ⁻¹ᵁ PrimeSpectrum.basicOpen (y₀R k) ≤ U₁Open k := fun p hp => by
  rcases mem_U₂_or_U₁ k p with hp2 | hp1
  · let q : PrimeSpectrum (Polynomial (A₂ k)) := (u₂Iso k).hom.base ⟨p, hp2⟩
    have hp_eq : ((u₂Iso k).inv ≫ (U₂Open k).ι).base q = p := by
      change ((u₂Iso k).hom ≫ (u₂Iso k).inv ≫ (U₂Open k).ι).base ⟨p, hp2⟩ = p
      rw [Iso.hom_inv_id_assoc]; rfl
    have hyq : (y₀R k).1 ∉ q.asIdeal := by
      have h1 : ((u₂Iso k).inv ≫ (U₂Open k).ι ≫ fMor k).base q ∈
          PrimeSpectrum.basicOpen (y₀R k) := by
        change (fMor k).base (((u₂Iso k).inv ≫ (U₂Open k).ι).base q) ∈ _; rwa [hp_eq]
      rwa [u₂Iso_inv_fMor] at h1
    have hcyq : Polynomial.C (yA₂ k) ∉ q.asIdeal := fun h => hyq (q.asIdeal.mul_mem_right _ h)
    have hmk : awayT₂Equiv k (HomogeneousLocalization.Away.isLocalizationElem (T₂_mem k) (T₁_mem k)) =
        Polynomial.C (yA₂ k) :=
      IsLocalization.injective (LocXA₂ k)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
        ((algebraMap_awayT₂Equiv k _).trans (by
          rw [evAwayT₂_mk k 1 (T₁ k ^ 1) _ (y₀R k) (by rw [pow_one]; rfl),
            pow_one]; change algebraMap _ _ (Polynomial.C (yA₂ k) * Polynomial.X) * _ = _
          rw [map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]))
    let pSpec : PrimeSpectrum (HomogeneousLocalization.Away (ℬCone k) (T₂ k)) :=
      (Spec.map (CommRingCat.ofHom (awayT₂Equiv k).toRingHom)).base q
    have hpre : pSpec ∈ (Proj.awayι (ℬCone k) (T₂ k) (T₂_mem k) one_pos) ⁻¹ᵁ U₁Open k := by
      rw [U₁Open, Proj.awayι_preimage_basicOpen (ℬCone k) (T₂_mem k) one_pos (T₁_mem k) one_pos]
      intro hm; exact hcyq (by rw [← hmk]; exact hm)
    rw [← hp_eq]; exact hpre
  · exact hp1

instance instIsIsoFMorBasicOpenZ₀ (k : Type u) [Field k] [CharZero k] :
    IsIso (fMor k ∣_ PrimeSpectrum.basicOpen (z₀R k)) :=
  isIso_fMor_restrict_of_chart (U₂Open k) (u₂Iso k) (rConeι k) (u₂Iso_inv_fMor k)
    (z₀R k) (preimage_basicOpen_z₀_le_U₂ k)
    (isIso_specMap_restrict_basicOpen (rConeι k) (z₀R k) (by
      have _ : IsLocalization.Away (Polynomial.X : Polynomial (A₂ k))
          (Localization.Away (rConeι k (z₀R k))) :=
        (inferInstance : IsLocalization.Away (rConeι k (z₀R k)) _)
      exact bijective_loc_z₀ (IsLocalization.Away.algebraMap_isUnit _)))

instance instIsIsoFMorBasicOpenY₀ (k : Type u) [Field k] [CharZero k] :
    IsIso (fMor k ∣_ PrimeSpectrum.basicOpen (y₀R k)) :=
  isIso_fMor_restrict_of_chart (U₁Open k) (u₁Iso k) (rConeToPolyA₁ k).toRingHom (u₁Iso_inv_fMor k)
    (y₀R k) (preimage_basicOpen_y₀_le_U₁ k)
    (isIso_specMap_restrict_basicOpen (rConeToPolyA₁ k).toRingHom (y₀R k) (by
      have heq : (rConeToPolyA₁ k).toRingHom (y₀R k) = Polynomial.X := rConeToPolyA₁_y₀ k
      have _ : IsLocalization.Away (Polynomial.X : Polynomial (A₁ k))
          (Localization.Away ((rConeToPolyA₁ k).toRingHom (y₀R k))) :=
        heq ▸ (inferInstance : IsLocalization.Away ((rConeToPolyA₁ k).toRingHom (y₀R k)) _)
      exact bijective_loc_y₀ (IsLocalization.Away.algebraMap_isUnit _)))

/-- The punctured cone `U_punct = D_X(z₀) ⊔ D_X(y₀) = XSch k \ {originPt k}`! -/
noncomputable def punctOpen (k : Type u) [Field k] : (XSch k).Opens :=
  PrimeSpectrum.basicOpen (z₀R k) ⊔ PrimeSpectrum.basicOpen (y₀R k)

lemma mem_punctOpen_iff (k : Type u) [Field k] (p : XSch k) :
    p ∈ punctOpen k ↔ p ≠ originPt k := by
  constructor
  · rintro (hz | hy) rfl
    · exact hz (Ideal.subset_span (by simp) : z₀R k ∈ m₀Ideal k)
    · exact hy (Ideal.subset_span (by simp) : y₀R k ∈ m₀Ideal k)
  · intro hne
    by_contra hnot
    have hz : z₀R k ∈ p.asIdeal := by by_contra h; exact hnot (Or.inl h)
    have hy : y₀R k ∈ p.asIdeal := by by_contra h; exact hnot (Or.inr h)
    have _ : p.asIdeal.IsPrime := p.isPrime
    have hI : Ideal.span ({x₀R k, y₀R k, z₀R k} : Set (RCone k)) = p.asIdeal :=
      (eq_m₀Ideal_of_y₀_z₀_mem p.asIdeal hy hz).symm
    exact hne (PrimeSpectrum.ext hI.symm)

lemma isBirationalMorphism_fMor (k : Type u) [Field k] [CharZero k] :
    IsBirationalMorphism (fMor k) := by
  let V : (XSch k).Opens := PrimeSpectrum.basicOpen (z₀R k)
  let V' : (X'Sch k).Opens := (fMor k) ⁻¹ᵁ V
  have hz0 : z₀R k ≠ 0 := fun h0 =>
    Polynomial.X_ne_zero (R := A₂ k) (congr_arg Subtype.val h0)
  have hVne : (V : Set (XSch k)).Nonempty :=
    ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (RCone k)), fun h => hz0 (Ideal.mem_bot.mp h)⟩
  have hV'ne : (V' : Set (X'Sch k)).Nonempty := by
    obtain ⟨p, hp⟩ := hVne
    refine ⟨((inv (fMor k ∣_ V) : V.toScheme ⟶ V'.toScheme).base ⟨p, hp⟩).1,
      ((inv (fMor k ∣_ V)).base ⟨p, hp⟩).2⟩
  exact ⟨V', V, dense_iff_inter_open.mpr fun _ hW ⟨w, hw⟩ => by
      obtain ⟨v, hv⟩ := hV'ne
      obtain ⟨z, _, hzW, hzV⟩ := (IrreducibleSpace.isIrreducible_univ (X := X'Sch k)).2 _ _
        hW V'.isOpen ⟨w, trivial, hw⟩ ⟨v, trivial, hv⟩
      exact ⟨z, hzW, hzV⟩,
    dense_iff_inter_open.mpr fun _ hW ⟨w, hw⟩ => by
      obtain ⟨v, hv⟩ := hVne
      obtain ⟨z, _, hzW, hzV⟩ := (IrreducibleSpace.isIrreducible_univ (X := XSch k)).2 _ _
        hW V.isOpen ⟨w, trivial, hw⟩ ⟨v, trivial, hv⟩
      exact ⟨z, hzW, hzV⟩,
    fMor k ∣_ V, inferInstance, morphismRestrict_ι (fMor k) V⟩

/-! #### The exceptional divisor `IF` (`= f^*(m₀)`), `excLocus = IF.support`, and `IsSNCDivisor` -/

noncomputable def iOrigin (k : Type u) [Field k] : Spec (CommRingCat.of k) ⟶ XSch k :=
  Spec.map (CommRingCat.ofHom (augR k))

instance instIsClosedImmersionIOrigin (k : Type u) [Field k] :
    IsClosedImmersion (iOrigin k) :=
  IsClosedImmersion.spec_of_surjective _ (augR_surjective k)

lemma range_iOrigin (k : Type u) [Field k] :
    Set.range (iOrigin k).base = {originPt k} := by
  ext p; constructor
  · rintro ⟨q, rfl⟩
    have hq : q.asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
    refine PrimeSpectrum.ext ?_
    change Ideal.comap (augR k) q.asIdeal = m₀Ideal k
    rw [hq, m₀Ideal_eq_ker]; rfl
  · rintro rfl
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    change Ideal.comap (augR k) ⊥ = m₀Ideal k
    rw [m₀Ideal_eq_ker]; rfl

noncomputable def IF (k : Type u) [Field k] : (X'Sch k).IdealSheafData :=
  (iOrigin k).ker.comap (fMor k)

lemma mem_support_IF_iff (k : Type u) [Field k] (x : X'Sch k) :
    x ∈ (IF k).support ↔ (fMor k).base x = originPt k := by
  rw [IF, Scheme.IdealSheafData.support_comap]
  change (fMor k).base x ∈ ((iOrigin k).ker.support : Set (XSch k)) ↔ _
  rw [Scheme.Hom.support_ker, range_iOrigin,
    ((iOrigin k).isClosedEmbedding.isClosed_range |> fun h =>
      by rwa [range_iOrigin] at h : IsClosed ({originPt k} : Set (XSch k))).closure_eq,
    Set.mem_singleton_iff]

/-- Two distinct closed points `(a, b, 0)` of `Spec (A₂ k)[Z]` in any nonempty open of `F ∩ U₂`! -/
lemma u₁_evalZero_bot_mem_U₂ (k : Type u) [Field k] [CharZero k] :
    (U₁Open k).ι.base ((u₁Iso k).inv.base
      ((Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))).base
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (A₁ k)))) ∈ U₂Open k := by
  let η₁ : PrimeSpectrum (A₁ k) := ⟨⊥, Ideal.isPrime_bot⟩
  let q₁ : PrimeSpectrum (Polynomial (A₁ k)) :=
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))).base η₁
  let pt₁ : U₁Open k := (u₁Iso k).inv.base q₁
  intro hT₂
  have hT₂' : T₂ k ∈ pt₁.1.asHomogeneousIdeal := hT₂
  let pSpec : PrimeSpectrum (HomogeneousLocalization.Away (ℬCone k) (T₁ k)) :=
    (Spec.map (CommRingCat.ofHom (awayT₁Equiv k).toRingHom)).base q₁
  have hpt_eq : (Proj.basicOpenIsoSpec (ℬCone k) (T₁ k) (T₁_mem k) one_pos).inv.base pSpec = pt₁ := rfl
  rw [← hpt_eq] at hT₂'
  have hnot_pre : pSpec ∉ (Proj.awayι (ℬCone k) (T₁ k) (T₁_mem k) one_pos) ⁻¹ᵁ U₂Open k :=
    fun hc => hc hT₂'
  rw [U₂Open, Proj.awayι_preimage_basicOpen (ℬCone k) (T₁_mem k) one_pos (T₂_mem k) one_pos]
    at hnot_pre
  have hmem : HomogeneousLocalization.Away.isLocalizationElem (T₁_mem k) (T₂_mem k) ∈
      pSpec.asIdeal := Classical.not_not.mp hnot_pre
  have hmk' : awayT₁Equiv k (HomogeneousLocalization.Away.isLocalizationElem (T₁_mem k) (T₂_mem k)) =
      Polynomial.C (wA₁ k) :=
    IsLocalization.injective (LocXA₁ k)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
      ((awayT₁Hom_spec k _).trans (by
        rw [evAwayT₁_mk k 1 (T₂ k ^ 1) _ (z₀R k) (by rw [pow_one]; rfl),
          rConeToPolyA₁_z₀, pow_one, map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]))
  have hcw : Polynomial.C (wA₁ k) ∈ q₁.asIdeal := by
    rw [← hmk']; exact hmem
  have hw0 : Polynomial.eval 0 (Polynomial.C (wA₁ k)) ∈ (⊥ : Ideal (A₁ k)) := hcw
  rw [Polynomial.eval_C, Ideal.mem_bot] at hw0
  exact wA₁_ne_zero k hw0

lemma u₂_fiber_point_in_open (k : Type u) [Field k] (V : (X'Sch k).Opens)
    (x : X'Sch k) (hxV : x ∈ V) (hx2 : x ∈ U₂Open k) (hxf : (fMor k).base x = originPt k) :
    ∃ q0 : PrimeSpectrum (A₂ k),
      (U₂Open k).ι.base ((u₂Iso k).inv.base
        ((Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))).base q0)) ∈ V := by
  let q : PrimeSpectrum (Polynomial (A₂ k)) := (u₂Iso k).hom.base ⟨x, hx2⟩
  have hX_mem : (Polynomial.X : Polynomial (A₂ k)) ∈ q.asIdeal := by
    have hfx : ((u₂Iso k).inv ≫ (U₂Open k).ι ≫ fMor k).base q = originPt k := by
      change (fMor k).base (((u₂Iso k).hom ≫ (u₂Iso k).inv ≫ (U₂Open k).ι).base ⟨x, hx2⟩) = _
      rw [Iso.hom_inv_id_assoc]; exact hxf
    rw [u₂Iso_inv_fMor] at hfx
    have hz : z₀R k ∈ (originPt k).asIdeal := Ideal.subset_span (by simp)
    rw [← congr_arg PrimeSpectrum.asIdeal hfx] at hz
    exact hz
  have hsurj : Function.Surjective (Polynomial.evalRingHom (R := A₂ k) 0) :=
    fun α => ⟨Polynomial.C α, Polynomial.eval_C⟩
  let q0 : PrimeSpectrum (A₂ k) :=
    ⟨q.asIdeal.map (Polynomial.evalRingHom 0),
      Ideal.map_isPrime_of_surjective hsurj fun P hP => by
        obtain ⟨Q, rfl⟩ : Polynomial.X ∣ P :=
          Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero P).trans hP)
        exact q.asIdeal.mul_mem_right Q hX_mem⟩
  have hq_eq : (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))).base q0 = q := by
    refine PrimeSpectrum.ext (le_antisymm ?_ fun P hP => Ideal.mem_map_of_mem _ hP)
    intro P hP
    obtain ⟨S, hS, hSP⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hP
    obtain ⟨Q, hQ⟩ : Polynomial.X ∣ P - S := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub,
        show Polynomial.eval 0 S = Polynomial.eval 0 P from hSP, sub_self]
    rw [show P = Polynomial.X * Q + S from eq_add_of_sub_eq hQ]
    exact q.asIdeal.add_mem (q.asIdeal.mul_mem_right Q hX_mem) hS
  refine ⟨q0, ?_⟩
  rw [hq_eq]
  change ((u₂Iso k).hom ≫ (u₂Iso k).inv ≫ (U₂Open k).ι).base ⟨x, hx2⟩ ∈ V
  rw [Iso.hom_inv_id_assoc]; exact hxV

lemma u₁_fiber_point_in_open (k : Type u) [Field k] [CharZero k] (V : (X'Sch k).Opens)
    (x : X'Sch k) (hxV : x ∈ V) (hx1 : x ∈ U₁Open k) (hxf : (fMor k).base x = originPt k) :
    ∃ r0 : PrimeSpectrum (A₁ k),
      (U₁Open k).ι.base ((u₁Iso k).inv.base
        ((Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))).base r0)) ∈ V := by
  let q₁ : PrimeSpectrum (Polynomial (A₁ k)) := (u₁Iso k).hom.base ⟨x, hx1⟩
  have hY_mem : (Polynomial.X : Polynomial (A₁ k)) ∈ q₁.asIdeal := by
    have hfx : ((u₁Iso k).inv ≫ (U₁Open k).ι ≫ fMor k).base q₁ = originPt k := by
      change (fMor k).base (((u₁Iso k).hom ≫ (u₁Iso k).inv ≫ (U₁Open k).ι).base ⟨x, hx1⟩) = _
      rw [Iso.hom_inv_id_assoc]; exact hxf
    rw [u₁Iso_inv_fMor] at hfx
    have hy : y₀R k ∈ (originPt k).asIdeal := Ideal.subset_span (by simp)
    rw [← congr_arg PrimeSpectrum.asIdeal hfx] at hy
    have hy' : rConeToPolyA₁ k (y₀R k) ∈ q₁.asIdeal := hy
    rwa [rConeToPolyA₁_y₀] at hy'
  have hsurj : Function.Surjective (Polynomial.evalRingHom (R := A₁ k) 0) :=
    fun α => ⟨Polynomial.C α, Polynomial.eval_C⟩
  let r0 : PrimeSpectrum (A₁ k) :=
    ⟨q₁.asIdeal.map (Polynomial.evalRingHom 0),
      Ideal.map_isPrime_of_surjective hsurj fun P hP => by
        obtain ⟨Q, rfl⟩ : Polynomial.X ∣ P :=
          Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero P).trans hP)
        exact q₁.asIdeal.mul_mem_right Q hY_mem⟩
  have hr0_eq : (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))).base r0 = q₁ := by
    refine PrimeSpectrum.ext (le_antisymm ?_ fun P hP => Ideal.mem_map_of_mem _ hP)
    intro P hP
    obtain ⟨S, hS, hSP⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hP
    obtain ⟨Q, hQ⟩ : Polynomial.X ∣ P - S := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub,
        show Polynomial.eval 0 S = Polynomial.eval 0 P from hSP, sub_self]
    rw [show P = Polynomial.X * Q + S from eq_add_of_sub_eq hQ]
    exact q₁.asIdeal.add_mem (q₁.asIdeal.mul_mem_right Q hY_mem) hS
  refine ⟨r0, ?_⟩; rw [hr0_eq]
  change ((u₁Iso k).hom ≫ (u₁Iso k).inv ≫ (U₁Open k).ι).base ⟨x, hx1⟩ ∈ V
  rw [Iso.hom_inv_id_assoc]; exact hxV

lemma poly_evalZero_prime_lift {A : Type u} [CommRing A]
    (q : PrimeSpectrum (Polynomial A)) (hX : (Polynomial.X : Polynomial A) ∈ q.asIdeal) :
    ∃ q0 : PrimeSpectrum A,
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))).base q0 = q := by
  have hsurj : Function.Surjective (Polynomial.evalRingHom (R := A) 0) :=
    fun α => ⟨Polynomial.C α, Polynomial.eval_C⟩
  refine ⟨⟨q.asIdeal.map (Polynomial.evalRingHom 0),
    Ideal.map_isPrime_of_surjective hsurj fun P hP => by
      obtain ⟨Q, rfl⟩ : Polynomial.X ∣ P :=
        Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero P).trans hP)
      exact q.asIdeal.mul_mem_right Q hX⟩,
    PrimeSpectrum.ext (le_antisymm ?_ fun P hP => Ideal.mem_map_of_mem _ hP)⟩
  intro P hP
  obtain ⟨S, hS, hSP⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hP
  obtain ⟨Q, hQ⟩ : Polynomial.X ∣ P - S := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    rw [Polynomial.eval_sub, show Polynomial.eval 0 S = Polynomial.eval 0 P from hSP, sub_self]
  have hPeq : P = Polynomial.X * Q + S := eq_add_of_sub_eq hQ
  rw [hPeq]; exact q.asIdeal.add_mem (q.asIdeal.mul_mem_right Q hX) hS

lemma exists_two_points_in_fiber (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (V : (X'Sch k).Opens) (x : X'Sch k) (hxV : x ∈ V)
    (hxf : (fMor k).base x = originPt k) :
    ∃ y₁ y₂ : X'Sch k, y₁ ∈ V ∧ y₂ ∈ V ∧ y₁ ≠ y₂ ∧
      (fMor k).base y₁ = originPt k ∧ (fMor k).base y₂ = originPt k := by
  -- Map `Spec (A₂ k) ⟶ Spec (A₂ k)[Z] ⟶ U₂ ⟶ X'Sch k` (closed fiber `Z = 0` inside `U₂`)!
  let iF₂ : Spec (CommRingCat.of (A₂ k)) ⟶ X'Sch k :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) ≫ (u₂Iso k).inv ≫ (U₂Open k).ι
  have hiF₂_inj : Function.Injective iF₂.base :=
    (U₂Open k).ι.isOpenEmbedding.injective.comp <|
      (u₂Iso k).inv.homeomorph.injective.comp <|
        PrimeSpectrum.comap_injective_of_surjective _ fun α => ⟨Polynomial.C α, Polynomial.eval_C⟩
  have hiF₂_f : ∀ q : Spec (CommRingCat.of (A₂ k)), (fMor k).base (iF₂.base q) = originPt k :=
    fun q => by
      change (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) ≫
        ((u₂Iso k).inv ≫ (U₂Open k).ι ≫ fMor k)).base q = originPt k
      rw [u₂Iso_inv_fMor, ← Spec.map_comp]
      refine PrimeSpectrum.ext (le_antisymm ?_ ?_)
      · have hle : m₀Ideal k ≤ Ideal.comap ((Polynomial.evalRingHom 0).comp (RCone k).val.toRingHom)
            q.asIdeal := by
          rw [m₀Ideal, Ideal.span_le]
          rintro _ (rfl | rfl | rfl) <;>
            simp [x₀R, y₀R, z₀R, x₀Raw, y₀Raw, z₀Raw]
        exact ((m₀Ideal_isMaximal k).eq_of_le
          (q.isPrime.comap _).ne_top hle).symm.le
      · change m₀Ideal k ≤ Ideal.comap ((Polynomial.evalRingHom 0).comp (RCone k).val.toRingHom) q.asIdeal
        rw [m₀Ideal, Ideal.span_le]
        rintro _ (rfl | rfl | rfl) <;>
          simp [x₀R, y₀R, z₀R, x₀Raw, y₀Raw, z₀Raw]
  let W : (Spec (CommRingCat.of (A₂ k))).Opens := iF₂ ⁻¹ᵁ V
  -- Show `W` is nonempty (even if `x = O ∈ U₁ \ U₂`, `iF₂(Spec A₂)` is dense in `F`!).
  have hW_ne : (W : Set (Spec (CommRingCat.of (A₂ k)))).Nonempty := by
    rcases mem_U₂_or_U₁ k x with hx2 | hx1
    · exact u₂_fiber_point_in_open k V x hxV hx2 hxf
    · -- `x ∈ U₁` with `f(x) = originPt`: `Y₁ ∈ q₁`, map `Spec (A₁ k) ⟶ U₁ ⟶ X'Sch k`, pick `w ≠ 0`!
      let iF₁ : Spec (CommRingCat.of (A₁ k)) ⟶ X'Sch k :=
        Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) ≫ (u₁Iso k).inv ≫ (U₁Open k).ι
      obtain ⟨r0, hr0_V⟩ := u₁_fiber_point_in_open k V x hxV hx1 hxf
      -- The generic point `⊥` of `Spec (A₁ k)` lies in `iF₁ ⁻¹ᵁ V` AND in `D(T₂) = U₂Open k`!
      have _ : IsIntegral (Spec (CommRingCat.of (A₁ k))) := isIntegral_spec_of_isDomain _
      let η₁ : PrimeSpectrum (A₁ k) := ⟨⊥, Ideal.isPrime_bot⟩
      have hη₁_V : iF₁.base η₁ ∈ V :=
        ((primeSpectrum_isGenericPoint_bot (A₁ k)).mem_open_set_iff (iF₁ ⁻¹ᵁ V).isOpen).mpr ⟨r0, trivial, hr0_V⟩
      have hη₁_U₂ : iF₁.base η₁ ∈ U₂Open k := u₁_evalZero_bot_mem_U₂ k
      -- Now apply the `U₂` branch to `iF₁.base η₁ ∈ V ∩ U₂`!
      have hfx : (fMor k).base (iF₁.base η₁) = originPt k := by
        change (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) ≫
          ((u₁Iso k).inv ≫ (U₁Open k).ι ≫ fMor k)).base η₁ = originPt k
        rw [u₁Iso_inv_fMor, ← Spec.map_comp]
        have hcp : (Ideal.comap ((Polynomial.evalRingHom 0).comp (rConeToPolyA₁ k).toRingHom)
            η₁.asIdeal).IsPrime := η₁.isPrime.comap _
        refine PrimeSpectrum.ext ((m₀Ideal_isMaximal k).eq_of_le hcp.ne_top (by
          rw [m₀Ideal, Ideal.span_le]
          rintro _ (rfl | rfl | rfl)
          · change Polynomial.eval 0 (rConeToPolyA₁ k (x₀R k)) ∈ (⊥ : Ideal (A₁ k)); simp [rConeToPolyA₁_x₀]
          · change Polynomial.eval 0 (rConeToPolyA₁ k (y₀R k)) ∈ (⊥ : Ideal (A₁ k)); simp [rConeToPolyA₁_y₀]
          · change Polynomial.eval 0 (rConeToPolyA₁ k (z₀R k)) ∈ (⊥ : Ideal (A₁ k)); simp [rConeToPolyA₁_z₀])).symm
      exact u₂_fiber_point_in_open k V (iF₁.base η₁) hη₁_V hη₁_U₂ hfx
  -- Pick two distinct points of `W ⊆ Spec (A₂ k)`: the generic point `⊥` AND a closed point `m ∈ W`!
  obtain ⟨q0, hq0⟩ := hW_ne
  let η₂ : PrimeSpectrum (A₂ k) := ⟨⊥, Ideal.isPrime_bot⟩
  have hη₂ : η₂ ∈ W :=
    ((primeSpectrum_isGenericPoint_bot (A₂ k)).mem_open_set_iff W.isOpen).mpr ⟨q0, trivial, hq0⟩
  -- Since `W` is open and `η₂ ∈ W`, pick a nonzero `h ∈ A₂ k` with `D(h) ≤ W`, and a maximal ideal `m ∌ h`!
  obtain ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, hηh, hhW⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hη₂ W.isOpen
  have hh0 : h ≠ 0 := fun h0 => hηh (by simp [η₂, h0])
  -- Since `A₂ k` has infinitely many maximal ideals (e.g. `(x - c, y - d)` for `d² = c³ - c`), pick `m ≠ ⊥` with `h ∉ m`!
  have hex_max : ∃ m : PrimeSpectrum (A₂ k), h ∉ m.asIdeal ∧ m ≠ η₂ := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (A₂Decomp k).symm.surjective h
    -- Norm `N(h) = a² - b² (X³ - X) ≠ 0` has finitely many roots in the infinite field `k`!
    let N : Polynomial k := a ^ 2 - b ^ 2 * (Polynomial.X ^ 3 - Polynomial.X)
    have hN : (A₂Decomp k).symm (a, b) * conjA₂ k ((A₂Decomp k).symm (a, b)) =
        Polynomial.aeval (xA₂ k) N := by
      rw [conjA₂_mk, A₂_mk_mul]
      have h1 : a * -b + a * b = 0 := by ring
      have h2 : a * a + b * -b * (Polynomial.X ^ 3 - Polynomial.X) = N := by dsimp [N]; ring
      rw [h1, h2, A₂_mk_eq, map_zero, zero_mul, add_zero]
    have hN0 : N ≠ 0 := fun h0 =>
      mul_ne_zero hh0 ((map_ne_zero_iff (conjA₂ k) (conjA₂ k).injective).mpr hh0)
        (by rw [hN, h0, map_zero])
    obtain ⟨c, hc⟩ : ∃ c : k, Polynomial.eval c N ≠ 0 := by
      classical
      by_contra hall; push Not at hall
      exact (Set.infinite_univ (α := k)) ((N.roots.toFinset.finite_toSet).subset fun c _ =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hN0).mpr (hall c)))
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (c ^ 3 - c)
    let evcd : A₂ k →+* k := Ideal.Quotient.lift (Ideal.span {g₂Poly k})
      (MvPolynomial.eval ![c, d]) fun p hp => by
        rw [Ideal.mem_span_singleton] at hp; obtain ⟨t, rfl⟩ := hp
        simp [g₂Poly, sq, ← hd]
    refine ⟨⟨RingHom.ker evcd, RingHom.ker_isPrime evcd⟩, fun hmem => hc ?_, fun heq => ?_⟩
    · have hmul0 : evcd (Polynomial.aeval (xA₂ k) N) = 0 := by
        rw [← hN, map_mul, show evcd ((A₂Decomp k).symm (a, b)) = 0 from hmem, zero_mul]
      have hevN : evcd (Polynomial.aeval (xA₂ k) N) = Polynomial.eval c N := by
        induction N using Polynomial.induction_on' with
        | add _ _ h1 h2 => simp only [map_add, Polynomial.eval_add, h1, h2]
        | monomial m s =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, map_mul, map_pow, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          have hxc : evcd (xA₂ k) = c := by simp [evcd, xA₂]
          have hsc : evcd (algebraMap k (A₂ k) s) = s := by
            change MvPolynomial.eval ![c, d] (MvPolynomial.C s) = s; simp
          rw [hxc, hsc]
      rwa [← hevN]
    · have hx_ker : xA₂ k - algebraMap k (A₂ k) c ∈ RingHom.ker evcd := by
        change evcd (xA₂ k - algebraMap k (A₂ k) c) = 0
        rw [map_sub]
        have h1 : evcd (xA₂ k) = c := by simp [evcd, xA₂]
        have h2 : evcd (algebraMap k (A₂ k) c) = c := by
          change MvPolynomial.eval ![c, d] (MvPolynomial.C c) = c; simp
        rw [h1, h2, sub_self]
      rw [show RingHom.ker evcd = ⊥ from congr_arg PrimeSpectrum.asIdeal heq] at hx_ker
      have heq_poly : (Polynomial.X - Polynomial.C c : Polynomial k) = 0 :=
        (A₂_ext (k := k) (a₁ := Polynomial.X - Polynomial.C c) (b₁ := 0) (a₂ := 0) (b₂ := 0)
          (by simpa [A₂_mk_eq] using hx_ker)).1
      have := congr_arg (fun p : Polynomial k => p.coeff 1) heq_poly
      simp at this
  obtain ⟨m, hmh, hm_ne⟩ := hex_max
  exact ⟨iF₂.base m, iF₂.base η₂, hhW hmh, hη₂, fun he => hm_ne (hiF₂_inj he),
    hiF₂_f m, hiF₂_f η₂⟩

lemma excLocus_fMor (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    excLocus (fMor k) = ((IF k).support : Set (X'Sch k)) := by
  ext x
  change (¬ ∃ V : (X'Sch k).Opens, x ∈ V ∧ IsOpenImmersion (V.ι ≫ fMor k)) ↔ x ∈ (IF k).support
  rw [mem_support_IF_iff]
  constructor
  · intro hnot
    by_contra hne
    rcases (mem_punctOpen_iff k _).mpr hne with hz | hy
    · let Uz : (XSch k).Opens := PrimeSpectrum.basicOpen (z₀R k)
      have ho : IsOpenImmersion ((fMor k ∣_ Uz) ≫ Uz.ι) := inferInstance
      exact hnot ⟨(fMor k) ⁻¹ᵁ Uz, hz, by rwa [morphismRestrict_ι] at ho⟩
    · let Uy : (XSch k).Opens := PrimeSpectrum.basicOpen (y₀R k)
      have ho : IsOpenImmersion ((fMor k ∣_ Uy) ≫ Uy.ι) := inferInstance
      exact hnot ⟨(fMor k) ⁻¹ᵁ Uy, hy, by rwa [morphismRestrict_ι] at ho⟩
  · rintro hfx ⟨V, hxV, hopen⟩
    obtain ⟨y₁, y₂, hy₁, hy₂, hne, hf₁, hf₂⟩ := exists_two_points_in_fiber k V x hxV hfx
    have heq : (V.ι ≫ fMor k).base ⟨y₁, hy₁⟩ = (V.ι ≫ fMor k).base ⟨y₂, hy₂⟩ := hf₁.trans hf₂.symm
    exact hne (congr_arg Subtype.val (hopen.base_open.injective heq))

/-- Exact computation of `(IF k).ideal` on `U₂` (`= (Z)`) and on `U₁` (`= (Y₁)`), and of
`(IF k).subscheme` (covered by `Spec (A₂ k)` and `Spec (A₁ k)`, hence integral and smooth)! -/
lemma ker_pullback_spec_quot {R B Q : Type u} [CommRing R] [CommRing B] [CommRing Q]
    (φ : R →+* B) (π : R →+* Q) (hπ : Function.Surjective π) :
    (Limits.pullback.fst (Spec.map (CommRingCat.ofHom φ))
      (Spec.map (CommRingCat.ofHom π))).ker.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
        (Ideal.map φ (RingHom.ker π)) := by
  -- Use `pullbackSpecIso R B Q` (with `Algebra R B := φ.toAlgebra`, `Algebra R Q := π.toAlgebra`)!
  let _ : Algebra R B := φ.toAlgebra
  let _ : Algebra R Q := π.toAlgebra
  have hfst : (AlgebraicGeometry.pullbackSpecIso R B Q).inv ≫
      Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R B)))
        (Spec.map (CommRingCat.ofHom (algebraMap R Q))) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) :=
    AlgebraicGeometry.pullbackSpecIso_inv_fst R B Q
  change (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (Spec.map (CommRingCat.ofHom (algebraMap R Q)))).ker.ideal ⟨⊤, isAffineOpen_top _⟩ = _
  rw [← Scheme.Hom.ker_comp_of_isIso (AlgebraicGeometry.pullbackSpecIso R B Q).inv, hfst]
  have hker_inc : RingHom.ker (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := B) (B := Q)) =
      Ideal.map φ (RingHom.ker π) := by
    let J := Ideal.map φ (RingHom.ker π)
    refine le_antisymm ?_ ?_
    · intro b hb

      let qLift : R ⧸ RingHom.ker π →+* B ⧸ J :=
        Ideal.Quotient.lift (RingHom.ker π) ((Ideal.Quotient.mk J).comp φ)
          fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φ hr)
      let qTo : Q →+* B ⧸ J :=
        qLift.comp (RingHom.quotientKerEquivOfSurjective hπ).symm.toRingHom
      have hqTo : ∀ r : R, qTo (π r) = Ideal.Quotient.mk J (φ r) := fun r => by
        change qLift ((RingHom.quotientKerEquivOfSurjective hπ).symm
          ((RingHom.quotientKerEquivOfSurjective hπ) (Ideal.Quotient.mk _ r))) = _
        rw [RingEquiv.symm_apply_apply]; rfl
      let _ : Algebra R (B ⧸ J) := ((Ideal.Quotient.mk J).comp φ).toAlgebra
      let bilin : B →ₗ[R] Q →ₗ[R] B ⧸ J :=
        { toFun := fun b' =>
            { toFun := fun q' => Ideal.Quotient.mk J b' * qTo q'
              map_add' := fun _ _ => by rw [map_add, mul_add]
              map_smul' := fun r q' => by
                change Ideal.Quotient.mk J b' * qTo (π r * q') =
                  Ideal.Quotient.mk J (φ r) * (Ideal.Quotient.mk J b' * qTo q')
                rw [map_mul, hqTo r]; ring }
          map_add' := fun b₁ b₂ => LinearMap.ext fun q' => by
            change Ideal.Quotient.mk J (b₁ + b₂) * qTo q' =
              Ideal.Quotient.mk J b₁ * qTo q' + Ideal.Quotient.mk J b₂ * qTo q'
            rw [map_add, add_mul]
          map_smul' := fun r b' => LinearMap.ext fun q' => by
            change Ideal.Quotient.mk J (φ r * b') * qTo q' =
              Ideal.Quotient.mk J (φ r) * (Ideal.Quotient.mk J b' * qTo q')
            rw [map_mul, mul_assoc] }
      have h0 : Ideal.Quotient.mk J b = 0 := by
        have := congr_arg (TensorProduct.lift bilin) hb
        simpa [bilin, Algebra.TensorProduct.includeLeftRingHom] using this
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change (φ r) ⊗ₜ[R] (1 : Q) = 0
      have hlhs : r • (1 : B) = φ r := (Algebra.algebraMap_eq_smul_one (A := B) r).symm
      have hrhs : r • (1 : Q) = π r := (Algebra.algebraMap_eq_smul_one (A := Q) r).symm
      rw [← hlhs, TensorProduct.smul_tmul, hrhs, show π r = 0 from hr, TensorProduct.tmul_zero]
  rw [← hker_inc, Scheme.Hom.ker_apply]
  ext s
  rw [RingHom.mem_ker, Ideal.mem_map_iff_of_surjective _
    (fun t => ⟨(Scheme.ΓSpecIso (.of B)).hom t, by change ((Scheme.ΓSpecIso (.of B)).hom ≫ (Scheme.ΓSpecIso (.of B)).inv) t = t; simp⟩)]
  constructor
  · intro hs
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of B)).hom s, ?_, by
      change ((Scheme.ΓSpecIso (.of B)).hom ≫ (Scheme.ΓSpecIso (.of B)).inv) s = s; simp⟩
    change Algebra.TensorProduct.includeLeftRingHom ((Scheme.ΓSpecIso (.of B)).hom s) = 0
    have hnat := Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := B) (B := Q)))
    have := congr_arg (fun m => m s) hnat
    have hs' : (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := B) (B := Q)))).appTop s = 0 := hs
    dsimp at this; rw [← this, hs', map_zero]
  · rintro ⟨b, hb, rfl⟩
    have hnat := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := B) (B := Q)))
    have := congr_arg (fun m => m b) hnat
    change (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := B) (B := Q)))).appTop _ = 0
    dsimp at this; rw [← this]
    change (Scheme.ΓSpecIso (.of (TensorProduct R B Q))).inv (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := B) (B := Q) b) = 0
    rw [hb, map_zero]

lemma ideal_map_m₀_polyA₂ (k : Type u) [Field k] :
    Ideal.map (RCone k).val.toRingHom (RingHom.ker (augR k)) =
      Ideal.span {(Polynomial.X : Polynomial (A₂ k))} := by
  rw [← m₀Ideal_eq_ker, m₀Ideal, Ideal.map_span]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]; rintro _ ⟨_, rfl | rfl | rfl, rfl⟩
    · exact Ideal.mul_mem_left _ (Polynomial.C (xA₂ k)) (Ideal.subset_span rfl)
    · exact Ideal.mul_mem_left _ (Polynomial.C (yA₂ k)) (Ideal.subset_span rfl)
    · exact Ideal.subset_span rfl
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨z₀R k, by simp, rfl⟩

lemma ideal_map_m₀_polyA₁ (k : Type u) [Field k] [CharZero k] :
    Ideal.map (rConeToPolyA₁ k).toRingHom (RingHom.ker (augR k)) =
      Ideal.span {(Polynomial.X : Polynomial (A₁ k))} := by
  rw [← m₀Ideal_eq_ker, m₀Ideal, Ideal.map_span]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]; rintro _ ⟨_, rfl | rfl | rfl, rfl⟩
    · change rConeToPolyA₁ k (x₀R k) ∈ _; rw [rConeToPolyA₁_x₀]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · change rConeToPolyA₁ k (y₀R k) ∈ _; rw [rConeToPolyA₁_y₀]
      exact Ideal.subset_span rfl
    · change rConeToPolyA₁ k (z₀R k) ∈ _; rw [rConeToPolyA₁_z₀]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨y₀R k, by simp, rConeToPolyA₁_y₀ k⟩

/-- Principal-generator computation for `(IF k).ideal` on each affine chart `U₂` and `U₁`! -/
lemma IF_ideal_of_chart {k : Type u} [Field k] {B : Type u} [CommRing B] [IsDomain B]
    (U : (X'Sch k).affineOpens) (eU : U.1.toScheme ≅ Spec (CommRingCat.of B))
    (φ : RCone k →+* B) (hfac : eU.inv ≫ U.1.ι ≫ fMor k = Spec.map (CommRingCat.ofHom φ))
    (b : B) (hb0 : b ≠ 0) (hmap : Ideal.map φ (RingHom.ker (augR k)) = Ideal.span {b}) :
    ∃ t : Γ(X'Sch k, U.1), t ∈ nonZeroDivisors Γ(X'Sch k, U.1) ∧
      (IF k).ideal U = Ideal.span {t} := by
  let eUApp : Γ(Spec (CommRingCat.of B), ⊤) ≅ Γ(U.1.toScheme, ⊤) :=
    { hom := eU.hom.appTop
      inv := eU.inv.appTop
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop] }
  let eRing : B ≃+* Γ(X'Sch k, U.1) :=
    ((Scheme.ΓSpecIso (CommRingCat.of B)).symm ≪≫ eUApp ≪≫
      U.1.topIso).commRingCatIsoToRingEquiv
  refine ⟨eRing b, ?_, ?_⟩
  · have _ : IsDomain Γ(X'Sch k, U.1) := eRing.symm.toMulEquiv.isDomain B
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 =>
      hb0 (eRing.injective (by rw [h0, map_zero]))
  · have hcomap : (IF k).comap (eU.inv ≫ U.1.ι) =
        (Limits.pullback.fst (Spec.map (CommRingCat.ofHom φ)) (iOrigin k)).ker := by
      rw [IF, ← Scheme.IdealSheafData.comap_comp, Category.assoc, hfac,
        Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
    have htop := ker_pullback_spec_quot φ (augR k) (augR_surjective k)
    rw [hmap, Ideal.map_span, Set.image_singleton] at htop
    change (IF k).ideal U = _
    have hpull : ((IF k).comap (eU.inv ≫ U.1.ι)).ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.map (U.1.topIso.inv ≫ eU.inv.appTop).hom ((IF k).ideal U) := by
      rw [Scheme.IdealSheafData.comap_comp]
      -- Pull back along open immersion `U.1.ι` and isomorphism `eU.inv`!
      have h1 : ((IF k).comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩ =
          Ideal.map U.1.topIso.inv.hom ((IF k).ideal U) := by
        rw [Scheme.IdealSheafData.comap, Scheme.Hom.ker_apply]
        -- Use `isPullback` of `subschemeι` restricted to `U`!
        let p1 := Limits.pullback.fst U.1.ι (IF k).subschemeι
        have heq_sub : ((IF k).subschemeι ∣_ U.1).ker.ideal ⟨⊤, isAffineOpen_top _⟩ =
            Ideal.map U.1.topIso.inv.hom ((IF k).ideal U) := by
          rw [Scheme.Hom.ker_apply]
          change RingHom.ker ((IF k).subschemeι ∣_ U.1).appTop.hom = _
          rw [morphismRestrict_appTop]
          ext s
          rw [RingHom.mem_ker, Ideal.mem_map_iff_of_surjective _
            (fun t => ⟨U.1.topIso.hom t, by change (U.1.topIso.hom ≫ U.1.topIso.inv) t = t; rw [Iso.hom_inv_id]; rfl⟩)]
          constructor
          · intro hs
            refine ⟨U.1.topIso.hom s, ?_, by
              change (U.1.topIso.hom ≫ U.1.topIso.inv) s = s; rw [Iso.hom_inv_id]; rfl⟩
            rw [← Scheme.IdealSheafData.ker_subschemeι_app]
            let W : (IF k).subscheme.Opens := (IF k).subschemeι ⁻¹ᵁ U.1
            have hs' : ((IF k).subschemeι ∣_ U.1).appTop s = 0 := by
              simpa only [morphismRestrict_appTop] using hs
            have heq_m : ((IF k).subschemeι ∣_ U.1).appTop ≫ W.topIso.hom =
                U.1.topIso.hom ≫ (IF k).subschemeι.app U.1 := by
              rw [morphismRestrict_appTop]
              refine (Category.assoc _ _ W.topIso.hom).trans ?_
              rw [Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom]
              exact (congr_arg ((IF k).subschemeι.app _ ≫ ·)
                (((IF k).subscheme.presheaf.map_comp _ _).symm)).trans
                (((IF k).subschemeι.naturality _).symm)
            have hmap : W.topIso.hom (((IF k).subschemeι ∣_ U.1).appTop s) =
                (IF k).subschemeι.app U.1 (U.1.topIso.hom s) :=
              congr_arg (fun m => m s) heq_m
            rw [RingHom.mem_ker, ← hmap, hs', map_zero]
          · rintro ⟨r, hr, rfl⟩
            let W : (IF k).subscheme.Opens := (IF k).subschemeι ⁻¹ᵁ U.1
            rw [← Scheme.IdealSheafData.ker_subschemeι_app] at hr
            have hhr : (IF k).subschemeι.app U.1 r = 0 := hr
            have heq_m : U.1.topIso.inv ≫ ((IF k).subschemeι ∣_ U.1).appTop =
                (IF k).subschemeι.app U.1 ≫ W.topIso.inv := by
              rw [← cancel_mono W.topIso.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
                Category.comp_id, Iso.inv_comp_eq, morphismRestrict_appTop]
              refine (Category.assoc _ _ W.topIso.hom).trans ?_
              rw [Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom]
              exact (congr_arg ((IF k).subschemeι.app _ ≫ ·)
                (((IF k).subscheme.presheaf.map_comp _ _).symm)).trans
                (((IF k).subschemeι.naturality _).symm)
            have happ : ((IF k).subschemeι ∣_ U.1).appTop (U.1.topIso.inv r) =
                W.topIso.inv ((IF k).subschemeι.app U.1 r) := congr_arg (fun m => m r) heq_m
            have h0 : ((IF k).subschemeι ∣_ U.1).appTop (U.1.topIso.inv r) = 0 := by
              rw [happ, hhr, map_zero]
            simpa only [morphismRestrict_appTop] using h0
        rw [← heq_sub, ← Scheme.Hom.ker_apply]
        congr 1
        have hpb := isPullback_morphismRestrict (IF k).subschemeι U.1
        rw [← Scheme.Hom.ker_comp_of_isIso hpb.isoPullback.hom, hpb.isoPullback_hom_fst]
      have h2 : ∀ (J : U.1.toScheme.IdealSheafData),
          (J.comap eU.inv).ideal ⟨⊤, isAffineOpen_top _⟩ =
            Ideal.map eU.inv.appTop.hom (J.ideal ⟨⊤, isAffineOpen_top U.1.toScheme⟩) := fun J => by
        have _ : IsAffine U.1.toScheme := U.2
        have hpb : IsPullback (J.subschemeι ≫ eU.hom) (𝟙 J.subscheme) eU.inv J.subschemeι :=
          (IsPullback.of_horiz_isIso (fst := 𝟙 J.subscheme) (snd := J.subschemeι ≫ eU.hom)
            (f := J.subschemeι) (g := eU.inv) ⟨by simp⟩).flip
        rw [Scheme.IdealSheafData.comap,
          ← Scheme.Hom.ker_comp_of_isIso hpb.isoPullback.hom, hpb.isoPullback_hom_fst,
          Scheme.Hom.ker_apply]
        change RingHom.ker (J.subschemeι ≫ eU.hom).appTop.hom = _
        rw [Scheme.Hom.comp_appTop]
        ext s
        rw [RingHom.mem_ker, Ideal.mem_map_iff_of_surjective _
          (fun t => ⟨eUApp.hom t, by change (eUApp.hom ≫ eUApp.inv) t = t; rw [eUApp.hom_inv_id]; rfl⟩)]
        constructor
        · intro hs
          refine ⟨eU.hom.appTop s, ?_, by
            change (eUApp.hom ≫ eUApp.inv) s = s; rw [eUApp.hom_inv_id]; rfl⟩
          rwa [← Scheme.IdealSheafData.ker_subschemeι_app]
        · rintro ⟨r, hr, rfl⟩
          rw [← Scheme.IdealSheafData.ker_subschemeι_app] at hr
          change J.subschemeι.app ⊤ ((eUApp.inv ≫ eUApp.hom) r) = 0
          rw [eUApp.inv_hom_id]; exact hr
      rw [h2, h1, Ideal.map_map]; rfl
    rw [hcomap, iOrigin, htop] at hpull
    have hinv := congr_arg (Ideal.map (eUApp.hom ≫ U.1.topIso.hom).hom) hpull
    have hid : (eUApp.hom ≫ U.1.topIso.hom).hom.comp
        (U.1.topIso.inv ≫ eU.inv.appTop).hom = RingHom.id _ := by
      ext s; change ((U.1.topIso.inv ≫ eUApp.inv) ≫ (eUApp.hom ≫ U.1.topIso.hom)) s = s
      rw [Category.assoc, ← Category.assoc eUApp.inv, eUApp.inv_hom_id, Category.id_comp,
        Iso.inv_hom_id]; rfl
    rw [Ideal.map_map, hid, Ideal.map_id, Ideal.map_span, Set.image_singleton] at hinv
    rw [← hinv]; rfl

/-- Subscheme chart identification: `(IF k).subscheme ⁻¹ᵁ U₂ ≅ Spec (A₂ k)` and
`(IF k).subscheme ⁻¹ᵁ U₁ ≅ Spec (A₁ k)`! -/
lemma subscheme_IF_chart_iso {k : Type u} [Field k] {B C : Type u}
    [CommRing B] [CommRing C]
    (U : (X'Sch k).affineOpens) (eU : U.1.toScheme ≅ Spec (CommRingCat.of B))
    (φ : RCone k →+* B) (hfac : eU.inv ≫ U.1.ι ≫ fMor k = Spec.map (CommRingCat.ofHom φ))
    (πB : B →+* C) (hπB : Function.Surjective πB)
    (hker : RingHom.ker πB = Ideal.map φ (RingHom.ker (augR k))) :
    ∃ e : ((IF k).subschemeι ⁻¹ᵁ U.1).toScheme ≅ Spec (CommRingCat.of C),
      e.inv ≫ ((IF k).subschemeι ⁻¹ᵁ U.1).ι ≫ (IF k).subschemeι =
        Spec.map (CommRingCat.ofHom πB) ≫ eU.inv ≫ U.1.ι := by
  let W : (IF k).subscheme.Opens := (IF k).subschemeι ⁻¹ᵁ U.1
  let j₁ : W.toScheme ⟶ Spec (CommRingCat.of B) :=
    ((IF k).subschemeι ∣_ U.1) ≫ eU.hom
  let j₂ : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom πB)
  have _ : IsClosedImmersion j₁ := by unfold j₁; infer_instance
  have _ : IsClosedImmersion j₂ := IsClosedImmersion.spec_of_surjective _ hπB
  have hker_eq : j₁.ker = j₂.ker := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    have hj₁ : j₁.ker =
        (Limits.pullback.fst (Spec.map (CommRingCat.ofHom φ)) (iOrigin k)).ker := by
      have hpb1 : IsPullback ((IF k).subschemeι ∣_ U.1) W.ι U.1.ι (IF k).subschemeι :=
        isPullback_morphismRestrict (IF k).subschemeι U.1
      have hpb2 : IsPullback j₁ (𝟙 W.toScheme) eU.inv ((IF k).subschemeι ∣_ U.1) :=
        (IsPullback.of_horiz_isIso (fst := 𝟙 W.toScheme) (snd := j₁)
          (f := (IF k).subschemeι ∣_ U.1) (g := eU.inv) ⟨by simp [j₁]⟩).flip
      have hpb := hpb2.paste_vert hpb1
      have hk : j₁.ker = (IF k).comap (eU.inv ≫ U.1.ι) := by
        rw [Scheme.IdealSheafData.comap, ← Scheme.Hom.ker_comp_of_isIso hpb.isoPullback.hom,
          hpb.isoPullback_hom_fst]
      rw [hk, IF, ← Scheme.IdealSheafData.comap_comp, Category.assoc, hfac,
        Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
    rw [hj₁, iOrigin, ker_pullback_spec_quot φ (augR k) (augR_surjective k), ← hker,
      Scheme.Hom.ker_apply]
    ext s
    rw [Ideal.mem_map_iff_of_surjective _
      (fun t => ⟨(Scheme.ΓSpecIso (.of B)).hom t, by change ((Scheme.ΓSpecIso (.of B)).hom ≫ (Scheme.ΓSpecIso (.of B)).inv) t = t; simp⟩), RingHom.mem_ker]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hnat := congr_arg (fun m => m b)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom πB))
      change (Spec.map (CommRingCat.ofHom πB)).appTop _ = 0
      dsimp at hnat; rw [← hnat]
      change (Scheme.ΓSpecIso (.of C)).inv (πB b) = 0; rw [hb, map_zero]
    · intro hs
      refine ⟨(Scheme.ΓSpecIso (.of B)).hom s, ?_, by
        change ((Scheme.ΓSpecIso (.of B)).hom ≫ (Scheme.ΓSpecIso (.of B)).inv) s = s; simp⟩
      have hs' : (Spec.map (CommRingCat.ofHom πB)).appTop s = 0 := hs
      have hnat := congr_arg (fun m => m s) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom πB))
      dsimp at hnat; change πB _ = 0; rw [← hnat, hs', map_zero]
  let e : W.toScheme ≅ Spec (CommRingCat.of C) :=
    { hom := IsClosedImmersion.lift j₂ j₁ hker_eq.ge
      inv := IsClosedImmersion.lift j₁ j₂ hker_eq.le
      hom_inv_id := by rw [← cancel_mono j₁, Category.assoc, IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac, Category.id_comp]
      inv_hom_id := by rw [← cancel_mono j₂, Category.assoc, IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac, Category.id_comp] }
  refine ⟨e, ?_⟩
  have hfac_e : e.inv ≫ j₁ = j₂ := IsClosedImmersion.lift_fac j₁ j₂ hker_eq.le
  have h1 : e.inv ≫ ((IF k).subschemeι ∣_ U.1) = j₂ ≫ eU.inv := by
    rw [← cancel_mono eU.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hfac_e
  change e.inv ≫ (W.ι ≫ (IF k).subschemeι) = _
  rw [← morphismRestrict_ι, ← Category.assoc, h1, Category.assoc]

lemma isIntegral_and_smooth_IF (k : Type u) [Field k] [CharZero k] :
    IsIntegral (IF k).subscheme ∧ Smooth ((IF k).subschemeι ≫ πX' k) := by
  obtain ⟨e₂, he₂⟩ := subscheme_IF_chart_iso ⟨U₂Open k, isAffineOpen_U₂ k⟩ (u₂Iso k)
    (RCone k).val.toRingHom (u₂Iso_inv_fMor k) (Polynomial.evalRingHom (R := A₂ k) 0)
    (fun α => ⟨Polynomial.C α, Polynomial.eval_C⟩)
    (by rw [ideal_map_m₀_polyA₂]; ext P
        rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; rfl)
  obtain ⟨e₁, he₁⟩ := subscheme_IF_chart_iso ⟨U₁Open k, isAffineOpen_U₁ k⟩ (u₁Iso k)
    (rConeToPolyA₁ k).toRingHom (u₁Iso_inv_fMor k) (Polynomial.evalRingHom (R := A₁ k) 0)
    (fun α => ⟨Polynomial.C α, Polynomial.eval_C⟩)
    (by rw [ideal_map_m₀_polyA₁]; ext Q
        rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; rfl)
  let W₂ : (IF k).subscheme.Opens := (IF k).subschemeι ⁻¹ᵁ U₂Open k
  let W₁ : (IF k).subscheme.Opens := (IF k).subschemeι ⁻¹ᵁ U₁Open k
  have hcov : W₂ ⊔ W₁ = ⊤ := by
    ext z; simp only [Opens.coe_top, Set.mem_univ, iff_true]
    exact mem_U₂_or_U₁ k ((IF k).subschemeι.base z)
  constructor
  · have _ : IsIntegral (Spec (CommRingCat.of (A₂ k))) := isIntegral_spec_of_isDomain _
    have _ : IsIntegral (Spec (CommRingCat.of (A₁ k))) := isIntegral_spec_of_isDomain _
    have _ : Nonempty W₂.toScheme := ⟨e₂.inv.base (⊥ : PrimeSpectrum _)⟩
    have _ : Nonempty W₁.toScheme := ⟨e₁.inv.base (⊥ : PrimeSpectrum _)⟩
    have _ : IsIntegral W₂.toScheme := isIntegral_of_isOpenImmersion e₂.hom
    have _ : IsIntegral W₁.toScheme := isIntegral_of_isOpenImmersion e₁.hom
    let η₁ : Spec (CommRingCat.of (A₁ k)) := (⊥ : PrimeSpectrum (A₁ k))
    let z₀ : (IF k).subscheme := W₁.ι.base (e₁.inv.base η₁)
    have hz₀_W₂ : z₀ ∈ W₂ := by
      change ((e₁.inv ≫ W₁.ι ≫ (IF k).subschemeι).base η₁) ∈ U₂Open k
      rw [he₁]; exact u₁_evalZero_bot_mem_U₂ k
    exact isIntegral_of_two_opens W₂ W₁ hcov ⟨z₀, hz₀_W₂, (e₁.inv.base η₁).2⟩
  · let 𝒰 := twoOpenCover W₂ W₁ hcov
    have _ : ∀ i : 𝒰.I₀, IsAffine (𝒰.X i) := fun ⟨b⟩ => by
      cases b
      · dsimp only [𝒰, twoOpenCover]; exact IsAffine.of_isIso e₁.hom
      · dsimp only [𝒰, twoOpenCover]; exact IsAffine.of_isIso e₂.hom
    refine HasRingHomProperty.of_source_openCover (P := @AlgebraicGeometry.Smooth.{u}) 𝒰 ?_
    rintro ⟨_ | _⟩; swap
    · dsimp only [𝒰, twoOpenCover]
      have heq : e₂.inv ≫ W₂.ι ≫ (IF k).subschemeι ≫ πX' k =
          Spec.map (CommRingCat.ofHom (algebraMap k (A₂ k))) := by
        rw [← Category.assoc W₂.ι, ← Category.assoc e₂.inv, he₂, πX',
          Category.assoc, Category.assoc, ← Category.assoc (U₂Open k).ι,
          ← Category.assoc (u₂Iso k).inv, u₂Iso_inv_fMor, πX, ← Spec.map_comp, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
        exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => Polynomial.eval_C))
      have _ : AlgebraicGeometry.Smooth (e₂.inv ≫ W₂.ι ≫ (IF k).subschemeι ≫ πX' k) := by
        rw [heq]; exact smooth_spec_quot_of_jacobian (g₂Poly k) (jacobian_g₂_eq_top k)
      have hcomp : AlgebraicGeometry.Smooth (e₂.hom ≫ e₂.inv ≫ W₂.ι ≫ (IF k).subschemeι ≫ πX' k) :=
        inferInstance
      rw [Iso.hom_inv_id_assoc] at hcomp
      have _ : IsAffine W₂.toScheme := IsAffine.of_isIso e₂.hom
      exact (HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.Smooth.{u}) (f := W₂.ι ≫ (IF k).subschemeι ≫ πX' k)).mp hcomp
    · dsimp only [𝒰, twoOpenCover]
      have heq : e₁.inv ≫ W₁.ι ≫ (IF k).subschemeι ≫ πX' k =
          Spec.map (CommRingCat.ofHom (algebraMap k (A₁ k))) := by
        rw [← Category.assoc W₁.ι, ← Category.assoc e₁.inv, he₁, πX',
          Category.assoc, Category.assoc, ← Category.assoc (U₁Open k).ι,
          ← Category.assoc (u₁Iso k).inv, u₁Iso_inv_fMor, πX, ← Spec.map_comp, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
        congr 2; ext c
        change Polynomial.eval 0 (rConeToPolyA₁ k (algebraMap k (RCone k) c)) = _
        rw [AlgHom.commutes]; exact Polynomial.eval_C
      have _ : AlgebraicGeometry.Smooth (e₁.inv ≫ W₁.ι ≫ (IF k).subschemeι ≫ πX' k) := by
        rw [heq]; exact smooth_spec_quot_of_jacobian (g₁Poly k) (jacobian_g₁_eq_top k)
      have hcomp : AlgebraicGeometry.Smooth (e₁.hom ≫ e₁.inv ≫ W₁.ι ≫ (IF k).subschemeι ≫ πX' k) :=
        inferInstance
      rw [Iso.hom_inv_id_assoc] at hcomp
      have _ : IsAffine W₁.toScheme := IsAffine.of_isIso e₁.hom
      exact (HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.Smooth.{u}) (f := W₁.ι ≫ (IF k).subschemeι ≫ πX' k)).mp hcomp

lemma isSNCDivisor_excLocus (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    IsSNCDivisor (πX' k) (excLocus (fMor k)) := by
  have ⟨hint, hsm⟩ := isIntegral_and_smooth_IF k
  have hprinc : ∀ x : X'Sch k, ∃ U : (X'Sch k).affineOpens, x ∈ U.1 ∧
      ∃ t : Γ(X'Sch k, U.1), t ∈ nonZeroDivisors Γ(X'Sch k, U.1) ∧
        (IF k).ideal U = Ideal.span {t} := fun x => by
    rcases mem_U₂_or_U₁ k x with hx2 | hx1
    · exact ⟨⟨U₂Open k, isAffineOpen_U₂ k⟩, hx2,
        IF_ideal_of_chart ⟨U₂Open k, isAffineOpen_U₂ k⟩ (u₂Iso k) (RCone k).val.toRingHom
          (u₂Iso_inv_fMor k) Polynomial.X Polynomial.X_ne_zero (ideal_map_m₀_polyA₂ k)⟩
    · exact ⟨⟨U₁Open k, isAffineOpen_U₁ k⟩, hx1,
        IF_ideal_of_chart ⟨U₁Open k, isAffineOpen_U₁ k⟩ (u₁Iso k) (rConeToPolyA₁ k).toRingHom
          (u₁Iso_inv_fMor k) Polynomial.X Polynomial.X_ne_zero (ideal_map_m₀_polyA₁ k)⟩
  refine ⟨1, fun _ => IF k, fun i j _ => Subsingleton.elim i j, ?_, fun _ => hint,
    fun x _ => hprinc x, fun J hJ => ?_⟩
  · rw [excLocus_fMor]; ext x; simp
  · have hJeq : J = {0} := by
      ext i; simp [Subsingleton.elim i 0, show (0 : Fin 1) ∈ J by
        obtain ⟨j, hj⟩ := hJ; rwa [Subsingleton.elim j 0] at hj]
    subst hJeq
    have hsup : ({(0 : Fin 1)} : Finset (Fin 1)).sup (fun _ => IF k) = IF k := Finset.sup_singleton
    refine ⟨hsup.symm ▸ hsm, fun l hnd hl x hx => ?_⟩
    have hleq : l = [0] := by
      rcases l with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · exact False.elim (by simpa using (hl 0).mpr (Finset.mem_singleton_self 0))
      · rw [Subsingleton.elim a 0]
      · rw [Subsingleton.elim a 0, Subsingleton.elim b 0] at hnd; simp at hnd
    subst hleq
    obtain ⟨U, hxU, t, ht_nzd, ht_id⟩ := hprinc x
    refine ⟨U, hxU, fun _ => t, fun _ _ => ht_id, ?_⟩
    rw [List.map_singleton, RingTheory.Sequence.isRegular_cons_iff]
    refine ⟨fun a b hab => sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp ht_nzd (a - b)
        (by rw [mul_sub, sub_eq_zero]; simpa [smul_eq_mul] using hab)), ?_⟩
    rw [RingTheory.Sequence.isRegular_iff]
    refine ⟨(RingTheory.Sequence.isWeaklyRegular_iff_Fin _ []).mpr fun i => Fin.elim0 i, fun hsub => ?_⟩
    have h1 : (Submodule.Quotient.mk (1 : Γ(X'Sch k, U.1)) : QuotSMulTop t Γ(X'Sch k, U.1)) = 0 := by
      have hmem : (Submodule.Quotient.mk (1 : Γ(X'Sch k, U.1)) : QuotSMulTop t Γ(X'Sch k, U.1)) ∈
          (Ideal.ofList ([] : List Γ(X'Sch k, U.1)) • ⊤ :
            Submodule Γ(X'Sch k, U.1) (QuotSMulTop t Γ(X'Sch k, U.1))) := by
        rw [← hsub]; trivial
      simpa using hmem
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp h1
    have htop : Ideal.span {t} = ⊤ := (Ideal.eq_top_iff_one _).mpr
      (Ideal.mem_span_singleton.mpr ⟨u, (by simpa [smul_eq_mul] using hu : t * u = 1).symm⟩)
    have hxsup : x ∈ (IF k).support := hx 0 (Finset.mem_singleton_self 0)
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, ht_id, htop] at hxsup
    have h1not := Set.mem_iInter.mp (Set.mem_iInter.mp hxsup 1) trivial
    exact h1not (by rw [RingedSpace.basicOpen_of_isUnit _ isUnit_one]; trivial)

lemma isLogResolution_fMor (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    IsLogResolution (πX' k) (πX k) (fMor k) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, rfl, inferInstance,
    isBirationalMorphism_fMor k, smooth_πX' k, isSNCDivisor_excLocus k⟩

/-! ### Section 4: Exceptional divisor `E`, Cartier divisor `L`, and `L ~_{ℚ, f} E` -/

lemma ring_ord_congr {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) (a : R) :
    Ring.ord S (e a) = Ring.ord R a := by
  unfold Ring.ord
  rw [Module.length_eq_height, Module.length_eq_height]
  have hmap : Ideal.span {e a} = Ideal.map e.toRingHom (Ideal.span {a}) := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  let qeq : (R ⧸ Ideal.span {a}) ≃+* (S ⧸ Ideal.span {e a}) :=
    Ideal.quotientEquiv (Ideal.span {a}) (Ideal.span {e a}) e hmap
  let oiso : Submodule R (R ⧸ Ideal.span {a}) ≃o Submodule S (S ⧸ Ideal.span {e a}) :=
    { toFun := fun N =>
        { carrier := qeq '' (N : Set (R ⧸ Ideal.span {a}))
          add_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            exact ⟨x + y, N.add_mem hx hy, map_add qeq x y⟩
          zero_mem' := ⟨0, N.zero_mem, map_zero qeq⟩
          smul_mem' := by
            rintro s _ ⟨x, hx, rfl⟩
            obtain ⟨r, rfl⟩ := e.surjective s
            refine ⟨r • x, N.smul_mem r hx, ?_⟩
            obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective x
            have hsm : r • Ideal.Quotient.mk (Ideal.span {a}) x₀ =
                Ideal.Quotient.mk _ (r * x₀) := rfl
            have hsmS : e r • qeq (Ideal.Quotient.mk _ x₀) =
                Ideal.Quotient.mk _ (e r) * qeq (Ideal.Quotient.mk _ x₀) := rfl
            rw [hsm, hsmS, show Ideal.Quotient.mk (Ideal.span {e a}) (e r) =
              qeq (Ideal.Quotient.mk _ r) from rfl, ← map_mul]; rfl }
      invFun := fun M =>
        { carrier := qeq ⁻¹' (M : Set (S ⧸ Ideal.span {e a}))
          add_mem' := fun {x y} hx hy => by
            show qeq (x + y) ∈ M; rw [map_add]; exact M.add_mem hx hy
          zero_mem' := by show qeq 0 ∈ M; rw [map_zero]; exact M.zero_mem
          smul_mem' := fun r {x} hx => by
            obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective x
            have h1 : qeq (r • Ideal.Quotient.mk (Ideal.span {a}) x₀) =
                e r • qeq (Ideal.Quotient.mk _ x₀) := by
              have ha1 : r • Ideal.Quotient.mk (Ideal.span {a}) x₀ =
                Ideal.Quotient.mk _ r * Ideal.Quotient.mk _ x₀ := rfl
              have ha2 : e r • qeq (Ideal.Quotient.mk _ x₀) =
                qeq (Ideal.Quotient.mk _ r) * qeq (Ideal.Quotient.mk _ x₀) := rfl
              rw [ha1, ha2, map_mul]
            show qeq (r • Ideal.Quotient.mk (Ideal.span {a}) x₀) ∈ M
            rw [h1]; exact M.smul_mem (e r) hx }
      left_inv := fun N => Submodule.ext fun x =>
        ⟨fun h => by rcases h with ⟨y, hy, hyx⟩; exact qeq.injective hyx ▸ hy,
         fun hx => ⟨x, hx, rfl⟩⟩
      right_inv := fun M => Submodule.ext fun y =>
        ⟨fun h => by rcases h with ⟨x, hx, hxy⟩; exact hxy ▸ hx,
         fun hy => ⟨qeq.symm y, by change qeq (qeq.symm y) ∈ M; rwa [qeq.apply_symm_apply],
           qeq.apply_symm_apply y⟩⟩
      map_rel_iff' := fun {N₁ N₂} =>
        ⟨fun h x hx => by
          rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
          exact qeq.injective hyx ▸ hy,
         fun h z hz => by rcases hz with ⟨x, hx, rfl⟩; exact ⟨x, h hx, rfl⟩⟩ }
  have htop : oiso ⊤ = ⊤ := Submodule.ext fun y =>
    ⟨fun _ => trivial, fun _ => ⟨qeq.symm y, trivial, qeq.apply_symm_apply y⟩⟩
  rw [← htop, Order.height_orderIso oiso]

lemma ring_ordFrac_congr {R S K L : Type u}
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [CommRing S] [IsDomain S] [IsNoetherianRing S] [Ring.KrullDimLE 1 S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra S L] [IsFractionRing S L]
    (e : R ≃+* S) (eK : K ≃+* L)
    (hcomm : ∀ r : R, eK (algebraMap R K r) = algebraMap S L (e r)) (x : K) :
    Ring.ordFrac S (eK x) = Ring.ordFrac R x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hbase : ∀ r : R, r ≠ 0 →
      Ring.ordFrac S (algebraMap S L (e r)) = Ring.ordFrac R (algebraMap R K r) :=
    fun r hr => by
      have her : e r ≠ 0 := (map_ne_zero_iff e e.injective).mpr hr
      have hr_nzd : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_ne_zero.mpr hr
      have her_nzd : e r ∈ nonZeroDivisors S := mem_nonZeroDivisors_iff_ne_zero.mpr her
      rw [Ring.ordFrac_eq_ord R hr, Ring.ordFrac_eq_ord S her]
      simp only [Ring.ordMonoidWithZeroHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
        if_pos hr_nzd, if_pos her_nzd, ring_ord_congr e r]
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) x
  have hb0 : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have ha0 : a ≠ 0 := fun h => hx0 (by simp [h])
  have hmul : IsLocalization.mk' K a b * algebraMap R K b.1 = algebraMap R K a :=
    IsLocalization.mk'_spec' K a b |> fun h => by rwa [mul_comm] at h
  have hmulL : eK (IsLocalization.mk' K a b) * algebraMap S L (e b.1) = algebraMap S L (e a) := by
    rw [← hcomm, ← hcomm, ← map_mul, hmul]
  have h1 := congr_arg (Ring.ordFrac R) hmul
  have h2 := congr_arg (Ring.ordFrac S) hmulL
  rw [map_mul] at h1 h2
  rw [hbase a ha0, hbase b.1 hb0] at h2
  have hbnz : Ring.ordFrac R (algebraMap R K b.1) ≠ 0 := by
    rw [Ring.ordFrac_eq_ord R hb0]
    simpa [Ring.ordMonoidWithZeroHom_eq_zero_iff] using Ring.ord_ne_top b.2
  exact mul_right_cancel₀ hbnz (h2.trans h1.symm)

lemma germToFunctionField_res {X : Scheme.{u}} [IsIntegral X]
    {U V : X.Opens} (i : V ⟶ U) (hU : Nonempty ↥U) (hV : Nonempty ↥V) (s : Γ(X, U)) :
    @Scheme.germToFunctionField X _ V hV (X.presheaf.map i.op s) =
      @Scheme.germToFunctionField X _ U hU s :=
  TopCat.Presheaf.germ_res_apply X.presheaf i (genericPoint X)
    (by by_contra h; obtain ⟨⟨x, hx⟩⟩ := hV; exact (genericPoint_spec X).def ▸ Set.mem_univ x |> fun hcl => (mem_closure_iff.mp hcl V V.isOpen hx).elim fun _ ⟨h1, h2⟩ => h ((Set.mem_singleton_iff.mp h2) ▸ h1)) s

lemma functionFieldPullback_germ {X' X : Scheme.{u}} [IsIntegral X'] [IsIntegral X]
    (f : X' ⟶ X) (hgen : f.base (genericPoint X') = genericPoint X)
    (U : X.Opens) (hU : Nonempty ↥U) (hU' : Nonempty ↥(f ⁻¹ᵁ U)) (s : Γ(X, U)) :
    functionFieldPullback f hgen (@Scheme.germToFunctionField X _ U hU s) =
      @Scheme.germToFunctionField X' _ (f ⁻¹ᵁ U) hU' (f.app U s) := by
  have hgU : genericPoint X ∈ U :=
    by by_contra h; obtain ⟨⟨x, hx⟩⟩ := hU; exact (mem_closure_iff.mp ((genericPoint_spec X).def.symm ▸ Set.mem_univ x) U U.isOpen hx).elim fun _ ⟨h1, h2⟩ => h ((Set.mem_singleton_iff.mp h2) ▸ h1)
  have hgU' : genericPoint X' ∈ f ⁻¹ᵁ U := by change f.base (genericPoint X') ∈ U; rwa [hgen]
  unfold functionFieldPullback Scheme.germToFunctionField
  have h1 : X.presheaf.germ U (genericPoint X) hgU ≫
      (X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom =
      X.presheaf.germ U (f.base (genericPoint X')) hgU' :=
    X.presheaf.germ_stalkSpecializes hgU (Inseparable.of_eq hgen).specializes
  have hstep : (X.presheaf.germ U (genericPoint X) hgU ≫
      (X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom) ≫
      f.stalkMap (genericPoint X') =
      f.app U ≫ X'.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X') hgU' := by
    rw [h1]; exact f.germ_stalkMap U (genericPoint X') hgU'
  exact congr_arg (fun m => m.hom s) hstep

lemma functionFieldPullback_comp {Z Y X : Scheme.{u}}
    [IsIntegral Z] [IsIntegral Y] [IsIntegral X]
    (g : Z ⟶ Y) (f : Y ⟶ X)
    (hg : g.base (genericPoint Z) = genericPoint Y)
    (hf : f.base (genericPoint Y) = genericPoint X) :
    functionFieldPullback (g ≫ f) (by simp [hg, hf]) =
      (functionFieldPullback g hg).comp (functionFieldPullback f hf) := by
  unfold functionFieldPullback
  rw [Scheme.Hom.stalkMap_comp, ← CommRingCat.hom_comp]
  refine congr_arg CommRingCat.Hom.hom (X.presheaf.stalk_hom_ext fun U hxU => ?_)
  have hfg : (g ≫ f).base (genericPoint Z) = genericPoint X := by simp [hg, hf]
  have s1 : X.presheaf.germ U (genericPoint X) hxU ≫
      (X.presheaf.stalkCongr (Inseparable.of_eq hfg.symm)).hom =
      X.presheaf.germ U ((g ≫ f).base (genericPoint Z)) (hfg.symm ▸ hxU) :=
    X.presheaf.germ_stalkSpecializes hxU (Inseparable.of_eq hfg).specializes
  have s2 : X.presheaf.germ U (genericPoint X) hxU ≫
      (X.presheaf.stalkCongr (Inseparable.of_eq hf.symm)).hom =
      X.presheaf.germ U (f.base (genericPoint Y)) (hf.symm ▸ hxU) :=
    X.presheaf.germ_stalkSpecializes hxU (Inseparable.of_eq hf).specializes
  have hyU : genericPoint Y ∈ f ⁻¹ᵁ U := by change f.base _ ∈ U; rwa [hf]
  have hgzU : g.base (genericPoint Z) ∈ f ⁻¹ᵁ U := by change (g ≫ f).base _ ∈ U; rwa [hfg]
  have s3 : Y.presheaf.germ (f ⁻¹ᵁ U) (genericPoint Y) hyU ≫
      (Y.presheaf.stalkCongr (Inseparable.of_eq hg.symm)).hom =
      Y.presheaf.germ (f ⁻¹ᵁ U) (g.base (genericPoint Z)) hgzU :=
    Y.presheaf.germ_stalkSpecializes hyU (Inseparable.of_eq hg).specializes
  have hgzU' : genericPoint Z ∈ (g ≫ f) ⁻¹ᵁ U := by
    change (g ≫ f).base (genericPoint Z) ∈ U; rwa [hfg]
  have lhs : X.presheaf.germ U (genericPoint X) hxU ≫
      ((X.presheaf.stalkCongr (Inseparable.of_eq hfg.symm)).hom ≫
        (g ≫ f).stalkMap (genericPoint Z)) =
      (g ≫ f).app U ≫ Z.presheaf.germ ((g ≫ f) ⁻¹ᵁ U) (genericPoint Z) hgzU' := by
    rw [← Category.assoc, s1]; exact (g ≫ f).germ_stalkMap U (genericPoint Z) hgzU'
  have rhs : X.presheaf.germ U (genericPoint X) hxU ≫
      ((X.presheaf.stalkCongr (Inseparable.of_eq hf.symm)).hom ≫
        (f.stalkMap (genericPoint Y) ≫
          ((Y.presheaf.stalkCongr (Inseparable.of_eq hg.symm)).hom ≫
            g.stalkMap (genericPoint Z)))) =
      (g ≫ f).app U ≫ Z.presheaf.germ ((g ≫ f) ⁻¹ᵁ U) (genericPoint Z) hgzU' := by
    rw [← Category.assoc, s2, ← Category.assoc, f.germ_stalkMap U (genericPoint Y) hyU,
      Category.assoc, ← Category.assoc (Y.presheaf.germ _ _ _), s3,
      g.germ_stalkMap (f ⁻¹ᵁ U) (genericPoint Z) hgzU, ← Category.assoc]; rfl
  simp only [← Scheme.Hom.stalkMap_comp, Category.assoc] at lhs rhs ⊢
  exact lhs.trans rhs.symm

lemma functionFieldPullback_bijective_of_isOpenImmersion {Y X : Scheme.{u}}
    [IsIntegral Y] [IsIntegral X] (j : Y ⟶ X) [IsOpenImmersion j]
    (hgen : j.base (genericPoint Y) = genericPoint X) :
    Function.Bijective (functionFieldPullback j hgen) := by
  unfold functionFieldPullback
  have _ : IsIso ((X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫
      j.stalkMap (genericPoint Y)) := IsIso.comp_isIso
  exact (asIso ((X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫
    j.stalkMap (genericPoint Y))).commRingCatIsoToRingEquiv.bijective

noncomputable def ffOpenEquiv {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (j : Y ⟶ X) [IsOpenImmersion j] : X.functionField ≃+* Y.functionField :=
  RingEquiv.ofBijective (functionFieldPullback j (openImmersion_genericPoint j))
    (functionFieldPullback_bijective_of_isOpenImmersion j (openImmersion_genericPoint j))

lemma ord_pullback_isOpenImmersion {Y X : Scheme.{u}}
    [IsIntegral Y] [IsIntegral X] [IsLocallyNoetherian Y] [IsLocallyNoetherian X]
    (j : Y ⟶ X) [IsOpenImmersion j]
    (hgen : j.base (genericPoint Y) = genericPoint X)
    (φ : X.functionField) (y : Y) :
    Scheme.ord (functionFieldPullback j hgen φ) y = Scheme.ord φ (j.base y) := by
  have hcoh : Order.coheight (j.base y) = Order.coheight y := coheight_eq_of_isOpenImmersion j
  by_cases hy : Order.coheight y = 1
  · have hjy : Order.coheight (j.base y) = 1 := hcoh.trans hy
    rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hy,
      Scheme.ord_eq_ordHom_of_coheight_eq_one hjy]
    congr 2
    have _ : Ring.KrullDimLE 1 (Y.presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
    have _ : Ring.KrullDimLE 1 (X.presheaf.stalk (j.base y)) := krullDimLE_of_coheight_le hjy.le
    let eStalk : X.presheaf.stalk (j.base y) ≃+* Y.presheaf.stalk y :=
      (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv
    let eFF : X.functionField ≃+* Y.functionField :=
      RingEquiv.ofBijective (functionFieldPullback j hgen)
        (functionFieldPullback_bijective_of_isOpenImmersion j hgen)
    refine ring_ordFrac_congr eStalk eFF (fun r => ?_) φ
    obtain ⟨U, hxyU, s, rfl⟩ := X.presheaf.exists_germ_eq (x := j.base y) r
    have hU : Nonempty ↥U := ⟨⟨j.base y, hxyU⟩⟩
    have hU' : Nonempty ↥(j ⁻¹ᵁ U) := ⟨⟨y, hxyU⟩⟩
    change functionFieldPullback j hgen
        (algebraMap (X.presheaf.stalk (j.base y)) X.functionField (X.presheaf.germ U _ hxyU s)) =
      algebraMap (Y.presheaf.stalk y) Y.functionField
        (j.stalkMap y (X.presheaf.germ U _ hxyU s))
    rw [@Scheme.algebraMap_germ_eq_germToFunctionField X _ U hU _ hxyU,
      Scheme.Hom.germ_stalkMap_apply,
      @Scheme.algebraMap_germ_eq_germToFunctionField Y _ (j ⁻¹ᵁ U) hU' _ hxyU]
    exact functionFieldPullback_germ j hgen U hU hU' s
  · have hjy : Order.coheight (j.base y) ≠ 1 := by rwa [hcoh]
    rw [Scheme.ord_eq_zero_of_coheight_neq_one hy, Scheme.ord_eq_zero_of_coheight_neq_one hjy]

lemma residueDegree_eq_one_of_isOpenImmersion {Y X : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (y : Y) :
    j.residueDegree y = 1 := by
  unfold Scheme.Hom.residueDegree
  have _ : IsIso (j.residueFieldMap y) := inferInstance
  let f : X.residueField (j.base y) →+* Y.residueField y := (j.residueFieldMap y).hom
  let _ : Algebra (X.residueField (j.base y)) (Y.residueField y) := f.toAlgebra
  have hbij : Function.Bijective f :=
    (asIso (j.residueFieldMap y)).commRingCatIsoToRingEquiv.bijective
  let e : X.residueField (j.base y) ≃ₗ[X.residueField (j.base y)] Y.residueField y :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun c a => by change f (c * a) = f c * f a; rw [map_mul]
      invFun := (Equiv.ofBijective f hbij).symm
      left_inv := (Equiv.ofBijective f hbij).left_inv
      right_inv := (Equiv.ofBijective f hbij).right_inv }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_self]

lemma ord_germ_nonneg {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (U : X.Opens) (hU : Nonempty ↥U) {s : Γ(X, U)} (hs : s ≠ 0) {x : X} (hx : x ∈ U) :
    0 ≤ Scheme.ord (@Scheme.germToFunctionField X _ U hU s) x := by
  by_cases hcoh : Order.coheight x = 1
  · have hne : @Scheme.germToFunctionField X _ U hU s ≠ 0 := fun h0 =>
      hs ((@Scheme.germToFunctionField_injective X _ U hU)
        (h0.trans (map_zero (@Scheme.germToFunctionField X _ U hU).hom).symm))
    rw [Scheme.le_ord_iff hcoh hne, ofAdd_zero]
    have _ : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hcoh.le
    change (1 : WithZero (Multiplicative ℤ)) ≤
      Ring.ordFrac (X.presheaf.stalk x) (@Scheme.germToFunctionField X _ U hU s)
    rw [← @Scheme.algebraMap_germ_eq_germToFunctionField X _ U hU x hx]
    refine Ring.ordFrac_ge_one_of_ne_zero (R := X.presheaf.stalk x) fun hg0 => hne ?_
    rw [← @Scheme.algebraMap_germ_eq_germToFunctionField X _ U hU x hx, hg0, map_zero]
  · simp [hcoh]

lemma cartierOrd_eq_of_mem {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (L : CartierDivisor X) {x : X} (i : L.I) (hx : x ∈ L.U i) :
    cartierOrd L x = Scheme.ord (L.g i).val x := by
  unfold cartierOrd
  set j := Classical.choose (L.covers x)
  have hxj : x ∈ L.U j := Classical.choose_spec (L.covers x)
  have hne : Nonempty ↥(L.U j ⊓ L.U i) := ⟨⟨x, hxj, hx⟩⟩
  obtain ⟨u, hu⟩ := L.compat j i hne
  have hunz : @Scheme.germToFunctionField X _ (L.U j ⊓ L.U i) hne u.val ≠ 0 := fun h0 =>
    u.ne_zero ((@Scheme.germToFunctionField_injective X _ (L.U j ⊓ L.U i) hne)
      (h0.trans (map_zero (@Scheme.germToFunctionField X _ (L.U j ⊓ L.U i) hne).hom).symm))
  rw [hu, Scheme.ord_mul hunz (L.g i).ne_zero,
    @Scheme.ord_of_isUnit X _ _ (L.U j ⊓ L.U i) hne u.val u.isUnit x ⟨hxj, hx⟩, zero_add]

lemma specTopNE (A : Type u) [CommRing A] [IsDomain A] :
    Nonempty ↥(⊤ : (Spec (CommRingCat.of A)).Opens) :=
  ⟨⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A), trivial⟩⟩

def specPt {A : Type u} [CommRing A] (p : PrimeSpectrum A) : Spec (CommRingCat.of A) := p

lemma specIrr (A : Type u) [CommRing A] [IsDomain A] :
    IrreducibleSpace (Spec (CommRingCat.of A)) := by
  have _ : IsIntegral (Spec (CommRingCat.of A)) := isIntegral_spec_of_isDomain A
  exact inferInstance

noncomputable def specToFF (A : Type u) [CommRing A] [IsDomain A] :
    A →+* (Spec (CommRingCat.of A)).functionField :=
  (@Scheme.germToFunctionField (Spec (CommRingCat.of A))
    (specIrr A) ⊤ (specTopNE A)).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

lemma specToFF_injective (A : Type u) [CommRing A] [IsDomain A] :
    Function.Injective (specToFF A) := fun a₁ a₂ h => by
  have h2 := @Scheme.germToFunctionField_injective (Spec (CommRingCat.of A))
    (isIntegral_spec_of_isDomain A) ⊤ (specTopNE A) _ _ h
  have h3 := congr_arg (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom h2
  change ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom) a₁ =
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom) a₂ at h3
  rw [Iso.inv_hom_id] at h3; exact h3

lemma specToFF_naturality {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    (φ : A →+* B) (hgen : (Spec.map (CommRingCat.ofHom φ)).base
      (genericPoint (Spec (CommRingCat.of B))) = genericPoint (Spec (CommRingCat.of A)))
    (a : A) :
    @functionFieldPullback _ _ (isIntegral_spec_of_isDomain B) (isIntegral_spec_of_isDomain A)
      (Spec.map (CommRingCat.ofHom φ)) hgen (specToFF A a) = specToFF B (φ a) := by
  have h1 := @functionFieldPullback_germ _ _
    (isIntegral_spec_of_isDomain B) (isIntegral_spec_of_isDomain A)
    (Spec.map (CommRingCat.ofHom φ)) hgen ⊤ (specTopNE A) (specTopNE B)
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
  refine h1.trans ?_
  have hnat := congr_arg (fun m => m a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))
  exact congr_arg (@Scheme.germToFunctionField (Spec (CommRingCat.of B))
    (specIrr B) ⊤ (specTopNE B)) hnat.symm

lemma ord_spec_eq_addVal {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (p : PrimeSpectrum A)
    (hp : Order.coheight (specPt p) = 1)
    [IsDiscreteValuationRing (Localization.AtPrime p.asIdeal)]
    {a : A} (ha : a ≠ 0) :
    have : IsIntegral (Spec (CommRingCat.of A)) := isIntegral_spec_of_isDomain A
    Scheme.ord (specToFF A a) (p : Spec (CommRingCat.of A)) =
      (((IsDiscreteValuationRing.addVal (Localization.AtPrime p.asIdeal)
        (algebraMap A (Localization.AtPrime p.asIdeal) a)).untopD 0 : ℕ) : ℤ) := by
  have : IsIntegral (Spec (CommRingCat.of A)) := isIntegral_spec_of_isDomain A
  have haFF : specToFF A a ≠ 0 := fun h0 =>
    ha (specToFF_injective A (h0.trans (specToFF A).map_zero.symm))
  have haLoc : algebraMap A (Localization.AtPrime p.asIdeal) a ≠ 0 := fun h0 =>
    ha (IsLocalization.injective (Localization.AtPrime p.asIdeal)
      p.asIdeal.primeCompl_le_nonZeroDivisors (h0.trans (map_zero (algebraMap A _)).symm))
  let X : Scheme.{u} := Spec (CommRingCat.of A)
  have _ : IsIntegral X := isIntegral_spec_of_isDomain A
  have hpX : @Order.coheight X _ (specPt p) = 1 := hp
  change @Scheme.ord X _ _ (specToFF A a) (specPt p) = _
  rw [Scheme.ord_eq_iff hpX haFF]
  have _ : Ring.KrullDimLE 1 (X.presheaf.stalk (specPt p)) := krullDimLE_of_coheight_le hpX.le
  have _ : Ring.KrullDimLE 1 (Localization.AtPrime p.asIdeal) := inferInstance
  have _ : IsLocalization.AtPrime
      ((Spec.structureSheaf A).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk A p
  let eAlg := IsLocalization.algEquiv p.asIdeal.primeCompl
    (Localization.AtPrime p.asIdeal) ((Spec.structureSheaf A).presheaf.stalk p)
  let eStalk : Localization.AtPrime p.asIdeal ≃+* X.presheaf.stalk (specPt p) := eAlg.toRingEquiv
  have hgerm : ∀ r : A,
      eStalk (algebraMap A (Localization.AtPrime p.asIdeal) r) =
        X.presheaf.germ (⊤ : X.Opens) (specPt p) trivial
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r) := fun r =>
    (eAlg.commutes r).trans
      (congr_arg (fun m => m r) (StructureSheaf.algebraMap_germ (R := A) ⊤ p trivial)).symm
  let _ : Algebra (X.presheaf.stalk (specPt p)) X.functionField :=
    @stalkFunctionFieldAlgebra X (specIrr A) (specPt p)
  have _ : IsFractionRing (X.presheaf.stalk (specPt p)) X.functionField := inferInstance
  have halg : ∀ r : A,
      algebraMap (X.presheaf.stalk (specPt p)) X.functionField
        (eStalk (algebraMap A (Localization.AtPrime p.asIdeal) r)) = specToFF A r := fun r => by
    rw [hgerm]
    exact @Scheme.algebraMap_germ_eq_germToFunctionField X (specIrr A) ⊤ (specTopNE A)
      (specPt p) trivial ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r)
  have hloc_stalk : ∀ z : Localization.AtPrime p.asIdeal, z ≠ 0 →
      algebraMap (X.presheaf.stalk (specPt p)) X.functionField (eStalk z) ≠ 0 := fun z hz =>
    (map_ne_zero_iff _ (IsFractionRing.injective (X.presheaf.stalk (specPt p))
      X.functionField)).mpr ((map_ne_zero_iff eStalk eStalk.injective).mpr hz)
  let _ : Algebra (Localization.AtPrime p.asIdeal) X.functionField :=
    ((algebraMap (X.presheaf.stalk (specPt p)) X.functionField).comp eStalk.toRingHom).toAlgebra
  have _ : IsFractionRing (Localization.AtPrime p.asIdeal) X.functionField :=
    ⟨fun z => isUnit_iff_ne_zero.mpr (hloc_stalk z.1 (mem_nonZeroDivisors_iff_ne_zero.mp z.2)),
     fun w => by
       obtain ⟨u, v, rfl⟩ :=
         IsLocalization.exists_mk'_eq (nonZeroDivisors (X.presheaf.stalk (specPt p))) w
       have hv : eStalk.symm v.1 ∈ nonZeroDivisors (Localization.AtPrime p.asIdeal) :=
         mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 =>
           mem_nonZeroDivisors_iff_ne_zero.mp v.2
             (by rw [← eStalk.apply_symm_apply v.1, h0, map_zero])
       refine ⟨⟨eStalk.symm u, ⟨eStalk.symm v.1, hv⟩⟩, ?_⟩
       change IsLocalization.mk' X.functionField u v *
         algebraMap (X.presheaf.stalk (specPt p)) X.functionField (eStalk (eStalk.symm v.1)) =
         algebraMap (X.presheaf.stalk (specPt p)) X.functionField (eStalk (eStalk.symm u))
       rw [eStalk.apply_symm_apply, eStalk.apply_symm_apply, mul_comm, IsLocalization.mk'_spec'],
     fun h => ⟨1, by
       rw [Submonoid.coe_one, one_mul, one_mul]
       exact eStalk.injective
         (IsFractionRing.injective (X.presheaf.stalk (specPt p)) X.functionField h)⟩⟩
  have hord := ring_ordFrac_congr (K := X.functionField) (L := X.functionField)
    eStalk (RingEquiv.refl X.functionField) (fun _ => rfl) (specToFF A a)
  change Ring.ordFrac (X.presheaf.stalk (specPt p))
    ((RingEquiv.refl X.functionField) (specToFF A a)) = _
  rw [hord, ← halg a]
  change Ring.ordFrac (Localization.AtPrime p.asIdeal)
    (algebraMap (Localization.AtPrime p.asIdeal) X.functionField
      (algebraMap A (Localization.AtPrime p.asIdeal) a)) = _
  rw [Ring.ordFrac_eq_ord (Localization.AtPrime p.asIdeal) haLoc]
  have ha_nzd := mem_nonZeroDivisors_iff_ne_zero.mpr haLoc
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top ha_nzd)
  have hadd : IsDiscreteValuationRing.addVal (Localization.AtPrime p.asIdeal)
      (algebraMap A (Localization.AtPrime p.asIdeal) a) = n :=
    (Ring.ord_eq_addVal _).symm.trans hn.symm
  exact (Ring.ordMonoidWithZeroHom_eq_coe _ ha_nzd hn.symm).trans (by rw [hadd]; rfl)

lemma prime_eq_of_le_of_coheight_one {A : Type u} [CommRing A] [IsDomain A]
    {p q : PrimeSpectrum A} (hp0 : p.asIdeal ≠ ⊥) (hle : p.asIdeal ≤ q.asIdeal)
    (hq : Order.coheight (specPt q) = 1) : p = q := by
  by_contra hne
  have hlt : p < q := lt_of_le_of_ne hle hne
  have hbp : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) < p :=
    lt_of_le_of_ne (fun _ h => (Ideal.mem_bot.mp h) ▸ p.asIdeal.zero_mem)
      fun hb => hp0 (congr_arg PrimeSpectrum.asIdeal hb.symm)
  have h1 : (1 : ℕ∞) < Order.height q := Order.one_lt_height_iff.mpr ⟨p, ⟨⊥, Ideal.isPrime_bot⟩, hbp, hlt⟩
  have h2 : (2 : ℕ∞) ≤ Order.height q := (ENat.add_one_le_iff ENat.one_ne_top).mpr h1
  let e : (PrimeSpectrum A)ᵒᵈ ≃o Spec (CommRingCat.of A) :=
    { toFun := OrderDual.ofDual, invFun := OrderDual.toDual,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_rel_iff' := fun {a b} =>
        (PrimeSpectrum.le_iff_specializes (OrderDual.ofDual b) (OrderDual.ofDual a)).symm }
  have hdual : Order.height q = Order.coheight (specPt q) := by
    have h1 := (Order.coheight_orderIso e (OrderDual.toDual q)).symm
    rw [Order.coheight_toDual] at h1; exact h1
  rw [hdual, hq] at h2
  exact absurd h2 (by norm_num)

lemma spec_prime_height_eq_coheight {A : Type u} [CommRing A] (q : PrimeSpectrum A) :
    q.asIdeal.height = Order.coheight (specPt q) := by
  let e : (PrimeSpectrum A)ᵒᵈ ≃o Spec (CommRingCat.of A) :=
    { toFun := OrderDual.ofDual, invFun := OrderDual.toDual,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_rel_iff' := fun {a b} =>
        (PrimeSpectrum.le_iff_specializes (OrderDual.ofDual b) (OrderDual.ofDual a)).symm }
  refine (PrimeSpectrum.height_eq_orderHeight q).trans ?_
  have h1 := (Order.coheight_orderIso e (OrderDual.toDual q)).symm
  rw [Order.coheight_toDual] at h1; exact h1

lemma spec_coheight_one_of_dvr {A : Type u} [CommRing A] [IsDomain A] (p : PrimeSpectrum A)
    [IsDiscreteValuationRing (Localization.AtPrime p.asIdeal)] :
    Order.coheight (specPt p) = 1 := by
  have hkr : ringKrullDim (Localization.AtPrime p.asIdeal) = 1 :=
    IsDiscreteValuationRing.ringKrullDim_eq_one (Localization.AtPrime p.asIdeal)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (Localization.AtPrime p.asIdeal),
    spec_prime_height_eq_coheight p] at hkr
  exact_mod_cast hkr

lemma spec_isUnit_res_basicOpen {A : Type u} [CommRing A] (f : A) :
    IsUnit ((Spec (CommRingCat.of A)).presheaf.map
      (homOfLE (le_top : PrimeSpectrum.basicOpen f ≤ ⊤)).op
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv f)) := by
  let s : Γ(Spec (CommRingCat.of A), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of A)).inv f
  have hbo : (Spec (CommRingCat.of A)).basicOpen s = PrimeSpectrum.basicOpen f :=
    @basicOpen_eq_of_affine (CommRingCat.of A) f
  have hU : IsUnit ((Spec (CommRingCat.of A)).presheaf.map
      (homOfLE ((Spec (CommRingCat.of A)).toRingedSpace.basicOpen_le s)).op s) :=
    (Spec (CommRingCat.of A)).toRingedSpace.isUnit_res_basicOpen s
  have hmap := hU.map ((Spec (CommRingCat.of A)).presheaf.map (eqToHom hbo.symm).op).hom
  have heq : ((Spec (CommRingCat.of A)).presheaf.map (eqToHom hbo.symm).op).hom
      ((Spec (CommRingCat.of A)).presheaf.map
        (homOfLE ((Spec (CommRingCat.of A)).toRingedSpace.basicOpen_le s)).op s) =
      (Spec (CommRingCat.of A)).presheaf.map
        (homOfLE (le_top : PrimeSpectrum.basicOpen f ≤ ⊤)).op s := by
    exact congr_arg (fun m => m s)
      (((Spec (CommRingCat.of A)).presheaf.map_comp
        (homOfLE ((Spec (CommRingCat.of A)).toRingedSpace.basicOpen_le s)).op
        (eqToHom hbo.symm).op).symm)
  exact heq ▸ hmap

lemma coheight_and_dvr_of_principal_prime {A : Type u}
    [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (ϖ : A) (hϖ0 : ϖ ≠ 0) (p : PrimeSpectrum A) (hp : p.asIdeal = Ideal.span {ϖ}) :
    Order.coheight (specPt p) = 1 ∧
      IsDiscreteValuationRing (Localization.AtPrime p.asIdeal) ∧
      Irreducible (algebraMap A (Localization.AtPrime p.asIdeal) ϖ) := by
  have _ : IsNoetherianRing (Localization.AtPrime p.asIdeal) :=
    IsLocalization.isNoetherianRing p.asIdeal.primeCompl _ inferInstance
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal) =
      Ideal.span {algebraMap A (Localization.AtPrime p.asIdeal) ϖ} := by
    refine (Localization.AtPrime.map_eq_maximalIdeal (I := p.asIdeal)).symm.trans ?_
    conv_lhs => arg 2; rw [hp]
    rw [Ideal.map_span, Set.image_singleton]
  have hϖLoc : algebraMap A (Localization.AtPrime p.asIdeal) ϖ ≠ 0 := fun h0 =>
    hϖ0 (IsLocalization.injective (Localization.AtPrime p.asIdeal)
      p.asIdeal.primeCompl_le_nonZeroDivisors (h0.trans (map_zero (algebraMap A _)).symm))
  obtain ⟨hdvr, hirr⟩ := dvr_of_principal_maximalIdeal _ hϖLoc hmax
  have hcoh : Order.coheight (specPt p) = 1 := @spec_coheight_one_of_dvr A _ _ p hdvr
  exact ⟨hcoh, hdvr, hirr⟩

lemma ord_spec_principal_prime {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (ϖ : A) (hϖ0 : ϖ ≠ 0) (p : PrimeSpectrum A) (hp : p.asIdeal = Ideal.span {ϖ})
    (q : PrimeSpectrum A) (hq : Order.coheight (specPt q) = 1) :
    have : IsIntegral (Spec (CommRingCat.of A)) := isIntegral_spec_of_isDomain A
    @Eq ℤ (Scheme.ord (specToFF A ϖ) (q : Spec (CommRingCat.of A))) (by classical exact if q = p then 1 else 0) := by
  classical
  have : IsIntegral (Spec (CommRingCat.of A)) := isIntegral_spec_of_isDomain A
  obtain ⟨hp_coh, hdvr, hirr⟩ := coheight_and_dvr_of_principal_prime ϖ hϖ0 p hp
  by_cases hqp : q = p
  · subst hqp; dsimp only; rw [if_pos rfl, ord_spec_eq_addVal q hp_coh hϖ0,
      IsDiscreteValuationRing.addVal_uniformizer hirr]; rfl
  · rw [if_neg hqp]
    have hnotmem : ϖ ∉ q.asIdeal := fun hmem => hqp (prime_eq_of_le_of_coheight_one
      (p := p) (fun hb => hϖ0 (Ideal.mem_bot.mp (by rw [← hb, hp]; exact Ideal.subset_span rfl)))
      (by rw [hp, Ideal.span_le, Set.singleton_subset_iff]; exact hmem) hq).symm
    let U : (Spec (CommRingCat.of A)).Opens := PrimeSpectrum.basicOpen ϖ
    have hqU : (q : Spec (CommRingCat.of A)) ∈ U := hnotmem
    have hneU : Nonempty ↥U := ⟨⟨q, hqU⟩⟩
    have hu : IsUnit ((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ϖ) : Γ(Spec (CommRingCat.of A), U)) :=
      spec_isUnit_res_basicOpen ϖ
    have hres : specToFF A ϖ = @Scheme.germToFunctionField (Spec (CommRingCat.of A)) _ U hneU
        ((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ϖ)) := by
      exact (@germToFunctionField_res (Spec (CommRingCat.of A)) (isIntegral_spec_of_isDomain A) ⊤ U (homOfLE le_top) (specTopNE A) hneU ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ϖ)).symm
    rw [hres]
    exact @Scheme.ord_of_isUnit _ _ _ U hneU _ hu (q : Spec (CommRingCat.of A)) hqU

/-! #### Chart immersions `j₂, j₁`, rational coordinates, `EDiv`, `LDiv`, and `L ~_{ℚ, f} E` -/

noncomputable def j₂Mor (k : Type u) [Field k] :
    Spec (CommRingCat.of (Polynomial (A₂ k))) ⟶ X'Sch k :=
  (u₂Iso k).inv ≫ (U₂Open k).ι

noncomputable def j₁Mor (k : Type u) [Field k] [CharZero k] :
    Spec (CommRingCat.of (Polynomial (A₁ k))) ⟶ X'Sch k :=
  (u₁Iso k).inv ≫ (U₁Open k).ι

instance instIsOpenImmersionJ₂ (k : Type u) [Field k] : IsOpenImmersion (j₂Mor k) := by
  unfold j₂Mor; infer_instance

instance instIsOpenImmersionJ₁ (k : Type u) [Field k] [CharZero k] :
    IsOpenImmersion (j₁Mor k) := by
  unfold j₁Mor; infer_instance

lemma j₂Mor_opensRange (k : Type u) [Field k] : (j₂Mor k).opensRange = U₂Open k :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (U₂Open k).opensRange_ι

lemma j₁Mor_opensRange (k : Type u) [Field k] [CharZero k] :
    (j₁Mor k).opensRange = U₁Open k :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (U₁Open k).opensRange_ι

noncomputable def toFF₂ (k : Type u) [Field k] [CharZero k] :
    Polynomial (A₂ k) →+* (X'Sch k).functionField :=
  have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₂ k)))) :=
    isIntegral_spec_of_isDomain (Polynomial (A₂ k))
  (ffOpenEquiv (j₂Mor k)).symm.toRingHom.comp (specToFF (Polynomial (A₂ k)))

noncomputable def toFF₁ (k : Type u) [Field k] [CharZero k] :
    Polynomial (A₁ k) →+* (X'Sch k).functionField :=
  have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₁ k)))) :=
    isIntegral_spec_of_isDomain (Polynomial (A₁ k))
  (ffOpenEquiv (j₁Mor k)).symm.toRingHom.comp (specToFF (Polynomial (A₁ k)))

lemma toFF₂_injective (k : Type u) [Field k] [CharZero k] : Function.Injective (toFF₂ k) := by
  have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₂ k)))) :=
    isIntegral_spec_of_isDomain (Polynomial (A₂ k))
  exact (ffOpenEquiv (j₂Mor k)).symm.injective.comp (specToFF_injective (Polynomial (A₂ k)))

lemma toFF₁_injective (k : Type u) [Field k] [CharZero k] : Function.Injective (toFF₁ k) := by
  have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₁ k)))) :=
    isIntegral_spec_of_isDomain (Polynomial (A₁ k))
  exact (ffOpenEquiv (j₁Mor k)).symm.injective.comp (specToFF_injective (Polynomial (A₁ k)))

lemma ffPullback_specToFF_eq_toFF₂ (k : Type u) [Field k] [CharZero k] (r : RCone k) :
    functionFieldPullback (fMor k) (hgen_fMor k) (specToFF (RCone k) r) = toFF₂ k r.1 := by
  have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₂ k)))) :=
    isIntegral_spec_of_isDomain (Polynomial (A₂ k))
  apply (ffOpenEquiv (j₂Mor k)).injective
  rw [show toFF₂ k r.1 = (ffOpenEquiv (j₂Mor k)).symm (specToFF _ r.1) from rfl, RingEquiv.apply_symm_apply]
  change functionFieldPullback (j₂Mor k) (openImmersion_genericPoint (j₂Mor k))
    (functionFieldPullback (fMor k) (hgen_fMor k) (specToFF (RCone k) r)) = _
  rw [← RingHom.comp_apply, ← functionFieldPullback_comp]
  have hfac : j₂Mor k ≫ fMor k = Spec.map (CommRingCat.ofHom (rConeι k)) := u₂Iso_inv_fMor k
  have hcomp : ∀ (g₁ g₂ : Spec (CommRingCat.of (Polynomial (A₂ k))) ⟶ XSch k)
      (he : g₁ = g₂) (h₁ : g₁.base (genericPoint _) = genericPoint _)
      (h₂ : g₂.base (genericPoint _) = genericPoint _) (z : (XSch k).functionField),
      functionFieldPullback g₁ h₁ z = functionFieldPullback g₂ h₂ z := by
    rintro g₁ _ rfl h₁ h₂ z; rfl
  rw [hcomp _ _ hfac _ (by rw [← hfac]; exact (congr_arg (fMor k).base (openImmersion_genericPoint _)).trans (hgen_fMor k))]
  exact specToFF_naturality (rConeι k) _ r

lemma ffPullback_specToFF_eq_toFF₁ (k : Type u) [Field k] [CharZero k] (r : RCone k) :
    functionFieldPullback (fMor k) (hgen_fMor k) (specToFF (RCone k) r) =
      toFF₁ k (rConeToPolyA₁ k r) := by
  have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₁ k)))) :=
    isIntegral_spec_of_isDomain (Polynomial (A₁ k))
  apply (ffOpenEquiv (j₁Mor k)).injective
  rw [show toFF₁ k (rConeToPolyA₁ k r) = (ffOpenEquiv (j₁Mor k)).symm (specToFF _ (rConeToPolyA₁ k r)) from rfl, RingEquiv.apply_symm_apply]
  change functionFieldPullback (j₁Mor k) (openImmersion_genericPoint (j₁Mor k))
    (functionFieldPullback (fMor k) (hgen_fMor k) (specToFF (RCone k) r)) = _
  rw [← RingHom.comp_apply, ← functionFieldPullback_comp]
  have hfac : j₁Mor k ≫ fMor k =
      Spec.map (CommRingCat.ofHom (rConeToPolyA₁ k).toRingHom) := u₁Iso_inv_fMor k
  have hcomp : ∀ (g₁ g₂ : Spec (CommRingCat.of (Polynomial (A₁ k))) ⟶ XSch k)
      (he : g₁ = g₂) (h₁ : g₁.base (genericPoint _) = genericPoint _)
      (h₂ : g₂.base (genericPoint _) = genericPoint _) (z : (XSch k).functionField),
      functionFieldPullback g₁ h₁ z = functionFieldPullback g₂ h₂ z := by
    rintro g₁ _ rfl h₁ h₂ z; rfl
  rw [hcomp _ _ hfac _ (by rw [← hfac]; exact (congr_arg (fMor k).base (openImmersion_genericPoint _)).trans (hgen_fMor k))]
  exact specToFF_naturality (rConeToPolyA₁ k).toRingHom _ r

lemma toFF₂_eq_toFF₁_of_RCone (k : Type u) [Field k] [CharZero k] (r : RCone k) :
    toFF₂ k r.1 = toFF₁ k (rConeToPolyA₁ k r) :=
  (ffPullback_specToFF_eq_toFF₂ k r).symm.trans (ffPullback_specToFF_eq_toFF₁ k r)

noncomputable def xFF (k : Type u) [Field k] [CharZero k] : (X'Sch k).functionField :=
  toFF₂ k (Polynomial.C (xA₂ k))

noncomputable def yFF (k : Type u) [Field k] [CharZero k] : (X'Sch k).functionField :=
  toFF₂ k (Polynomial.C (yA₂ k))

noncomputable def zFF (k : Type u) [Field k] [CharZero k] : (X'Sch k).functionField :=
  toFF₂ k Polynomial.X

noncomputable def uFF (k : Type u) [Field k] [CharZero k] : (X'Sch k).functionField :=
  toFF₁ k (Polynomial.C (uA₁ k))

noncomputable def wFF (k : Type u) [Field k] [CharZero k] : (X'Sch k).functionField :=
  toFF₁ k (Polynomial.C (wA₁ k))

noncomputable def y₁FF (k : Type u) [Field k] [CharZero k] : (X'Sch k).functionField :=
  toFF₁ k Polynomial.X

lemma xFF_ne_zero (k : Type u) [Field k] [CharZero k] : xFF k ≠ 0 := fun h =>
  xA₂_ne_zero k (Polynomial.C_injective (by rw [map_zero]; exact toFF₂_injective k (h.trans (map_zero (toFF₂ k)).symm)))

lemma yFF_ne_zero (k : Type u) [Field k] [CharZero k] : yFF k ≠ 0 := fun h =>
  yA₂_ne_zero k (Polynomial.C_injective (by rw [map_zero]; exact toFF₂_injective k (h.trans (map_zero (toFF₂ k)).symm)))

lemma zFF_ne_zero (k : Type u) [Field k] [CharZero k] : zFF k ≠ 0 := fun h =>
  Polynomial.X_ne_zero (toFF₂_injective k (h.trans (map_zero (toFF₂ k)).symm))

lemma uFF_ne_zero (k : Type u) [Field k] [CharZero k] : uFF k ≠ 0 := fun h =>
  uA₁_ne_zero k (Polynomial.C_injective (by rw [map_zero]; exact toFF₁_injective k (h.trans (map_zero (toFF₁ k)).symm)))

lemma wFF_ne_zero (k : Type u) [Field k] [CharZero k] : wFF k ≠ 0 := fun h =>
  wA₁_ne_zero k (Polynomial.C_injective (by rw [map_zero]; exact toFF₁_injective k (h.trans (map_zero (toFF₁ k)).symm)))

lemma y₁FF_ne_zero (k : Type u) [Field k] [CharZero k] : y₁FF k ≠ 0 := fun h =>
  Polynomial.X_ne_zero (toFF₁_injective k (h.trans (map_zero (toFF₁ k)).symm))

lemma x2m1_ne_zero (k : Type u) [Field k] [CharZero k] : xA₂ k ^ 2 - 1 ≠ 0 := fun h =>
  yA₂_ne_zero k (eq_zero_of_pow_eq_zero (by rw [yA₂_sq]; linear_combination xA₂ k * h))

lemma x2m1FF_ne_zero (k : Type u) [Field k] [CharZero k] : xFF k ^ 2 - 1 ≠ 0 := by
  have heq : xFF k ^ 2 - 1 = toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1)) := by
    simp [xFF, map_sub, map_pow]
  rw [heq]
  exact fun h => x2m1_ne_zero k (Polynomial.C_injective (by rw [map_zero]; exact toFF₂_injective k (h.trans (map_zero (toFF₂ k)).symm)))

lemma yFF_sq (k : Type u) [Field k] [CharZero k] :
    yFF k ^ 2 = xFF k * (xFF k ^ 2 - 1) := by
  have h := congr_arg (fun a => toFF₂ k (Polynomial.C a)) (yA₂_sq k)
  simp only [map_sub, map_pow] at h
  change yFF k ^ 2 = xFF k ^ 3 - xFF k at h
  linear_combination h

lemma y₁FF_eq (k : Type u) [Field k] [CharZero k] : y₁FF k = yFF k * zFF k := by
  have h := toFF₂_eq_toFF₁_of_RCone k (y₀R k)
  rw [rConeToPolyA₁_y₀] at h
  change toFF₂ k (Polynomial.C (yA₂ k) * Polynomial.X) = y₁FF k at h
  rw [map_mul] at h; exact h.symm

lemma zFF_eq (k : Type u) [Field k] [CharZero k] : zFF k = wFF k * y₁FF k := by
  have h := toFF₂_eq_toFF₁_of_RCone k (z₀R k)
  rw [rConeToPolyA₁_z₀, map_mul] at h; exact h

lemma xzFF_eq (k : Type u) [Field k] [CharZero k] :
    xFF k * zFF k = uFF k * y₁FF k := by
  have h := toFF₂_eq_toFF₁_of_RCone k (x₀R k)
  rw [rConeToPolyA₁_x₀] at h
  change toFF₂ k (Polynomial.C (xA₂ k) * Polynomial.X) = _ at h
  rw [map_mul, map_mul] at h; exact h

lemma wFF_rel (k : Type u) [Field k] [CharZero k] :
    wFF k * toFF₁ k (Polynomial.C (1 + uA₁ k * wA₁ k)) = uFF k ^ 3 := by
  have h := congr_arg (fun a => toFF₁ k (Polynomial.C a)) (wA₁_rel k)
  change toFF₁ k (Polynomial.C (wA₁ k * (1 + uA₁ k * wA₁ k))) = toFF₁ k (Polynomial.C (uA₁ k ^ 3)) at h
  rw [map_mul, map_mul, map_pow, map_pow] at h; exact h

lemma xFF_mul_uFF_sq (k : Type u) [Field k] [CharZero k] :
    xFF k * uFF k ^ 2 = toFF₁ k (Polynomial.C (1 + uA₁ k * wA₁ k)) := by
  apply mul_right_cancel₀ (y₁FF_ne_zero k)
  apply mul_right_cancel₀ (wFF_ne_zero k)
  calc xFF k * uFF k ^ 2 * y₁FF k * wFF k
      = (xFF k * (wFF k * y₁FF k)) * uFF k ^ 2 := by ring
    _ = (uFF k * y₁FF k) * uFF k ^ 2 := by rw [← zFF_eq, xzFF_eq]
    _ = uFF k ^ 3 * y₁FF k := by ring
    _ = toFF₁ k (Polynomial.C (1 + uA₁ k * wA₁ k)) * y₁FF k * wFF k := by
        rw [← wFF_rel]; ring

lemma g₂FF_eq (k : Type u) [Field k] [CharZero k] :
    y₁FF k * (uFF k)⁻¹ = zFF k * (xFF k ^ 2 - 1) := by
  have hu := uFF_ne_zero k
  have hy₁ := y₁FF_ne_zero k
  apply mul_right_cancel₀ hu
  rw [inv_mul_cancel_right₀ hu]
  apply mul_right_cancel₀ (xFF_ne_zero k)
  apply mul_right_cancel₀ hy₁
  calc y₁FF k * xFF k * y₁FF k
      = (yFF k * zFF k) * yFF k * (xFF k * zFF k) := by rw [y₁FF_eq]; ring
    _ = yFF k ^ 2 * zFF k * (uFF k * y₁FF k) := by rw [xzFF_eq]; ring
    _ = zFF k * (xFF k ^ 2 - 1) * uFF k * xFF k * y₁FF k := by rw [yFF_sq]; ring

lemma j₂Mor_preimage_U₁ (k : Type u) [Field k] [CharZero k] :
    j₂Mor k ⁻¹ᵁ U₁Open k = PrimeSpectrum.basicOpen (Polynomial.C (yA₂ k)) := by
  let t₁₂ : HomogeneousLocalization.Away (ℬCone k) (T₂ k) :=
    HomogeneousLocalization.Away.isLocalizationElem (T₂_mem k) (T₁_mem k)
  have ht₁₂ : awayT₂Equiv k t₁₂ = Polynomial.C (yA₂ k) :=
    IsLocalization.injective (LocXA₂ k)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
      ((algebraMap_awayT₂Equiv k t₁₂).trans (by
        rw [evAwayT₂_mk k 1 (T₁ k ^ 1) _ (y₀R k) (by rw [pow_one]; rfl), pow_one]
        change algebraMap _ _ (Polynomial.C (yA₂ k) * Polynomial.X) * _ = _
        rw [map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]))
  ext q
  change q ∈ Spec.map (CommRingCat.ofHom (awayT₂Equiv k).toRingHom) ⁻¹ᵁ
    (Proj.awayι (ℬCone k) (T₂ k) (T₂_mem k) one_pos ⁻¹ᵁ U₁Open k) ↔
    Polynomial.C (yA₂ k) ∉ q.asIdeal
  rw [U₁Open, Proj.awayι_preimage_basicOpen (ℬCone k) (T₂_mem k) one_pos (T₁_mem k) one_pos]
  change awayT₂Equiv k t₁₂ ∉ q.asIdeal ↔ Polynomial.C (yA₂ k) ∉ q.asIdeal
  rw [ht₁₂]

lemma prime_span_X (A : Type u) [CommRing A] [IsDomain A] :
    (Ideal.span ({Polynomial.X} : Set (Polynomial A))).IsPrime := by
  have hker : Ideal.span ({Polynomial.X} : Set (Polynomial A)) =
      RingHom.ker (Polynomial.evalRingHom (0 : A)) := by
    ext P; simp only [Ideal.mem_span_singleton, RingHom.mem_ker, Polynomial.coe_evalRingHom,
      Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  rw [hker]
  exact RingHom.ker_isPrime _

noncomputable def pZ₂ (k : Type u) [Field k] [CharZero k] :
    PrimeSpectrum (Polynomial (A₂ k)) :=
  ⟨Ideal.span {Polynomial.X}, prime_span_X (A₂ k)⟩

noncomputable def pY₁ (k : Type u) [Field k] [CharZero k] :
    PrimeSpectrum (Polynomial (A₁ k)) :=
  ⟨Ideal.span {Polynomial.X}, prime_span_X (A₁ k)⟩

noncomputable def ηF (k : Type u) [Field k] [CharZero k] : X'Sch k :=
  (j₂Mor k).base (pZ₂ k)

lemma coheight_openImm {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (y : Y) :
    Order.coheight (j.base y) = Order.coheight y :=
  coheight_eq_of_isOpenImmersion j

lemma coheight_ηF (k : Type u) [Field k] [CharZero k] : Order.coheight (ηF k) = 1 :=
  (coheight_openImm (j₂Mor k) (pZ₂ k)).trans
    (coheight_and_dvr_of_principal_prime (Polynomial.X : Polynomial (A₂ k))
      Polynomial.X_ne_zero (pZ₂ k) rfl).1

lemma fMor_ηF (k : Type u) [Field k] [CharZero k] :
    (fMor k).base (ηF k) = originPt k := by
  change ((j₂Mor k ≫ fMor k).base (pZ₂ k)) = originPt k
  rw [show j₂Mor k ≫ fMor k = _ from u₂Iso_inv_fMor k]
  apply PrimeSpectrum.ext
  refine ((m₀Ideal_isMaximal k).eq_of_le (((pZ₂ k).isPrime.comap _).ne_top) ?_).symm
  rw [m₀Ideal, Ideal.span_le]
  rintro _ (rfl | rfl | rfl)
  · exact Ideal.mul_mem_left _ (Polynomial.C (xA₂ k)) (Ideal.subset_span (Set.mem_singleton _))
  · exact Ideal.mul_mem_left _ (Polynomial.C (yA₂ k)) (Ideal.subset_span (Set.mem_singleton _))
  · exact Ideal.subset_span (Set.mem_singleton _)

lemma eq_pX_of_coheight_one {B : Type u} [CommRing B] [IsDomain B]
    (q : PrimeSpectrum (Polynomial B)) (hq : Order.coheight (specPt q) = 1)
    (hX : (Polynomial.X : Polynomial B) ∈ q.asIdeal)
    (pX : PrimeSpectrum (Polynomial B)) (hpX : pX.asIdeal = Ideal.span {Polynomial.X}) :
    q = pX :=
  (prime_eq_of_le_of_coheight_one (p := pX) (q := q)
    (fun hb => Polynomial.X_ne_zero (R := B)
      (Ideal.mem_bot.mp (hb ▸ hpX.symm ▸ Ideal.subset_span rfl)))
    (by rw [hpX, Ideal.span_le, Set.singleton_subset_iff]; exact hX)
    hq).symm

lemma chart_fiber_origin_eq {k : Type u} [Field k] [CharZero k]
    {B : Type u} [CommRing B] [IsDomain B]
    (j : Spec (CommRingCat.of (Polynomial B)) ⟶ X'Sch k) [IsOpenImmersion j]
    (φ : RCone k →+* Polynomial B) (hfac : j ≫ fMor k = Spec.map (CommRingCat.ofHom φ))
    (r₀ : RCone k) (hr₀ : r₀ ∈ ({x₀R k, y₀R k, z₀R k} : Set (RCone k)))
    (hφr : φ r₀ = Polynomial.X)
    (pX : PrimeSpectrum (Polynomial B)) (hpX : pX.asIdeal = Ideal.span {Polynomial.X})
    {x : X'Sch k} (hxU : x ∈ j.opensRange) (hcoh : Order.coheight x = 1)
    (hfx : (fMor k).base x = originPt k) :
    j.base (specPt pX) = x := by
  obtain ⟨q, hq⟩ := hxU
  have hqc : Order.coheight (specPt q) = 1 :=
    (coheight_openImm j q).symm.trans (hq.symm ▸ hcoh)
  have h1 : (Spec.map (CommRingCat.ofHom φ)).base q = originPt k := by
    rw [← hfac]; exact (show (fMor k).base (j.base q) = originPt k by rwa [hq])
  have h2 : φ r₀ ∈ (q : PrimeSpectrum (Polynomial B)).asIdeal := by
    change r₀ ∈ ((Spec.map (CommRingCat.ofHom φ)).base q).asIdeal
    rw [congr_arg PrimeSpectrum.asIdeal h1]; exact Ideal.subset_span hr₀
  rw [hφr] at h2
  have hqp : (q : PrimeSpectrum (Polynomial B)) = pX := eq_pX_of_coheight_one q hqc h2 pX hpX
  exact (congr_arg j.base hqp.symm).trans hq

lemma j₁Mor_pY₁_eq_ηF (k : Type u) [Field k] [CharZero k] :
    (j₁Mor k).base (pY₁ k) = ηF k := by
  have hpZ_pre : specPt (pZ₂ k) ∈ j₂Mor k ⁻¹ᵁ U₁Open k := by
    rw [j₂Mor_preimage_U₁]; intro hmem
    change Polynomial.C (yA₂ k) ∈ Ideal.span {Polynomial.X} at hmem
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_C_zero] at hmem
    exact yA₂_ne_zero k hmem
  have hηU₁ : ηF k ∈ (j₁Mor k).opensRange := by rw [j₁Mor_opensRange]; exact hpZ_pre
  exact chart_fiber_origin_eq (j₁Mor k) (rConeToPolyA₁ k).toRingHom (u₁Iso_inv_fMor k)
    (y₀R k) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (rConeToPolyA₁_y₀ k)
    (pY₁ k) rfl hηU₁ (coheight_ηF k) (fMor_ηF k)

noncomputable def EDiv (k : Type u) [Field k] [CharZero k] : QWeilDivisor (X'Sch k) :=
  Finsupp.single ⟨ηF k, coheight_ηF k⟩ (1 : ℚ)

lemma isEffectiveQDiv_EDiv (k : Type u) [Field k] [CharZero k] :
    IsEffectiveQDiv (EDiv k) := fun d => by
  classical
  simp only [EDiv, Finsupp.single_apply]
  split_ifs <;> norm_num

lemma isExceptionalQDiv_EDiv (k : Type u) [Field k] [CharZero k] :
    IsExceptionalQDiv (fMor k) (EDiv k) := fun d hd => by
  classical
  have hd' : d = ⟨ηF k, coheight_ηF k⟩ := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hd) (Finsupp.single_eq_of_ne hne)
  rw [hd']; change 2 ≤ Order.coheight ((fMor k).base (ηF k))
  rw [fMor_ηF]; exact two_le_coheight_originPt k

lemma floorQDiv_EDiv_ne_zero (k : Type u) [Field k] [CharZero k] :
    floorQDiv (EDiv k) ≠ 0 := fun h0 => by
  have h := Finsupp.ext_iff.mp h0 ⟨ηF k, coheight_ηF k⟩
  simp [floorQDiv, EDiv] at h

lemma ord_zFF_on_U₂ (k : Type u) [Field k] [CharZero k]
    (q : PrimeSpectrum (Polynomial (A₂ k)))
    (hd : Order.coheight ((j₂Mor k).base q) = 1) :
    (Scheme.ord (zFF k) ((j₂Mor k).base q) : ℚ) =
      EDiv k ⟨(j₂Mor k).base q, hd⟩ := by
  classical
  have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₂ k)))) :=
    isIntegral_spec_of_isDomain (Polynomial (A₂ k))
  have hq : Order.coheight (specPt q) = 1 :=
    (coheight_openImm (j₂Mor k) q).symm.trans hd
  rw [← ord_pullback_isOpenImmersion (j₂Mor k) (openImmersion_genericPoint (j₂Mor k)) (zFF k) q]
  have happ : functionFieldPullback (j₂Mor k) (openImmersion_genericPoint (j₂Mor k)) (zFF k) =
      specToFF (Polynomial (A₂ k)) Polynomial.X :=
    (ffOpenEquiv (j₂Mor k)).apply_symm_apply _
  rw [happ, ord_spec_principal_prime Polynomial.X Polynomial.X_ne_zero (pZ₂ k) rfl q hq]
  have heq : (q = pZ₂ k) ↔ (⟨(j₂Mor k).base q, hd⟩ : PrimeDivisor (X'Sch k)) =
      ⟨ηF k, coheight_ηF k⟩ :=
    ⟨fun h => Subtype.ext (show (j₂Mor k).base q = ηF k by rw [h]; rfl),
     fun h => (j₂Mor k).isOpenEmbedding.injective
      (congr_arg (fun d : PrimeDivisor (X'Sch k) => d.1) h)⟩
  simp only [EDiv, Finsupp.single_apply, eq_comm (a := (⟨ηF k, coheight_ηF k⟩ : PrimeDivisor _))]
  by_cases h : q = pZ₂ k
  · rw [if_pos h, if_pos (heq.mp h)]; norm_num
  · rw [if_neg h, if_neg (mt heq.mpr h)]; norm_num

lemma ord_y₁FF_on_U₁ (k : Type u) [Field k] [CharZero k]
    (q : PrimeSpectrum (Polynomial (A₁ k)))
    (hd : Order.coheight ((j₁Mor k).base q) = 1) :
    (Scheme.ord (y₁FF k) ((j₁Mor k).base q) : ℚ) =
      EDiv k ⟨(j₁Mor k).base q, hd⟩ := by
  classical
  have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₁ k)))) :=
    isIntegral_spec_of_isDomain (Polynomial (A₁ k))
  have hq : Order.coheight (specPt q) = 1 :=
    (coheight_openImm (j₁Mor k) q).symm.trans hd
  rw [← ord_pullback_isOpenImmersion (j₁Mor k) (openImmersion_genericPoint (j₁Mor k)) (y₁FF k) q]
  have happ : functionFieldPullback (j₁Mor k) (openImmersion_genericPoint (j₁Mor k)) (y₁FF k) =
      specToFF (Polynomial (A₁ k)) Polynomial.X :=
    (ffOpenEquiv (j₁Mor k)).apply_symm_apply _
  rw [happ, ord_spec_principal_prime Polynomial.X Polynomial.X_ne_zero (pY₁ k) rfl q hq]
  have heq : (q = pY₁ k) ↔ (⟨(j₁Mor k).base q, hd⟩ : PrimeDivisor (X'Sch k)) =
      ⟨ηF k, coheight_ηF k⟩ :=
    ⟨fun h => Subtype.ext (show (j₁Mor k).base q = ηF k by rw [h, j₁Mor_pY₁_eq_ηF]),
     fun h => (j₁Mor k).isOpenEmbedding.injective
      ((congr_arg Subtype.val h).trans (j₁Mor_pY₁_eq_ηF k).symm)⟩
  simp only [EDiv, Finsupp.single_apply, eq_comm (a := (⟨ηF k, coheight_ηF k⟩ : PrimeDivisor _))]
  by_cases h : q = pY₁ k
  · rw [if_pos h, if_pos (heq.mp h)]; norm_num
  · rw [if_neg h, if_neg (mt heq.mpr h)]; norm_num

lemma appLE_congr_hom {X Y : Scheme.{u}} {g₁ g₂ : X ⟶ Y} (hg : g₁ = g₂)
    (U : Y.Opens) (V : X.Opens) (e₁ : V ≤ g₁ ⁻¹ᵁ U) (e₂ : V ≤ g₂ ⁻¹ᵁ U) :
    g₁.appLE U V e₁ = g₂.appLE U V e₂ := by
  subst hg; rfl

lemma residueFieldMap_bijective_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) : Function.Bijective (f.residueFieldMap x).hom :=
  (asIso (f.residueFieldMap x)).commRingCatIsoToRingEquiv.bijective

lemma unit_on_jMor_basicOpen {R : Type u} [CommRing R] [IsDomain R]
    {S : Scheme.{u}} [IsIntegral S]
    (j : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion j]
    (f a b : R) (hab : a * b = f ^ 2)
    (W : S.Opens) (hW : W = j ''ᵁ PrimeSpectrum.basicOpen f) (hne : Nonempty ↥W) :
    have : IsIntegral (Spec (CommRingCat.of R)) := isIntegral_spec_of_isDomain R
    ∃ u : (Γ(S, W))ˣ,
      @Scheme.germToFunctionField S _ W hne u.val =
        (ffOpenEquiv j).symm (specToFF R a) *
          ((ffOpenEquiv j).symm (specToFF R f))⁻¹ := by
  have : IsIntegral (Spec (CommRingCat.of R)) := isIntegral_spec_of_isDomain R
  let D : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen f
  have hpre : j ⁻¹ᵁ W = D := by
    ext q; rw [hW]; exact ⟨fun ⟨q', hq', he⟩ => j.isOpenEmbedding.injective he ▸ hq',
      fun hq => ⟨q, hq, rfl⟩⟩
  let eDW : D.toScheme ≅ W.toScheme :=
    IsOpenImmersion.isoOfRangeEq (D.ι ≫ j) W.ι (by
      rw [Scheme.Opens.range_ι, hW]; ext x
      exact ⟨fun ⟨q, hq⟩ => ⟨q.1, q.2, hq⟩, fun ⟨q, hq, hx⟩ => ⟨⟨q, hq⟩, hx⟩⟩)
  have hefac : eDW.hom ≫ W.ι = D.ι ≫ j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let resR : R →+* Γ(Spec (CommRingCat.of R), D) :=
    ((Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  have hfU : IsUnit (resR f) := by
    change IsUnit ((Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv f))
    exact spec_isUnit_res_basicOpen f
  obtain ⟨invF, hfinv⟩ := hfU.exists_right_inv
  let sD : Γ(Spec (CommRingCat.of R), D) := resR a * invF
  let tD : Γ(Spec (CommRingCat.of R), D) := resR b * invF
  have hst : sD * tD = 1 := by
    calc resR a * invF * (resR b * invF)
        = resR (a * b) * invF ^ 2 := by rw [map_mul]; ring
      _ = (resR f * invF) ^ 2 := by rw [hab, map_pow]; ring
      _ = 1 := by rw [hfinv, one_pow]
  let uD : (Γ(Spec (CommRingCat.of R), D))ˣ := ⟨sD, tD, hst, mul_comm sD tD ▸ hst⟩
  let ringEq : Γ(S, W) ≃+* Γ(Spec (CommRingCat.of R), D) :=
    (W.topIso.symm ≪≫ (Scheme.Γ.mapIso eDW.symm.op).symm ≪≫ D.topIso).commRingCatIsoToRingEquiv
  let uW : (Γ(S, W))ˣ := Units.map ringEq.symm.toRingHom.toMonoidHom uD
  refine ⟨uW, ?_⟩
  have hneD : Nonempty ↥D := by
    obtain ⟨⟨x, hx⟩⟩ := hne; rw [hW] at hx; obtain ⟨q, hq, _⟩ := hx; exact ⟨⟨q, hq⟩⟩
  have hf0 : f ≠ 0 := fun h0 => by
    obtain ⟨⟨q, hq⟩⟩ := hneD; exact hq (h0 ▸ q.asIdeal.zero_mem)
  have hfFF : (ffOpenEquiv j).symm (specToFF R f) ≠ 0 := fun h0 =>
    hf0 (specToFF_injective R (((ffOpenEquiv j).symm.injective (h0.trans (map_zero (ffOpenEquiv j).symm).symm)).trans (specToFF R).map_zero.symm))
  apply (ffOpenEquiv j).injective
  rw [map_mul, map_inv₀, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have hpull : ffOpenEquiv j (@Scheme.germToFunctionField S _ W hne uW.val) =
      @Scheme.germToFunctionField (Spec (CommRingCat.of R)) _ D hneD sD := by
    have hnePre : Nonempty ↥(j ⁻¹ᵁ W) := hpre ▸ hneD
    have h1 := functionFieldPullback_germ j (openImmersion_genericPoint j) W hne hnePre uW.val
    change ffOpenEquiv j _ = _ at h1
    rw [h1]
    have hres_eq : (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op
        (j.app W uW.val) = sD := by
      have hcomm : W.topIso.inv ≫ eDW.hom.appTop ≫ D.topIso.hom =
          j.app W ≫ (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op := by
        rw [← cancel_mono D.topIso.inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
        have hw : W.topIso.inv = W.ι.appLE W ⊤ (by simp) := by
          rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]; rfl
        have hd : D.topIso.inv = D.ι.appLE D ⊤ (by simp) := by
          rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]; rfl
        have he₁ : (⊤ : D.toScheme.Opens) ≤ eDW.hom ⁻¹ᵁ ⊤ := fun _ _ => trivial
        have hlhs : W.topIso.inv ≫ eDW.hom.appTop =
            (eDW.hom ≫ W.ι).appLE W ⊤ (fun x _ => (eDW.hom.base x).2) := by
          rw [hw]
          exact (congr_arg (W.ι.appLE W ⊤ _ ≫ ·) eDW.hom.app_eq_appLE).trans
            (Scheme.Hom.appLE_comp_appLE eDW.hom W.ι W ⊤ ⊤ _ he₁)
        have hrhs : j.app W ≫ (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op ≫
            D.topIso.inv = (D.ι ≫ j).appLE W ⊤ (fun x _ => by
              exact (hpre.symm ▸ x.2 : x.1 ∈ j ⁻¹ᵁ W)) := by
          rw [hd, Scheme.Hom.map_appLE, j.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
        rw [Category.assoc, hlhs, hrhs]
        exact appLE_congr_hom hefac W ⊤ _ _
      exact (congr_arg (fun m => m uW.val) hcomm.symm).trans (ringEq.apply_symm_apply sD)
    have hg := @germToFunctionField_res (Spec (CommRingCat.of R)) (isIntegral_spec_of_isDomain R)
      (j ⁻¹ᵁ W) D (eqToHom hpre.symm) hnePre hneD (j.app W uW.val)
    exact (hres_eq ▸ hg).symm
  rw [hpull]
  have hgerm_res : ∀ r : R,
      @Scheme.germToFunctionField (Spec (CommRingCat.of R)) (specIrr R) D hneD (resR r) =
        specToFF R r := fun r =>
    @germToFunctionField_res (Spec (CommRingCat.of R)) (isIntegral_spec_of_isDomain R)
      ⊤ D (homOfLE le_top) (specTopNE R) hneD ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
  have hfinvFF := congr_arg (@Scheme.germToFunctionField (Spec (CommRingCat.of R)) _ D hneD) hfinv
  rw [map_mul, map_one, hgerm_res] at hfinvFF
  have hsf : specToFF R f ≠ 0 := fun h0 =>
    hf0 (specToFF_injective R (h0.trans (map_zero (specToFF R)).symm))
  simp only [sD, map_mul, hgerm_res]
  rw [show @Scheme.germToFunctionField (Spec (CommRingCat.of R)) _ D hneD invF =
      (specToFF R f)⁻¹ from mul_left_cancel₀ hsf (by rw [hfinvFF, mul_inv_cancel₀ hsf])]

lemma unit_of_isUnit_on_U₂ (k : Type u) [Field k] [CharZero k]
    (f a b : Polynomial (A₂ k)) (hab : a * b = f ^ 2)
    (W : (X'Sch k).Opens) (hW : W = j₂Mor k ''ᵁ PrimeSpectrum.basicOpen f)
    (hne : Nonempty ↥W) :
    ∃ u : (Γ(X'Sch k, W))ˣ,
      @Scheme.germToFunctionField (X'Sch k) _ W hne u.val =
        toFF₂ k a * (toFF₂ k f)⁻¹ :=
  unit_on_jMor_basicOpen (j₂Mor k) f a b hab W hW hne

lemma ord_toFF₂_of_mem_basicOpen (k : Type u) [Field k] [CharZero k]
    (f : Polynomial (A₂ k)) {x : X'Sch k}
    (hx : x ∈ j₂Mor k ''ᵁ PrimeSpectrum.basicOpen f) :
    Scheme.ord (toFF₂ k f) x = 0 := by
  let W := j₂Mor k ''ᵁ PrimeSpectrum.basicOpen f
  have hne : Nonempty ↥W := ⟨⟨x, hx⟩⟩
  have hf0 : f ≠ 0 := fun h0 => by
    obtain ⟨q, hq, _⟩ := hx; exact hq (h0 ▸ q.asIdeal.zero_mem)
  have hfFF : toFF₂ k f ≠ 0 := fun h0 =>
    hf0 (toFF₂_injective k (h0.trans (toFF₂ k).map_zero.symm))
  obtain ⟨u, hu⟩ := unit_of_isUnit_on_U₂ k f (f ^ 2) 1 (mul_one _) W rfl hne
  have heq : @Scheme.germToFunctionField (X'Sch k) _ W hne u.val = toFF₂ k f := by
    rw [hu, map_pow, sq, mul_assoc, mul_inv_cancel₀ hfFF, mul_one]
  rw [← heq]
  exact @Scheme.ord_of_isUnit (X'Sch k) _ _ W hne u.val u.isUnit x hx

lemma ord_toFF₁_of_isUnit (k : Type u) [Field k] [CharZero k]
    {a : Polynomial (A₁ k)} (ha : IsUnit a) {x : X'Sch k} (hx : x ∈ U₁Open k) :
    Scheme.ord (toFF₁ k a) x = 0 := by
  have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₁ k)))) :=
    isIntegral_spec_of_isDomain (Polynomial (A₁ k))
  rw [← j₁Mor_opensRange] at hx
  obtain ⟨q, rfl⟩ := hx
  rw [← ord_pullback_isOpenImmersion (j₁Mor k) (openImmersion_genericPoint (j₁Mor k))]
  have happ : functionFieldPullback (j₁Mor k) (openImmersion_genericPoint (j₁Mor k))
      (toFF₁ k a) = specToFF (Polynomial (A₁ k)) a :=
    (ffOpenEquiv (j₁Mor k)).apply_symm_apply _
  rw [happ]
  exact @Scheme.ord_of_isUnit (Spec (CommRingCat.of (Polynomial (A₁ k)))) (isIntegral_spec_of_isDomain _) _ ⊤
    (specTopNE _) _
    (ha.map (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (A₁ k)))).inv.hom) q trivial

noncomputable def LWOpen (k : Type u) [Field k] [CharZero k] : Fin 3 → (X'Sch k).Opens
  | 0 => j₂Mor k ''ᵁ PrimeSpectrum.basicOpen (Polynomial.C (xA₂ k ^ 2 - 1))
  | 1 => j₂Mor k ''ᵁ PrimeSpectrum.basicOpen (Polynomial.C (xA₂ k))
  | 2 => U₁Open k

lemma LWOpen_covers (k : Type u) [Field k] [CharZero k] (x : X'Sch k) :
    ∃ i : Fin 3, x ∈ LWOpen k i := by
  rcases mem_U₂_or_U₁ k x with hx₂ | hx₁
  · rw [← j₂Mor_opensRange] at hx₂
    obtain ⟨q, rfl⟩ := hx₂
    by_cases hx0 : Polynomial.C (xA₂ k) ∈ (q : PrimeSpectrum (Polynomial (A₂ k))).asIdeal
    · refine ⟨0, q, fun h1 => (q : PrimeSpectrum _).isPrime.ne_top
        ((Ideal.eq_top_iff_one _).mpr ?_), rfl⟩
      have hid : (1 : Polynomial (A₂ k)) =
          Polynomial.C (xA₂ k) * Polynomial.C (xA₂ k) - Polynomial.C (xA₂ k ^ 2 - 1) := by
        rw [← Polynomial.C_mul, ← Polynomial.C_sub, ← Polynomial.C_1]; congr 1; ring
      rw [hid]; exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hx0) h1
    · exact ⟨1, q, hx0, rfl⟩
  · exact ⟨2, hx₁⟩

noncomputable def LgUnit (k : Type u) [Field k] [CharZero k] :
    Fin 3 → ((X'Sch k).functionField)ˣ
  | 0 => Units.mk0 (zFF k * yFF k) (mul_ne_zero (zFF_ne_zero k) (yFF_ne_zero k))
  | 1 => Units.mk0 (zFF k) (zFF_ne_zero k)
  | 2 => Units.mk0 (y₁FF k * (uFF k)⁻¹)
      (mul_ne_zero (y₁FF_ne_zero k) (inv_ne_zero (uFF_ne_zero k)))

lemma j₂Mor_image_inf (k : Type u) [Field k] (f g : Polynomial (A₂ k)) :
    (j₂Mor k ''ᵁ PrimeSpectrum.basicOpen f) ⊓ (j₂Mor k ''ᵁ PrimeSpectrum.basicOpen g) =
      j₂Mor k ''ᵁ PrimeSpectrum.basicOpen (f * g) := by
  ext x; constructor
  · rintro ⟨⟨q₁, h₁, rfl⟩, ⟨q₂, h₂, he⟩⟩
    have hqeq : q₂ = q₁ := (j₂Mor k).isOpenEmbedding.injective he
    subst hqeq
    exact ⟨q₂, fun hm => (q₂.isPrime.mem_or_mem hm).elim h₁ h₂, rfl⟩
  · rintro ⟨q, hfg, rfl⟩
    exact ⟨⟨q, fun h => hfg (q.asIdeal.mul_mem_right g h), rfl⟩,
      ⟨q, fun h => hfg (q.asIdeal.mul_mem_left f h), rfl⟩⟩

lemma basicOpen_Cy_le_x (k : Type u) [Field k] :
    (PrimeSpectrum.basicOpen (Polynomial.C (yA₂ k)) :
      (Spec (CommRingCat.of (Polynomial (A₂ k)))).Opens) ≤
    PrimeSpectrum.basicOpen (Polynomial.C (xA₂ k)) := fun q hq hx => hq <| by
  have hsq : Polynomial.C (yA₂ k) ^ 2 =
      Polynomial.C (xA₂ k) * Polynomial.C (xA₂ k ^ 2 - 1) := by
    rw [← map_pow, ← map_mul, yA₂_sq]; congr 1; ring
  exact q.isPrime.mem_of_pow_mem 2 (hsq ▸ q.asIdeal.mul_mem_right _ hx)

lemma basicOpen_Cy_le_x2m1 (k : Type u) [Field k] :
    (PrimeSpectrum.basicOpen (Polynomial.C (yA₂ k)) :
      (Spec (CommRingCat.of (Polynomial (A₂ k)))).Opens) ≤
    PrimeSpectrum.basicOpen (Polynomial.C (xA₂ k ^ 2 - 1)) := fun q hq hx => hq <| by
  have hsq : Polynomial.C (yA₂ k) ^ 2 =
      Polynomial.C (xA₂ k) * Polynomial.C (xA₂ k ^ 2 - 1) := by
    rw [← map_pow, ← map_mul, yA₂_sq]; congr 1; ring
  exact q.isPrime.mem_of_pow_mem 2 (hsq ▸ q.asIdeal.mul_mem_left _ hx)

lemma LWOpen_zero_inf_two (k : Type u) [Field k] [CharZero k] :
    LWOpen k 0 ⊓ LWOpen k 2 =
      j₂Mor k ''ᵁ PrimeSpectrum.basicOpen (Polynomial.C (yA₂ k)) := by
  ext x; constructor
  · rintro ⟨⟨q, _, rfl⟩, hx₁⟩
    exact ⟨q, by rw [← j₂Mor_preimage_U₁]; exact hx₁, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨q, basicOpen_Cy_le_x2m1 k hq, rfl⟩, ?_⟩
    change q ∈ j₂Mor k ⁻¹ᵁ U₁Open k; rwa [j₂Mor_preimage_U₁]

lemma LWOpen_one_inf_two (k : Type u) [Field k] [CharZero k] :
    LWOpen k 1 ⊓ LWOpen k 2 =
      j₂Mor k ''ᵁ PrimeSpectrum.basicOpen (Polynomial.C (yA₂ k)) := by
  ext x; constructor
  · rintro ⟨⟨q, _, rfl⟩, hx₁⟩
    exact ⟨q, by rw [← j₂Mor_preimage_U₁]; exact hx₁, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨q, basicOpen_Cy_le_x k hq, rfl⟩, ?_⟩
    change q ∈ j₂Mor k ⁻¹ᵁ U₁Open k; rwa [j₂Mor_preimage_U₁]

noncomputable def LDiv (k : Type u) [Field k] [CharZero k] :
    CartierDivisor (X'Sch k) where
  I := ULift.{u} (Fin 3)
  U i := LWOpen k i.down
  covers x := let ⟨i, hi⟩ := LWOpen_covers k x; ⟨⟨i⟩, hi⟩
  g i := LgUnit k i.down
  compat := by
    have hrel_y : ∀ a b : A₂ k, a = xA₂ k * (xA₂ k ^ 2 - 1) →
        Polynomial.C (yA₂ k) ^ 2 = Polynomial.C a := fun a _ ha => by
      rw [← map_pow, ha, yA₂_sq]; congr 1; ring
    rintro ⟨i⟩ ⟨j⟩ hne
    have hsymm : ∀ {i' j' : Fin 3} (h' : Nonempty ↥(LWOpen k i' ⊓ LWOpen k j')),
        (∃ u : (Γ(X'Sch k, LWOpen k i' ⊓ LWOpen k j'))ˣ,
          (LgUnit k i').val =
            @Scheme.germToFunctionField (X'Sch k) _ _ h' u.val * (LgUnit k j').val) →
        ∀ h'' : Nonempty ↥(LWOpen k j' ⊓ LWOpen k i'),
        ∃ v : (Γ(X'Sch k, LWOpen k j' ⊓ LWOpen k i'))ˣ,
          (LgUnit k j').val =
            @Scheme.germToFunctionField (X'Sch k) _ _ h'' v.val * (LgUnit k i').val := by
      intro i' j' h' ⟨u, hu⟩ h''
      have heq : LWOpen k j' ⊓ LWOpen k i' = LWOpen k i' ⊓ LWOpen k j' := inf_comm _ _
      let v : (Γ(X'Sch k, LWOpen k j' ⊓ LWOpen k i'))ˣ :=
        Units.map ((X'Sch k).presheaf.map (eqToHom heq).op).hom.toMonoidHom u⁻¹
      refine ⟨v, ?_⟩
      have hmul : @Scheme.germToFunctionField (X'Sch k) _ _ h' u.val *
          @Scheme.germToFunctionField (X'Sch k) _ _ h'' v.val = 1 := by
        have hv : @Scheme.germToFunctionField (X'Sch k) _ _ h'' v.val =
            @Scheme.germToFunctionField (X'Sch k) _ _ h' (u⁻¹).val :=
          germToFunctionField_res (eqToHom heq) h' h'' (u⁻¹).val
        rw [hv, ← map_mul, Units.mul_inv, map_one]
      rw [hu]; linear_combination -(LgUnit k j').val * hmul
    have h01 : ∀ h' : Nonempty ↥(LWOpen k 0 ⊓ LWOpen k 1),
        ∃ u : (Γ(X'Sch k, LWOpen k 0 ⊓ LWOpen k 1))ˣ,
          (LgUnit k 0).val =
            @Scheme.germToFunctionField (X'Sch k) _ _ h' u.val * (LgUnit k 1).val := fun h' => by
      let f := Polynomial.C (xA₂ k ^ 2 - 1) * Polynomial.C (xA₂ k)
      obtain ⟨u, hu⟩ := unit_of_isUnit_on_U₂ k f (Polynomial.C (yA₂ k) * f)
        (Polynomial.C (yA₂ k)) (by
          have : Polynomial.C (yA₂ k) ^ 2 = f := by
            dsimp [f]; rw [← map_pow, ← map_mul, yA₂_sq]; congr 1; ring
          linear_combination f * this)
        (LWOpen k 0 ⊓ LWOpen k 1) (j₂Mor_image_inf k _ _) h'
      have hf0 : toFF₂ k f ≠ 0 := by
        dsimp [f]; rw [map_mul]
        refine mul_ne_zero ?_ (xFF_ne_zero k)
        rw [Polynomial.C_sub, Polynomial.C_pow, Polynomial.C_1, map_sub, map_pow, map_one]; exact x2m1FF_ne_zero k
      refine ⟨u, ?_⟩
      change zFF k * yFF k = _ * zFF k
      rw [hu, map_mul, show toFF₂ k (Polynomial.C (yA₂ k)) * toFF₂ k f * (toFF₂ k f)⁻¹ * zFF k = toFF₂ k (Polynomial.C (yA₂ k)) * (toFF₂ k f * (toFF₂ k f)⁻¹) * zFF k by ring, mul_inv_cancel₀ hf0, mul_one, mul_comm]
      rfl
    have h02 : ∀ h' : Nonempty ↥(LWOpen k 0 ⊓ LWOpen k 2),
        ∃ u : (Γ(X'Sch k, LWOpen k 0 ⊓ LWOpen k 2))ˣ,
          (LgUnit k 0).val =
            @Scheme.germToFunctionField (X'Sch k) _ _ h' u.val * (LgUnit k 2).val := fun h' => by
      obtain ⟨u, hu⟩ := unit_of_isUnit_on_U₂ k (Polynomial.C (yA₂ k))
        (Polynomial.C (xA₂ k)) (Polynomial.C (xA₂ k ^ 2 - 1))
        (by rw [← map_pow, ← map_mul, yA₂_sq]; congr 1; ring)
        (LWOpen k 0 ⊓ LWOpen k 2) (LWOpen_zero_inf_two k) h'
      refine ⟨u, ?_⟩
      change zFF k * yFF k = _ * (y₁FF k * (uFF k)⁻¹)
      rw [g₂FF_eq, hu]
      change zFF k * yFF k = xFF k * (yFF k)⁻¹ * (zFF k * (xFF k ^ 2 - 1))
      apply mul_right_cancel₀ (yFF_ne_zero k)
      calc zFF k * yFF k * yFF k
          = zFF k * yFF k ^ 2 := by ring
        _ = zFF k * (xFF k * (xFF k ^ 2 - 1)) := by rw [yFF_sq]
        _ = xFF k * ((yFF k)⁻¹ * yFF k) * (zFF k * (xFF k ^ 2 - 1)) := by
            rw [inv_mul_cancel₀ (yFF_ne_zero k), mul_one]; ring
        _ = xFF k * (yFF k)⁻¹ * (zFF k * (xFF k ^ 2 - 1)) * yFF k := by ring
    have h12 : ∀ h' : Nonempty ↥(LWOpen k 1 ⊓ LWOpen k 2),
        ∃ u : (Γ(X'Sch k, LWOpen k 1 ⊓ LWOpen k 2))ˣ,
          (LgUnit k 1).val =
            @Scheme.germToFunctionField (X'Sch k) _ _ h' u.val * (LgUnit k 2).val := fun h' => by
      let fy2 : Polynomial (A₂ k) := Polynomial.C (yA₂ k) ^ 2
      have hopen : LWOpen k 1 ⊓ LWOpen k 2 = j₂Mor k ''ᵁ PrimeSpectrum.basicOpen fy2 := by
        rw [LWOpen_one_inf_two]; congr 1
        ext q; exact ⟨fun hq h2 => hq (q.isPrime.mem_of_pow_mem 2 h2),
          fun hq h1 => hq (by dsimp [fy2]; rw [sq]; exact q.asIdeal.mul_mem_left _ h1)⟩
      obtain ⟨u, hu⟩ := unit_of_isUnit_on_U₂ k fy2 (Polynomial.C (xA₂ k))
        (Polynomial.C (xA₂ k ^ 2 - 1) * fy2) (by
          have : Polynomial.C (xA₂ k) * Polynomial.C (xA₂ k ^ 2 - 1) = fy2 := by
            dsimp [fy2]; rw [← map_pow, ← map_mul, yA₂_sq]; congr 1; ring
          calc Polynomial.C (xA₂ k) * (Polynomial.C (xA₂ k ^ 2 - 1) * fy2)
              = (Polynomial.C (xA₂ k) * Polynomial.C (xA₂ k ^ 2 - 1)) * fy2 := by ring
            _ = fy2 ^ 2 := by rw [this, sq])
        (LWOpen k 1 ⊓ LWOpen k 2) hopen h'
      refine ⟨u, ?_⟩
      change zFF k = _ * (y₁FF k * (uFF k)⁻¹)
      rw [g₂FF_eq, hu, map_pow]
      change zFF k = xFF k * (yFF k ^ 2)⁻¹ * (zFF k * (xFF k ^ 2 - 1))
      have hy2 : yFF k ^ 2 ≠ 0 := pow_ne_zero 2 (yFF_ne_zero k)
      calc zFF k = zFF k * (yFF k ^ 2 * (yFF k ^ 2)⁻¹) := by rw [mul_inv_cancel₀ hy2, mul_one]
        _ = zFF k * (xFF k * (xFF k ^ 2 - 1) * (yFF k ^ 2)⁻¹) := by rw [← yFF_sq]
        _ = xFF k * (yFF k ^ 2)⁻¹ * (zFF k * (xFF k ^ 2 - 1)) := by ring
    fin_cases i <;> fin_cases j
    · exact ⟨1, by simp⟩
    · exact h01 hne
    · exact h02 hne
    · exact hsymm (inf_comm (LWOpen k 1) (LWOpen k 0) ▸ hne)
        (h01 (inf_comm (LWOpen k 1) (LWOpen k 0) ▸ hne)) hne
    · exact ⟨1, by simp⟩
    · exact h12 hne
    · exact hsymm (inf_comm (LWOpen k 2) (LWOpen k 0) ▸ hne)
        (h02 (inf_comm (LWOpen k 2) (LWOpen k 0) ▸ hne)) hne
    · exact hsymm (inf_comm (LWOpen k 2) (LWOpen k 1) ▸ hne)
        (h12 (inf_comm (LWOpen k 2) (LWOpen k 1) ▸ hne)) hne
    · exact ⟨1, by simp⟩

noncomputable def trivialCartier (X : Scheme.{u}) [IsIntegral X] : CartierDivisor X where
  I := PUnit.{u + 1}
  U _ := ⊤
  covers _ := ⟨PUnit.unit, trivial⟩
  g _ := 1
  compat _ _ _ := ⟨1, by simp⟩

lemma relQLinearEquiv_LDiv_EDiv (k : Type u) [Field k] [CharZero k] :
    RelQLinearEquiv (fMor k) (hgen_fMor k) (LDiv k) (EDiv k) := by
  refine ⟨2, two_pos, trivialCartier (XSch k), Units.mk0 (xFF k) (xFF_ne_zero k), fun d => ?_⟩
  have hM0 : Scheme.ord (functionFieldPullback (fMor k) (hgen_fMor k)
      ((trivialCartier (XSch k)).g
        (Classical.choose ((trivialCartier (XSch k)).covers ((fMor k).base d.1)))).val) d.1 = 0 := by
    change Scheme.ord (functionFieldPullback (fMor k) (hgen_fMor k) 1) d.1 = 0
    rw [map_one]
    have h1 : (1 : (X'Sch k).functionField) =
        @Scheme.germToFunctionField (X'Sch k) _ ⊤ ⟨⟨d.1, trivial⟩⟩ 1 := (map_one _).symm
    rw [h1]; exact @Scheme.ord_of_isUnit (X'Sch k) _ _ ⊤ ⟨⟨d.1, trivial⟩⟩ 1 isUnit_one d.1 trivial
  rw [hM0, Int.cast_zero, zero_add]
  change (2 : ℚ) * (cartierOrd (LDiv k) d.1 : ℚ) - (2 : ℚ) * EDiv k d =
    (Scheme.ord (xFF k) d.1 : ℚ)
  obtain ⟨i, hdi⟩ := LWOpen_covers k d.1
  rw [cartierOrd_eq_of_mem (LDiv k) (ULift.up i) hdi]
  fin_cases i
  · change (2 : ℚ) * (Scheme.ord (zFF k * yFF k) d.1 : ℚ) - (2 : ℚ) * EDiv k d = _
    obtain ⟨q, hq, hqd⟩ := hdi
    have hE : (Scheme.ord (zFF k) d.1 : ℚ) = EDiv k d := by
      rcases d with ⟨_, hd⟩; subst hqd; exact ord_zFF_on_U₂ k q hd
    have hx2_0 : Scheme.ord (toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1))) d.1 = 0 :=
      ord_toFF₂_of_mem_basicOpen k (Polynomial.C (xA₂ k ^ 2 - 1)) ⟨q, hq, hqd⟩
    have hy2 : 2 * Scheme.ord (yFF k) d.1 = Scheme.ord (xFF k) d.1 := by
      have h1 : Scheme.ord (yFF k ^ 2) d.1 = 2 * Scheme.ord (yFF k) d.1 := by
        rw [sq, Scheme.ord_mul (yFF_ne_zero k) (yFF_ne_zero k)]; ring
      have h2 : xFF k ^ 2 - 1 = toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1)) := by
        simp [xFF, map_sub, map_pow]
      rw [← h1, yFF_sq, Scheme.ord_mul (xFF_ne_zero k) (x2m1FF_ne_zero k), h2, hx2_0, add_zero]
    rw [Scheme.ord_mul (zFF_ne_zero k) (yFF_ne_zero k), Int.cast_add, mul_add, hE,
      show (2 : ℚ) * (Scheme.ord (yFF k) d.1 : ℚ) = (Scheme.ord (xFF k) d.1 : ℚ) by
        exact_mod_cast hy2]
    ring
  · change (2 : ℚ) * (Scheme.ord (zFF k) d.1 : ℚ) - (2 : ℚ) * EDiv k d = _
    obtain ⟨q, hq, hqd⟩ := hdi
    have hE : (Scheme.ord (zFF k) d.1 : ℚ) = EDiv k d := by
      rcases d with ⟨_, hd⟩; subst hqd; exact ord_zFF_on_U₂ k q hd
    have hx0 : Scheme.ord (xFF k) d.1 = 0 :=
      ord_toFF₂_of_mem_basicOpen k (Polynomial.C (xA₂ k)) ⟨q, hq, hqd⟩
    rw [hE, hx0]; simp
  · change (2 : ℚ) * (Scheme.ord (y₁FF k * (uFF k)⁻¹) d.1 : ℚ) - (2 : ℚ) * EDiv k d = _
    have hd1 : d.1 ∈ (j₁Mor k).opensRange := by rwa [j₁Mor_opensRange]
    obtain ⟨q, hqd⟩ := hd1
    have hE : (Scheme.ord (y₁FF k) d.1 : ℚ) = EDiv k d := by
      rcases d with ⟨_, hd⟩; subst hqd; exact ord_y₁FF_on_U₁ k q hd
    have hu_inv : Scheme.ord (uFF k) d.1 + Scheme.ord ((uFF k)⁻¹) d.1 = 0 := by
      rw [← Scheme.ord_mul (uFF_ne_zero k) (inv_ne_zero (uFF_ne_zero k)),
        mul_inv_cancel₀ (uFF_ne_zero k)]
      have h1 : (1 : (X'Sch k).functionField) =
          @Scheme.germToFunctionField (X'Sch k) _ ⊤ ⟨⟨d.1, trivial⟩⟩ 1 := (map_one _).symm
      rw [h1]; exact @Scheme.ord_of_isUnit (X'Sch k) _ _ ⊤ ⟨⟨d.1, trivial⟩⟩ 1 isUnit_one d.1 trivial
    have hxu : Scheme.ord (xFF k) d.1 + 2 * Scheme.ord (uFF k) d.1 = 0 := by
      have h1 := congr_arg (fun t => Scheme.ord t d.1) (xFF_mul_uFF_sq k)
      rw [Scheme.ord_mul (xFF_ne_zero k) (pow_ne_zero 2 (uFF_ne_zero k)), sq,
        Scheme.ord_mul (uFF_ne_zero k) (uFF_ne_zero k),
        ord_toFF₁_of_isUnit k ((isUnit_one_add_uw k).map Polynomial.C) hdi] at h1
      omega
    have hord_eq : 2 * Scheme.ord ((uFF k)⁻¹) d.1 = Scheme.ord (xFF k) d.1 := by omega
    rw [Scheme.ord_mul (y₁FF_ne_zero k) (inv_ne_zero (uFF_ne_zero k)), Int.cast_add, mul_add, hE,
      show (2 : ℚ) * (Scheme.ord ((uFF k)⁻¹) d.1 : ℚ) = (Scheme.ord (xFF k) d.1 : ℚ) by
        exact_mod_cast hord_eq]
    ring

/-! ### Section 5: Height-1 Hartogs on `A[T]`, `f_* 𝒪_{X'}(-L) = 𝒪_X(-f_* L)`, and disproof -/

lemma specToFF_isFractionRing (A : Type u) [CommRing A] [IsDomain A] :
    have : IsIntegral (Spec (CommRingCat.of A)) := isIntegral_spec_of_isDomain A
    let : Algebra A (Spec (CommRingCat.of A)).functionField := (specToFF A).toAlgebra
    IsFractionRing A (Spec (CommRingCat.of A)).functionField := by
  have : IsIntegral (Spec (CommRingCat.of A)) := isIntegral_spec_of_isDomain A
  let K := (Spec (CommRingCat.of A)).functionField
  let _ : Algebra A K := (specToFF A).toAlgebra
  let e : A ≃+* Γ(Spec (CommRingCat.of A), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.symm
  let gTop := @Scheme.germToFunctionField (Spec (CommRingCat.of A))
    (specIrr A) ⊤ (specTopNE A)
  let _ : Algebra Γ(Spec (CommRingCat.of A), ⊤) K := gTop.hom.toAlgebra
  have _ : IsFractionRing Γ(Spec (CommRingCat.of A), ⊤) K :=
    @functionField_isFractionRing_of_isAffineOpen (Spec (CommRingCat.of A))
      (isIntegral_spec_of_isDomain A) ⊤ (isAffineOpen_top _) (specTopNE A)
  exact
    { map_units := fun ⟨a, ha⟩ => IsUnit.mk0 (specToFF A a) fun h0 =>
        mem_nonZeroDivisors_iff_ne_zero.mp ha
          (specToFF_injective A (h0.trans (specToFF A).map_zero.symm))
      surj := fun w => by
        obtain ⟨⟨u, v⟩, rfl⟩ :=
          IsLocalization.mk'_surjective (nonZeroDivisors Γ(Spec (CommRingCat.of A), ⊤)) w
        have hv : e.symm v.1 ∈ nonZeroDivisors A :=
          mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 =>
            mem_nonZeroDivisors_iff_ne_zero.mp v.2 (by rw [← e.apply_symm_apply v.1, h0, map_zero])
        refine ⟨(e.symm u, ⟨e.symm v.1, hv⟩), ?_⟩
        have h1 : specToFF A (e.symm v.1) = gTop (e (e.symm v.1)) := rfl
        have h2 : specToFF A (e.symm u) = gTop (e (e.symm u)) := rfl
        change IsLocalization.mk' K u v * specToFF A (e.symm v.1) = specToFF A (e.symm u)
        rw [h1, h2, e.apply_symm_apply, e.apply_symm_apply]
        exact IsLocalization.mk'_spec K u v
      exists_of_eq := fun h =>
        ⟨1, by rw [OneMemClass.coe_one, one_mul, one_mul]; exact specToFF_injective A h⟩ }

lemma poly_horizontal_prime_ord {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (π : Polynomial (FractionRing A)) (hπ : Irreducible π) :
    let ι : Polynomial A →+* Polynomial (FractionRing A) :=
      Polynomial.mapRingHom (algebraMap A (FractionRing A))
    let q : Ideal (Polynomial A) := (Ideal.span {π}).comap ι
    ∃ (hq : q.IsPrime),
      Order.coheight (specPt (⟨q, hq⟩ : PrimeSpectrum (Polynomial A))) = 1 ∧
      ∀ (P Q : Polynomial A), Q ≠ 0 →
        (have : IsIntegral (Spec (CommRingCat.of (Polynomial A))) :=
          isIntegral_spec_of_isDomain (Polynomial A)
         0 ≤ Scheme.ord (specToFF (Polynomial A) P * (specToFF (Polynomial A) Q)⁻¹)
          ((⟨q, hq⟩ : PrimeSpectrum (Polynomial A)) :
            Spec (CommRingCat.of (Polynomial A)))) →
        π ∣ ι Q → ¬ (π ∣ ι P) → False := by
  intro ι q
  have _ : (Ideal.span {π}).IsPrime :=
    (Ideal.span_singleton_prime hπ.ne_zero).mpr (_root_.irreducible_iff_prime.mp hπ)
  have hq : q.IsPrime := Ideal.IsPrime.comap ι
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hinjA : Function.Injective (algebraMap A (FractionRing A)) :=
    IsFractionRing.injective A (FractionRing A)
  have hclear : ∀ F : Polynomial (FractionRing A),
      ∃ s : nonZeroDivisors A, ∃ P : Polynomial A,
        Polynomial.C (algebraMap A (FractionRing A) s.1) * F = ι P := fun F => by
    classical
    choose num den hden using fun i : ℕ =>
      IsLocalization.exists_mk'_eq (nonZeroDivisors A) (F.coeff i)
    let S := Finset.range (F.natDegree + 1)
    refine ⟨∏ i ∈ S, den i, ∑ i ∈ S,
        Polynomial.C ((num i) * ∏ j ∈ S.erase i, (den j).1) * Polynomial.X ^ i, ?_⟩
    conv_lhs => rw [F.as_sum_range]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul]
    change _ = Polynomial.map (algebraMap A (FractionRing A)) _
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
    congr 1; congr 1
    have hsp : algebraMap A _ (den i).1 * F.coeff i = algebraMap A _ (num i) := by
      rw [← hden i]; exact IsLocalization.mk'_spec' _ (num i) (den i)
    rw [← Finset.mul_prod_erase S den hi, Submonoid.coe_mul, map_mul,
      mul_comm (algebraMap A _ (den i).1), mul_assoc, hsp, mul_comm, map_mul, Submonoid.coe_finsetProd]
  obtain ⟨sπ, Pπ, hPπ⟩ := hclear π
  have hPπ0 : Pπ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hPπ
    have hs0 : Polynomial.C (algebraMap A (FractionRing A) sπ.1) ≠ 0 := fun hc =>
      mem_nonZeroDivisors_iff_ne_zero.mp sπ.2
        (hinjA ((Polynomial.C_injective (hc.trans Polynomial.C_0.symm)).trans (map_zero _).symm))
    exact hπ0 ((mul_eq_zero.mp hPπ).resolve_left hs0)
  have hPπ_q : Pπ ∈ q := Ideal.mem_span_singleton.mpr ⟨_, by rw [← hPπ, mul_comm]⟩
  have hq_disj : ∀ s : nonZeroDivisors A, Polynomial.C s.1 ∉ q := fun s hs => by
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hs
    have hu : IsUnit (ι (Polynomial.C s.1)) := by
      show IsUnit (Polynomial.map (algebraMap A (FractionRing A)) (Polynomial.C s.1))
      rw [Polynomial.map_C]
      exact (IsLocalization.map_units (FractionRing A) s).map Polynomial.C
    exact hπ.not_isUnit (isUnit_of_dvd_unit hs hu)
  let Rq := Localization.AtPrime q
  have _ : IsNoetherianRing Rq := IsLocalization.isNoetherianRing q.primeCompl Rq inferInstance
  let liftK : Polynomial (FractionRing A) →+* Rq :=
    Polynomial.eval₂RingHom
      (IsLocalization.lift (S := FractionRing A) (M := nonZeroDivisors A)
        (g := (algebraMap (Polynomial A) Rq).comp Polynomial.C)
        (fun s => IsLocalization.map_units Rq (⟨Polynomial.C s.1, hq_disj s⟩ : q.primeCompl)))
      (algebraMap (Polynomial A) Rq Polynomial.X)
  have hlift_comp : ∀ P : Polynomial A, liftK (ι P) = algebraMap (Polynomial A) Rq P := fun P => by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      change liftK (Polynomial.map (algebraMap A (FractionRing A)) (Polynomial.C a * Polynomial.X ^ n)) = _
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        map_mul, map_pow]; simp only [liftK, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]; rw [map_mul, map_pow]
      congr 1
      exact IsLocalization.lift_eq (S := FractionRing A) _ a
  have hmax : IsLocalRing.maximalIdeal Rq = Ideal.span {liftK π} := by
    refine le_antisymm ?_ ?_
    · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := q), Ideal.map_le_iff_le_comap]
      intro P hP
      obtain ⟨G, hG⟩ := Ideal.mem_span_singleton.mp hP
      change algebraMap (Polynomial A) Rq P ∈ Ideal.span {liftK π}
      rw [← hlift_comp P, hG, map_mul]
      exact Ideal.mem_span_singleton.mpr ⟨liftK G, rfl⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hsU : IsUnit (algebraMap (Polynomial A) Rq (Polynomial.C sπ.1)) :=
        IsLocalization.map_units Rq (⟨Polynomial.C sπ.1, hq_disj sπ⟩ : q.primeCompl)
      have heq : algebraMap (Polynomial A) Rq (Polynomial.C sπ.1) * liftK π =
          algebraMap (Polynomial A) Rq Pπ := by
        rw [← hlift_comp (Polynomial.C sπ.1), ← hlift_comp Pπ, ← map_mul]; congr 1; exact (by simpa [ι] using hPπ)
      have hmem : algebraMap (Polynomial A) Rq Pπ ∈ IsLocalRing.maximalIdeal Rq := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal (I := q)]
        exact Ideal.mem_map_of_mem _ hPπ_q
      obtain ⟨invS, hinvS⟩ := hsU.exists_left_inv
      have : liftK π = invS * algebraMap (Polynomial A) Rq Pπ := by
        rw [← heq, ← mul_assoc, hinvS, one_mul]
      rw [this]; exact Ideal.mul_mem_left _ _ hmem
  have hπRq0 : liftK π ≠ 0 := fun h0 => by
    have : algebraMap (Polynomial A) Rq Pπ = 0 := by
      rw [← hlift_comp Pπ, ← hPπ, map_mul, h0, mul_zero]
    exact hPπ0 (IsLocalization.injective Rq q.primeCompl_le_nonZeroDivisors (this.trans (map_zero (algebraMap _ Rq)).symm))
  obtain ⟨hdvr, hirr⟩ := dvr_of_principal_maximalIdeal (liftK π) hπRq0 hmax
  let pPt : PrimeSpectrum (Polynomial A) := ⟨q, hq⟩
  have hcoh : Order.coheight (specPt pPt) = 1 := @spec_coheight_one_of_dvr _ _ _ pPt hdvr
  refine ⟨hq, hcoh, fun P Q hQ0 hord hπQ hπP => ?_⟩
  have : IsIntegral (Spec (CommRingCat.of (Polynomial A))) :=
    isIntegral_spec_of_isDomain (Polynomial A)
  have hP0 : P ≠ 0 := fun h0 => hπP (by simp [h0])
  have hPFF : specToFF (Polynomial A) P ≠ 0 := fun h0 =>
    hP0 (specToFF_injective _ (h0.trans (map_zero (specToFF _)).symm))
  have hQFF : specToFF (Polynomial A) Q ≠ 0 := fun h0 =>
    hQ0 (specToFF_injective _ (h0.trans (map_zero (specToFF _)).symm))
  have hordP : Scheme.ord (specToFF (Polynomial A) P) pPt = 0 := by
    rw [ord_spec_eq_addVal pPt hcoh hP0]
    have hPq : P ∉ q := fun h => hπP (Ideal.mem_span_singleton.mp h)
    have hu : IsUnit (algebraMap (Polynomial A) Rq P) := IsLocalization.map_units Rq (⟨P, hPq⟩ : q.primeCompl)
    rw [show IsDiscreteValuationRing.addVal Rq (algebraMap (Polynomial A) Rq P) = 0 from
      hu.unit_spec ▸ IsDiscreteValuationRing.addVal_eq_zero_of_unit hu.unit]; rfl
  have hordQ : 1 ≤ Scheme.ord (specToFF (Polynomial A) Q) pPt := by
    rw [ord_spec_eq_addVal pPt hcoh hQ0]
    obtain ⟨G, hG⟩ := hπQ
    have hval : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal Rq (algebraMap (Polynomial A) Rq Q) := by
      rw [← hlift_comp Q, hG, map_mul, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_uniformizer hirr]
      exact le_self_add
    have hne_top : IsDiscreteValuationRing.addVal Rq (algebraMap (Polynomial A) Rq Q) ≠ ⊤ :=
      (IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr fun h0 =>
        hQ0 (IsLocalization.injective Rq q.primeCompl_le_nonZeroDivisors (h0.trans (map_zero (algebraMap _ Rq)).symm))
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne_top
    rw [← hn] at hval ⊢
    have h1n : 1 ≤ n := ENat.natCast_le_natCast.mp hval
    change (1 : ℤ) ≤ ((n : ℕ) : ℤ); omega
  have : IsIntegral (Spec (CommRingCat.of (Polynomial A))) := this
  have : Nonempty ↥(⊤ : (Spec (CommRingCat.of (Polynomial A))).Opens) := specTopNE (Polynomial A)
  let pS : Spec (CommRingCat.of (Polynomial A)) := pPt
  have hsum : Scheme.ord (specToFF (Polynomial A) Q) pS +
      Scheme.ord ((specToFF (Polynomial A) Q)⁻¹) pS = 0 := by
    rw [← Scheme.ord_mul hQFF (inv_ne_zero hQFF), mul_inv_cancel₀ hQFF,
      ← map_one (@Scheme.germToFunctionField (Spec (CommRingCat.of (Polynomial A))) (specIrr _) ⊤ (specTopNE _)).hom]
    exact @Scheme.ord_of_isUnit (Spec (CommRingCat.of (Polynomial A)))
      (isIntegral_spec_of_isDomain _) _ ⊤ (specTopNE _) 1 isUnit_one pS trivial
  have hord' : 0 ≤ Scheme.ord (specToFF (Polynomial A) P * (specToFF (Polynomial A) Q)⁻¹) pS := hord
  rw [Scheme.ord_mul hPFF (inv_ne_zero hQFF), hordP, zero_add] at hord'
  change 1 ≤ Scheme.ord (specToFF (Polynomial A) Q) pS at hordQ
  omega

lemma poly_vertical_prime_dvr {A : Type u} [CommRing A] [IsDedekindDomain A]
    (m : Ideal A) (hm : m.IsMaximal) (hm0 : m ≠ ⊥) :
    let q : Ideal (Polynomial A) := Ideal.map Polynomial.C m
    ∃ (hq : q.IsPrime) (ϖ : Localization.AtPrime m),
      have : m.IsPrime := hm.isPrime
      Irreducible ϖ ∧
      Order.coheight (specPt (⟨q, hq⟩ : PrimeSpectrum (Polynomial A))) = 1 ∧
      IsDiscreteValuationRing (Localization.AtPrime q) ∧
      ∃ (ιm : Polynomial (Localization.AtPrime m) →+* Localization.AtPrime q),
        (∀ P : Polynomial A, ιm (Polynomial.map (algebraMap A (Localization.AtPrime m)) P) =
          algebraMap (Polynomial A) (Localization.AtPrime q) P) ∧
        Irreducible (ιm (Polynomial.C ϖ)) ∧
        (∀ G : Polynomial (Localization.AtPrime m),
          (∃ i, IsUnit (G.coeff i)) → IsUnit (ιm G)) := by
  intro q
  have _ : m.IsPrime := hm.isPrime
  have hker : q = RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk m)) := by
    ext P
    change P ∈ q ↔ Polynomial.map (Ideal.Quotient.mk m) P = 0
    simp only [Polynomial.ext_iff, Polynomial.coeff_map, Polynomial.coeff_zero,
      Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hP
      refine Submodule.span_induction
        (fun _ hg i => by
          obtain ⟨a, ha, rfl⟩ := hg
          by_cases hi : i = 0
          · subst hi; simpa using ha
          · simp [Polynomial.coeff_C, hi])
        (fun _ => by simp)
        (fun _ _ _ _ h1 h2 i => by rw [Polynomial.coeff_add]; exact m.add_mem (h1 i) (h2 i))
        (fun Q _ _ h1 i => by
          rw [smul_eq_mul, Polynomial.coeff_mul]
          exact m.sum_mem fun uv _ => m.mul_mem_left _ (h1 uv.2)) hP
    · intro hP; rw [P.as_sum_range]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem Polynomial.C (hP i))
  have _ : IsDomain (A ⧸ m) := Ideal.Quotient.isDomain m
  have hq : q.IsPrime := hker ▸ RingHom.ker_isPrime _
  have _ : IsDiscreteValuationRing (Localization.AtPrime m) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hm0 _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime m)
  let Rq := Localization.AtPrime q
  have _ : IsNoetherianRing Rq := IsLocalization.isNoetherianRing q.primeCompl Rq inferInstance
  have hdisj : ∀ s : m.primeCompl, Polynomial.C s.1 ∉ q := fun s hs => by
    rw [hker, RingHom.mem_ker, Polynomial.coe_mapRingHom, Polynomial.map_C] at hs
    have h0 := congr_arg (fun Q => Q.coeff 0) hs
    simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero,
      Ideal.Quotient.eq_zero_iff_mem] at h0
    exact s.2 h0
  let liftAm : Localization.AtPrime m →+* Rq :=
    IsLocalization.lift (S := Localization.AtPrime m)
      (g := (algebraMap (Polynomial A) Rq).comp Polynomial.C)
      (fun s => IsLocalization.map_units Rq (⟨Polynomial.C s.1, hdisj s⟩ : q.primeCompl))
  let ιm : Polynomial (Localization.AtPrime m) →+* Rq :=
    Polynomial.eval₂RingHom liftAm (algebraMap (Polynomial A) Rq Polynomial.X)
  have hcomp : ∀ P : Polynomial A,
      ιm (Polynomial.map (algebraMap A (Localization.AtPrime m)) P) =
        algebraMap (Polynomial A) Rq P := fun P => by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ => simp only [Polynomial.map_add, map_add, ih₁, ih₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow]; simp only [ιm, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]; rw [map_mul, map_pow]
      congr 1; exact IsLocalization.lift_eq (S := Localization.AtPrime m) _ a
  have hunitG : ∀ G : Polynomial (Localization.AtPrime m),
      (∃ i, IsUnit (G.coeff i)) → IsUnit (ιm G) := fun G ⟨i₀, hi₀⟩ => by
    classical
    choose num den hden using fun i : ℕ =>
      IsLocalization.exists_mk'_eq m.primeCompl (G.coeff i)
    let S := Finset.range (max G.natDegree i₀ + 1)
    let sProd : m.primeCompl := ∏ i ∈ S, den i
    let P : Polynomial A := ∑ i ∈ S,
      Polynomial.C (num i * ∏ j ∈ S.erase i, (den j).1) * Polynomial.X ^ i
    have hGP : Polynomial.C (algebraMap A (Localization.AtPrime m) sProd.1) * G =
        Polynomial.map (algebraMap A (Localization.AtPrime m)) P := by
      conv_lhs => rw [Polynomial.as_sum_range' G (max G.natDegree i₀ + 1) (by omega)]
      rw [Finset.mul_sum, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      congr 1; congr 1
      have hsp : algebraMap A _ (den i).1 * G.coeff i = algebraMap A _ (num i) := by
        rw [← hden i]; exact IsLocalization.mk'_spec' _ (num i) (den i)
      dsimp only [sProd]
      rw [← Finset.mul_prod_erase S den hi, Submonoid.coe_mul, map_mul,
        mul_comm (algebraMap A _ (den i).1), mul_assoc, hsp, mul_comm, map_mul, Submonoid.coe_finsetProd]
    have hPq : P ∉ q := fun hmem => by
      rw [hker, RingHom.mem_ker] at hmem
      have hc : Ideal.Quotient.mk m (P.coeff i₀) = 0 := by
        simpa [Polynomial.coe_mapRingHom] using congr_arg (fun Q => Q.coeff i₀) hmem
      rw [Ideal.Quotient.eq_zero_iff_mem] at hc
      have hi₀S : i₀ ∈ S := Finset.mem_range.mpr (by omega)
      have hnum_mem : num i₀ ∈ m := by
        have hpc : P.coeff i₀ = num i₀ * ∏ j ∈ S.erase i₀, (den j).1 := by
          simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single i₀ (fun b _ hb => if_neg hb.symm)
            (fun h => False.elim (h hi₀S)), if_pos rfl]
        rw [hpc] at hc
        have hpr : (∏ j ∈ S.erase i₀, den j).1 ∉ m := (∏ j ∈ S.erase i₀, den j).2
        exact (hm.isPrime.mem_or_mem hc).resolve_right (by simpa using hpr)
      have hni : ¬ IsUnit (G.coeff i₀) := by
        rw [← hden i₀]; intro hu
        have hnu : IsUnit (algebraMap A (Localization.AtPrime m) (num i₀)) := by
          rw [← IsLocalization.mk'_spec' (Localization.AtPrime m) (num i₀) (den i₀)]
          exact (IsLocalization.map_units _ (den i₀)).mul hu
        exact IsLocalRing.notMem_maximalIdeal.mpr hnu
          (by rw [← Localization.AtPrime.map_eq_maximalIdeal (I := m)]
              exact Ideal.mem_map_of_mem _ hnum_mem)
      exact hni hi₀
    have heq := congr_arg ιm hGP
    rw [map_mul, hcomp P,
      show ιm (Polynomial.C (algebraMap A _ sProd.1)) =
        algebraMap (Polynomial A) Rq (Polynomial.C sProd.1) from
        by simpa [Polynomial.map_C] using hcomp (Polynomial.C sProd.1)] at heq
    have hPU : IsUnit (algebraMap (Polynomial A) Rq P) := IsLocalization.map_units Rq (⟨P, hPq⟩ : q.primeCompl)
    exact isUnit_of_mul_isUnit_right (heq ▸ hPU)
  have hmax : IsLocalRing.maximalIdeal Rq = Ideal.span {ιm (Polynomial.C ϖ)} := by
    have hmaxAm : IsLocalRing.maximalIdeal (Localization.AtPrime m) = Ideal.span {ϖ} :=
(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
    refine le_antisymm ?_ ?_
    · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := q), Ideal.map_le_iff_le_comap]
      intro P hP
      rw [hker, RingHom.mem_ker] at hP
      have hdiv : ∀ i, ∃ c : Localization.AtPrime m,
          algebraMap A (Localization.AtPrime m) (P.coeff i) = ϖ * c := fun i => by
        have hi : P.coeff i ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp
          (by simpa using congr_arg (fun Q => Q.coeff i) hP)
        have hm' : algebraMap A (Localization.AtPrime m) (P.coeff i) ∈ Ideal.span {ϖ} := by
          rw [← hmaxAm, ← Localization.AtPrime.map_eq_maximalIdeal (I := m)]
          exact Ideal.mem_map_of_mem _ hi
        exact Ideal.mem_span_singleton.mp hm'
      choose c hc using hdiv
      let Q : Polynomial (Localization.AtPrime m) :=
        ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i
      have hPQ : Polynomial.map (algebraMap A (Localization.AtPrime m)) P =
          Polynomial.C ϖ * Q := by
        conv_lhs => rw [P.as_sum_range]
        rw [Polynomial.map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, hc i, map_mul, mul_assoc]
      change algebraMap (Polynomial A) Rq P ∈ Ideal.span {ιm (Polynomial.C ϖ)}
      rw [← hcomp P, hPQ, map_mul]
      exact Ideal.mem_span_singleton.mpr ⟨ιm Q, rfl⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      obtain ⟨a, s, has⟩ := IsLocalization.exists_mk'_eq m.primeCompl ϖ
      have ham : a ∈ m := by
        by_contra han
        exact hϖ.not_isUnit (by
          rw [← has, IsLocalization.mk'_eq_mul_mk'_one]
          exact (IsLocalization.map_units _ (⟨a, han⟩ : m.primeCompl)).mul
            (IsUnit.of_mul_eq_one_right (algebraMap A (Localization.AtPrime m) s.1) ((IsLocalization.mk'_spec' (Localization.AtPrime m) 1 s).trans (map_one _))))
      have heq : algebraMap (Polynomial A) Rq (Polynomial.C s.1) * ιm (Polynomial.C ϖ) =
          algebraMap (Polynomial A) Rq (Polynomial.C a) := by
        rw [← hcomp (Polynomial.C s.1), ← hcomp (Polynomial.C a), ← map_mul,
          Polynomial.map_C, Polynomial.map_C, ← Polynomial.C_mul, ← has,
          IsLocalization.mk'_spec']
      have hsU : IsUnit (algebraMap (Polynomial A) Rq (Polynomial.C s.1)) :=
        IsLocalization.map_units Rq (⟨Polynomial.C s.1, hdisj s⟩ : q.primeCompl)
      obtain ⟨invS, hinvS⟩ := hsU.exists_left_inv
      have hmem : algebraMap (Polynomial A) Rq (Polynomial.C a) ∈ IsLocalRing.maximalIdeal Rq := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal (I := q)]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem Polynomial.C ham)
      rw [show ιm (Polynomial.C ϖ) = invS * algebraMap (Polynomial A) Rq (Polynomial.C a) by
        rw [← heq, ← mul_assoc, hinvS, one_mul]]
      exact Ideal.mul_mem_left _ _ hmem
  have hϖRq0 : ιm (Polynomial.C ϖ) ≠ 0 := fun h0 => by
    obtain ⟨a, s, has⟩ := IsLocalization.exists_mk'_eq m.primeCompl ϖ
    have ha0 : a ≠ 0 := fun ha => hϖ.ne_zero (by simp [← has, ha])
    have heq : algebraMap (Polynomial A) Rq (Polynomial.C a) = 0 := by
      rw [← hcomp (Polynomial.C a)]
      have : algebraMap A (Localization.AtPrime m) a =
          algebraMap A (Localization.AtPrime m) s.1 * ϖ := by
        rw [← has, IsLocalization.mk'_spec']
      rw [Polynomial.map_C, this, map_mul, map_mul, h0, mul_zero]
    exact ha0 (Polynomial.C_injective (by rw [map_zero]; exact IsLocalization.injective Rq q.primeCompl_le_nonZeroDivisors (heq.trans (map_zero (algebraMap (Polynomial A) Rq)).symm)))
  obtain ⟨hdvr, hirr⟩ := dvr_of_principal_maximalIdeal _ hϖRq0 hmax
  let pPt : PrimeSpectrum (Polynomial A) := ⟨q, hq⟩
  have hcoh : Order.coheight (specPt pPt) = 1 := @spec_coheight_one_of_dvr _ _ _ pPt hdvr
  exact ⟨hq, ϖ, hϖ, hcoh, hdvr, ιm, hcomp, hirr, hunitG⟩

lemma mem_poly_of_ord_nonneg {A : Type u} [CommRing A] [IsDedekindDomain A]
    (hnotField : ¬ IsField A)
    {ξ : (Spec (CommRingCat.of (Polynomial A))).functionField} (hξ0 : ξ ≠ 0)
    (hord : ∀ q : PrimeSpectrum (Polynomial A),
      Order.coheight (specPt q) = 1 →
      have : IsIntegral (Spec (CommRingCat.of (Polynomial A))) :=
        isIntegral_spec_of_isDomain (Polynomial A)
      0 ≤ Scheme.ord ξ (q : Spec (CommRingCat.of (Polynomial A)))) :
    ∃ P : Polynomial A, specToFF (Polynomial A) P = ξ := by
  classical
  have : IsIntegral (Spec (CommRingCat.of (Polynomial A))) :=
    isIntegral_spec_of_isDomain (Polynomial A)
  let _ : Algebra (Polynomial A) (Spec (CommRingCat.of (Polynomial A))).functionField :=
    (specToFF (Polynomial A)).toAlgebra
  have _ : IsFractionRing (Polynomial A) (Spec (CommRingCat.of (Polynomial A))).functionField :=
    specToFF_isFractionRing (Polynomial A)
  obtain ⟨P₀, Q₀s, hmk⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (Polynomial A)) ξ
  have hQ₀ : (Q₀s : Polynomial A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp Q₀s.2
  have hξ_eq : ξ = specToFF (Polynomial A) P₀ * (specToFF (Polynomial A) Q₀s.1)⁻¹ := by
    have hQF : specToFF (Polynomial A) Q₀s.1 ≠ 0 := fun h0 =>
      hQ₀ (specToFF_injective _ (h0.trans (map_zero (specToFF _)).symm))
    apply mul_right_cancel₀ hQF
    rw [inv_mul_cancel_right₀ hQF, ← hmk]
    exact IsLocalization.mk'_spec _ P₀ Q₀s
  have hP₀ : P₀ ≠ 0 := fun h0 => hξ0 (by simp [hξ_eq, h0])
  let ι : Polynomial A →+* Polynomial (FractionRing A) :=
    Polynomial.mapRingHom (algebraMap A (FractionRing A))
  have hinjA : Function.Injective (algebraMap A (FractionRing A)) :=
    IsFractionRing.injective A (FractionRing A)
  have hιQ0 : ι Q₀s.1 ≠ 0 := fun h0 => hQ₀ (Polynomial.map_injective _ hinjA (h0.trans (Polynomial.map_zero _).symm))
  -- Step 1: ι Q₀s.1 ∣ ι P₀ in (FractionRing A)[X]
  let g := EuclideanDomain.gcd (ι P₀) (ι Q₀s.1)
  have hg0 : g ≠ 0 := fun h0 => hιQ0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right _ _))
  obtain ⟨F₁, hF₁⟩ := EuclideanDomain.gcd_dvd_left (ι P₀) (ι Q₀s.1)
  obtain ⟨G₁, hG₁⟩ := EuclideanDomain.gcd_dvd_right (ι P₀) (ι Q₀s.1)
  have hG₁0 : G₁ ≠ 0 := fun h0 => hιQ0 (by rw [hG₁, h0, mul_zero])
  have hG₁_unit : IsUnit G₁ := by
    by_contra hnu
    obtain ⟨π, hπ_irr, hπG⟩ := WfDvdMonoid.exists_irreducible_factor hnu hG₁0
    have hcop : IsCoprime F₁ G₁ := by
      refine ⟨EuclideanDomain.gcdA (ι P₀) (ι Q₀s.1),
        EuclideanDomain.gcdB (ι P₀) (ι Q₀s.1), mul_left_cancel₀ hg0 ?_⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (ι P₀) (ι Q₀s.1)
      have hl : g * (EuclideanDomain.gcdA (ι P₀) (ι Q₀s.1) * F₁ +
          EuclideanDomain.gcdB (ι P₀) (ι Q₀s.1) * G₁) =
          g * F₁ * EuclideanDomain.gcdA (ι P₀) (ι Q₀s.1) +
          g * G₁ * EuclideanDomain.gcdB (ι P₀) (ι Q₀s.1) := by ring
      rw [hl, ← hF₁, ← hG₁, mul_one]; exact hbez.symm
    have hπF : ¬ (π ∣ F₁) := fun hπF => hπ_irr.not_isUnit <| isUnit_of_dvd_one <| by
      obtain ⟨u, v, huv⟩ := hcop
      rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hπF u) (dvd_mul_of_dvd_right hπG v)
    -- Clear denominators of F₁, G₁ to get P₁, Q₁ ∈ A[X] with ξ = P₁ / Q₁, π ∣ ι Q₁, ¬ π ∣ ι P₁
    have hclear : ∀ H : Polynomial (FractionRing A),
        ∃ s : nonZeroDivisors A, ∃ R : Polynomial A,
          Polynomial.C (algebraMap A (FractionRing A) s.1) * H = ι R := fun H => by
      classical
      choose num den hden using fun i : ℕ =>
        IsLocalization.exists_mk'_eq (nonZeroDivisors A) (H.coeff i)
      let S := Finset.range (H.natDegree + 1)
      refine ⟨∏ i ∈ S, den i, ∑ i ∈ S,
          Polynomial.C (num i * ∏ j ∈ S.erase i, (den j).1) * Polynomial.X ^ i, ?_⟩
      conv_lhs => rw [H.as_sum_range]
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul]
      change _ = Polynomial.map (algebraMap A (FractionRing A)) _
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
      congr 1; congr 1
      have hsp : algebraMap A _ (den i).1 * H.coeff i = algebraMap A _ (num i) := by
        rw [← hden i]; exact IsLocalization.mk'_spec' _ (num i) (den i)
      rw [← Finset.mul_prod_erase S den hi, Submonoid.coe_mul, map_mul,
        mul_comm (algebraMap A _ (den i).1), mul_assoc, hsp, mul_comm, map_mul, Submonoid.coe_finsetProd]
    obtain ⟨s₁, P₁, hP₁⟩ := hclear F₁
    obtain ⟨s₂, Q₁, hQ₁⟩ := hclear G₁
    let P₂ := Polynomial.C s₂.1 * P₁
    let Q₂ := Polynomial.C s₁.1 * Q₁
    have hcross : P₀ * Q₂ = Q₀s.1 * P₂ := Polynomial.map_injective _ hinjA <| by
      change ι (P₀ * Q₂) = ι (Q₀s.1 * P₂)
      have h1 : ι P₂ = Polynomial.C (algebraMap A _ s₂.1) * (Polynomial.C (algebraMap A _ s₁.1) * F₁) := by
        dsimp only [P₂]; rw [map_mul, ← hP₁]; change Polynomial.map _ (Polynomial.C s₂.1) * _ = _; rw [Polynomial.map_C]
      have h2 : ι Q₂ = Polynomial.C (algebraMap A _ s₁.1) * (Polynomial.C (algebraMap A _ s₂.1) * G₁) := by
        dsimp only [Q₂]; rw [map_mul, ← hQ₁]; change Polynomial.map _ (Polynomial.C s₁.1) * _ = _; rw [Polynomial.map_C]
      have hm1 : ι (P₀ * Q₂) = ι P₀ * ι Q₂ := map_mul ι P₀ Q₂
      have hm2 : ι (Q₀s.1 * P₂) = ι Q₀s.1 * ι P₂ := map_mul ι Q₀s.1 P₂
      have hFG : ι P₀ * G₁ = ι Q₀s.1 * F₁ := by
        conv_lhs => rw [hF₁]
        conv_rhs => rw [hG₁]
        ring
      rw [hm1, hm2, h1, h2]
      linear_combination
        Polynomial.C (algebraMap A (FractionRing A) s₁.1) *
          Polynomial.C (algebraMap A (FractionRing A) s₂.1) * hFG
    have hQ₂0 : Q₂ ≠ 0 := fun h0 => by
      have := congr_arg ι h0
      simp only [Q₂, map_mul, ← hQ₁, map_zero] at this
      have hc : ∀ s : nonZeroDivisors A,
          Polynomial.C (algebraMap A (FractionRing A) s.1) ≠ 0 := fun s hs =>
        mem_nonZeroDivisors_iff_ne_zero.mp s.2
          (hinjA (by rw [map_zero]; exact Polynomial.C_injective (by rwa [← Polynomial.C_0] at hs)))
      have hs₁' : ι (Polynomial.C s₁.1) ≠ 0 := by change Polynomial.map _ _ ≠ 0; rw [Polynomial.map_C]; exact hc s₁
      exact hG₁0 ((mul_eq_zero.mp (mul_assoc (ι (Polynomial.C s₁.1)) _ G₁ ▸ this)).resolve_left hs₁' |> mul_eq_zero.mp |>.resolve_left (hc s₂))
    have hξ₂ : ξ = specToFF (Polynomial A) P₂ * (specToFF (Polynomial A) Q₂)⁻¹ := by
      have hQF : specToFF (Polynomial A) Q₀s.1 ≠ 0 := fun h0 =>
        hQ₀ (specToFF_injective _ (h0.trans (map_zero (specToFF _)).symm))
      have hQ₂F : specToFF (Polynomial A) Q₂ ≠ 0 := fun h0 =>
        hQ₂0 (specToFF_injective _ (h0.trans (map_zero (specToFF _)).symm))
      rw [hξ_eq]; apply mul_right_cancel₀ hQF; apply mul_right_cancel₀ hQ₂F
      have hc : specToFF (Polynomial A) P₀ * specToFF (Polynomial A) Q₂ = specToFF (Polynomial A) Q₀s.1 * specToFF (Polynomial A) P₂ := by
        rw [← map_mul, ← map_mul, hcross]
      calc specToFF (Polynomial A) P₀ * (specToFF (Polynomial A) Q₀s.1)⁻¹ *
              specToFF (Polynomial A) Q₀s.1 * specToFF (Polynomial A) Q₂
          = specToFF (Polynomial A) P₀ * specToFF (Polynomial A) Q₂ := by
            rw [inv_mul_cancel_right₀ hQF]
        _ = specToFF (Polynomial A) Q₀s.1 * specToFF (Polynomial A) P₂ := hc
        _ = specToFF (Polynomial A) P₂ * ((specToFF (Polynomial A) Q₂)⁻¹ *
              specToFF (Polynomial A) Q₂) * specToFF (Polynomial A) Q₀s.1 := by
            rw [inv_mul_cancel₀ hQ₂F, mul_one]; ring
        _ = _ := by ring
    obtain ⟨hq, hcoh, hfalse⟩ := poly_horizontal_prime_ord π hπ_irr
    refine hfalse P₂ Q₂ hQ₂0 (by have ho := hord ⟨_, hq⟩ hcoh; rwa [hξ₂] at ho) ?_ ?_
    · change π ∣ ι (Polynomial.C s₁.1 * Q₁)
      rw [map_mul, ← hQ₁]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hπG _) _
    · intro hdvd
      change π ∣ ι (Polynomial.C s₂.1 * P₁) at hdvd
      rw [map_mul, ← hP₁, ← mul_assoc] at hdvd
      have hu : IsUnit (ι (Polynomial.C s₂.1) *
          Polynomial.C (algebraMap A (FractionRing A) s₁.1)) :=
        by change IsUnit (Polynomial.map _ (Polynomial.C s₂.1) * _); rw [Polynomial.map_C]
           exact ((IsLocalization.map_units (FractionRing A) s₂).map Polynomial.C).mul
             ((IsLocalization.map_units (FractionRing A) s₁).map Polynomial.C)
      obtain ⟨invU, hinvU⟩ := hu.exists_right_inv
      exact hπF (by
        have hdv := dvd_mul_of_dvd_left hdvd invU
        rwa [show (ι (Polynomial.C s₂.1) * Polynomial.C (algebraMap A _ s₁.1) * F₁) * invU =
          ((ι (Polynomial.C s₂.1) * Polynomial.C (algebraMap A _ s₁.1)) * invU) * F₁ by ring,
          hinvU, one_mul] at hdv)
  obtain ⟨invG, hinvG⟩ := hG₁_unit.exists_right_inv
  let F : Polynomial (FractionRing A) := F₁ * invG
  have hF_eq : ι P₀ = ι Q₀s.1 * F := by
    calc ι P₀ = g * F₁ := hF₁
      _ = g * F₁ * (G₁ * invG) := by rw [hinvG, mul_one]
      _ = g * G₁ * F := by dsimp [F]; ring
      _ = ι Q₀s.1 * F := by rw [← hG₁]
  -- Step 2: every coeff of F lies in A via vertical primes q_m = Ideal.map C m
  have hcoeff_mem : ∀ i : ℕ, ∃ a : A, algebraMap A (FractionRing A) a = F.coeff i := fun i₀ => by
    let I : Ideal A :=
      { carrier := {b : A | ∃ a : A,
          algebraMap A (FractionRing A) b * F.coeff i₀ = algebraMap A (FractionRing A) a}
        add_mem' := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ =>
          ⟨a₁ + a₂, by rw [map_add, add_mul, h₁, h₂, map_add]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := fun c _ ⟨a, ha⟩ =>
          ⟨c * a, by simp only [smul_eq_mul, map_mul, mul_assoc, ha]⟩ }
    have htop : I = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
      have _ : m.IsPrime := hm.isPrime
      have hm0 : m ≠ ⊥ := fun hb => hnotField <|
        (RingEquiv.quotientBot A).symm.toMulEquiv.isField
          ((Ideal.Quotient.maximal_ideal_iff_isField_quotient ⊥).mp (hb ▸ hm))
      obtain ⟨hq, ϖ, hϖ, hcoh, hdvr, ιm, hcomp, hirr, hunitG⟩ := poly_vertical_prime_dvr m hm hm0
      let Am := Localization.AtPrime m
      let Rq := Localization.AtPrime (Ideal.map Polynomial.C m)
      have _ : IsDiscreteValuationRing Am :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hm0 _
      have hju : ∀ s : m.primeCompl, IsUnit (algebraMap A (FractionRing A) s.1) := fun s =>
        IsLocalization.map_units (FractionRing A) ⟨s.1, m.primeCompl_le_nonZeroDivisors s.2⟩
      let jAm : Am →+* FractionRing A := IsLocalization.lift (S := Am) hju
      have hjcomp : ∀ a : A, jAm (algebraMap A Am a) = algebraMap A (FractionRing A) a :=
        fun a => IsLocalization.lift_eq (S := Am) hju a
      have hsurjK : ∀ c : FractionRing A, ∃ e : ℕ, ∃ z : Am,
          jAm (ϖ ^ e) * c = jAm z := fun c => by
        obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) c
        have hs0 : algebraMap A Am s.1 ≠ 0 := fun h0 =>
          mem_nonZeroDivisors_iff_ne_zero.mp s.2
            (IsLocalization.injective Am m.primeCompl_le_nonZeroDivisors
              (by rw [map_zero]; exact h0))
        obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 hϖ
        obtain ⟨invU, hinvU⟩ := u.isUnit.exists_left_inv
        refine ⟨e, invU * algebraMap A Am a, ?_⟩
        have hs_eq : jAm (algebraMap A Am s.1) = jAm u.val * jAm (ϖ ^ e) := by
          rw [← map_mul, ← hu]
        have hsF : algebraMap A (FractionRing A) s.1 ≠ 0 := fun h0 =>
          mem_nonZeroDivisors_iff_ne_zero.mp s.2 (hinjA (h0.trans (map_zero (algebraMap A _)).symm))
        apply mul_right_cancel₀ hsF
        calc jAm (ϖ ^ e) * IsLocalization.mk' (FractionRing A) a s *
                algebraMap A (FractionRing A) s.1
            = jAm (ϖ ^ e) * jAm (algebraMap A Am a) := by
              rw [mul_assoc, IsLocalization.mk'_spec, hjcomp]
          _ = jAm (invU * u.val) * jAm (algebraMap A Am a) * jAm (ϖ ^ e) := by
              rw [hinvU, map_one, one_mul, mul_comm]
          _ = jAm (invU * algebraMap A Am a) * algebraMap A (FractionRing A) s.1 := by
              rw [← hjcomp s.1, hs_eq, map_mul, map_mul]; ring
      classical
      let S := Finset.range (max F.natDegree i₀ + 1)
      choose eFn zFn hzFn using fun i : ℕ => hsurjK (F.coeff i)
      let E : ℕ := S.sup eFn
      have hclearE : ∃ G : Polynomial Am,
          Polynomial.C (jAm (ϖ ^ E)) * F = Polynomial.map jAm G := by
        refine ⟨∑ i ∈ S, Polynomial.C (ϖ ^ (E - eFn i) * zFn i) * Polynomial.X ^ i, ?_⟩
        conv_lhs => rw [Polynomial.as_sum_range' F (max F.natDegree i₀ + 1) (by omega)]
        rw [Finset.mul_sum, Polynomial.map_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : eFn i ≤ E := Finset.le_sup hi
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
        congr 1; congr 1
        have hE : E = (E - eFn i) + eFn i := by omega
        conv_lhs => rw [hE]
        rw [pow_add, map_mul, mul_assoc, hzFn i, ← map_mul]
      have hmin : ∃ e : ℕ, ∃ G : Polynomial Am,
          Polynomial.C (jAm (ϖ ^ e)) * F = Polynomial.map jAm G := ⟨E, hclearE⟩
      let e₀ := Nat.find hmin
      obtain ⟨G₀, hG₀⟩ := Nat.find_spec hmin
      have he₀ : e₀ = 0 := by
        by_contra hpos
        have h1e : 1 ≤ e₀ := Nat.pos_of_ne_zero hpos
        have hexU : ∃ i, IsUnit (G₀.coeff i) := by
          by_contra hall; push Not at hall
          have hdiv : ∀ i, ∃ c : Am, G₀.coeff i = ϖ * c := fun i => by
            have hmem : G₀.coeff i ∈ Ideal.span {ϖ} := by
              rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
              exact Classical.not_not.mp (mt IsLocalRing.notMem_maximalIdeal.mp (hall i))
            exact Ideal.mem_span_singleton.mp hmem
          choose c hc using hdiv
          let G' : Polynomial Am :=
            ∑ i ∈ Finset.range (G₀.natDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i
          have hGG' : G₀ = Polynomial.C ϖ * G' := by
            conv_lhs => rw [G₀.as_sum_range]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Polynomial.C_mul_X_pow_eq_monomial, hc i, map_mul, mul_assoc]
          have hϖj : jAm ϖ ≠ 0 := fun h0 => by
            obtain ⟨a, s, has⟩ := IsLocalization.exists_mk'_eq m.primeCompl ϖ
            have : jAm (algebraMap A Am a) = 0 := by
              have h1 : algebraMap A Am a = algebraMap A Am s.1 * ϖ := by
                rw [← has, IsLocalization.mk'_spec']
              rw [h1, map_mul, h0, mul_zero]
            rw [hjcomp] at this
            exact hϖ.ne_zero (by rw [← has, hinjA (this.trans (map_zero (algebraMap A (FractionRing A))).symm),
              IsLocalization.mk'_zero])
          refine Nat.find_min hmin (show e₀ - 1 < e₀ by omega) ⟨G', ?_⟩
          apply Polynomial.map_injective (RingHom.id _) Function.injective_id
          ext i
          have hi := congr_arg (fun Q => Q.coeff i) hG₀
          rw [hGG', Polynomial.map_mul, Polynomial.map_C, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul, show Nat.find hmin = 1 + (e₀ - 1) by change e₀ = _; omega, pow_add, pow_one,
            map_mul, mul_assoc] at hi
          have hcancel : jAm (ϖ ^ (e₀ - 1)) * F.coeff i = (Polynomial.map jAm G').coeff i :=
            mul_left_cancel₀ hϖj hi
          simpa only [Polynomial.map_id, Polynomial.coeff_C_mul] using hcancel
        have hGU : IsUnit (ιm G₀) := hunitG G₀ hexU
        -- Now ϖ^e₀ * ι P₀ = ι Q₀s.1 * G₀ in Am[X], apply ιm and compare addVal in Rq!
        have hjinj : Function.Injective jAm := fun x y hxy => by
          obtain ⟨ax, sx, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl x
          obtain ⟨ay, sy, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl y
          rw [IsLocalization.mk'_eq_iff_eq]
          have h1 : jAm (algebraMap A Am sx.1) * jAm (IsLocalization.mk' Am ax sx) =
              jAm (algebraMap A Am ax) := by rw [← map_mul, IsLocalization.mk'_spec']
          have h2 : jAm (algebraMap A Am sy.1) * jAm (IsLocalization.mk' Am ay sy) =
              jAm (algebraMap A Am ay) := by rw [← map_mul, IsLocalization.mk'_spec']
          rw [hjcomp, hjcomp] at h1 h2
          exact congr_arg (algebraMap A Am) (hinjA (by
            rw [map_mul, map_mul, ← h1, ← h2, hxy]; ring))
        have hrelAm : Polynomial.C (ϖ ^ e₀) * Polynomial.map (algebraMap A Am) P₀ =
            Polynomial.map (algebraMap A Am) Q₀s.1 * G₀ :=
          Polynomial.map_injective jAm hjinj (by
            have hmap : ∀ R : Polynomial A,
                Polynomial.map jAm (Polynomial.map (algebraMap A Am) R) = ι R := fun R => by
              rw [Polynomial.map_map]; congr 1; exact RingHom.ext hjcomp
            rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hmap, hmap,
              ← hG₀, hF_eq]; ring)
        have hrelRq := congr_arg ιm hrelAm
        rw [map_mul, map_mul, hcomp, hcomp, map_pow, map_pow] at hrelRq
        let pPt : PrimeSpectrum (Polynomial A) := ⟨Ideal.map Polynomial.C m, hq⟩
        have hv := congr_arg (IsDiscreteValuationRing.addVal Rq) hrelRq
        rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
          IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hirr,
          nsmul_eq_mul, mul_one,
          show IsDiscreteValuationRing.addVal Rq (ιm G₀) = 0 from
            hGU.unit_spec ▸ IsDiscreteValuationRing.addVal_eq_zero_of_unit hGU.unit,
          add_zero] at hv
        have hord_ge := hord pPt hcoh
        have hPF : specToFF (Polynomial A) P₀ ≠ 0 := fun h0 =>
          hP₀ (specToFF_injective _ (h0.trans (map_zero (specToFF _)).symm))
        have hQF : specToFF (Polynomial A) Q₀s.1 ≠ 0 := fun h0 =>
          hQ₀ (specToFF_injective _ (h0.trans (map_zero (specToFF _)).symm))
        have : IsIntegral (Spec (CommRingCat.of (Polynomial A))) := this
        have : Nonempty ↥(⊤ : (Spec (CommRingCat.of (Polynomial A))).Opens) := specTopNE (Polynomial A)
        let pS : Spec (CommRingCat.of (Polynomial A)) := pPt
        have hsum : Scheme.ord (specToFF (Polynomial A) Q₀s.1) pS +
            Scheme.ord ((specToFF (Polynomial A) Q₀s.1)⁻¹) pS = 0 := by
          rw [← Scheme.ord_mul hQF (inv_ne_zero hQF), mul_inv_cancel₀ hQF,
            ← map_one (@Scheme.germToFunctionField (Spec (CommRingCat.of (Polynomial A))) (specIrr _) ⊤ (specTopNE _)).hom]
          exact @Scheme.ord_of_isUnit (Spec (CommRingCat.of (Polynomial A)))
            (isIntegral_spec_of_isDomain _) _ ⊤ (specTopNE _) 1 isUnit_one pS trivial
        change 0 ≤ Scheme.ord ξ pS at hord_ge
        rw [hξ_eq, Scheme.ord_mul hPF (inv_ne_zero hQF),
          ord_spec_eq_addVal pPt hcoh hP₀] at hord_ge
        rw [ord_spec_eq_addVal pPt hcoh hQ₀] at hsum
        have hPt : IsDiscreteValuationRing.addVal Rq (algebraMap _ Rq P₀) ≠ ⊤ :=
          IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr fun h0 =>
            hP₀ (IsLocalization.injective Rq pPt.asIdeal.primeCompl_le_nonZeroDivisors (by rw [map_zero]; exact h0))
        obtain ⟨vP, hvP⟩ := WithTop.ne_top_iff_exists.mp hPt
        rw [← hvP] at hv hord_ge
        have hvQ : IsDiscreteValuationRing.addVal Rq (algebraMap _ Rq Q₀s.1) =
            ((e₀ + vP : ℕ) : ℕ∞) := by rw [← hv]; norm_cast
        rw [hvQ] at hsum
        have h1 : (vP : ℤ) + Scheme.ord ((specToFF (Polynomial A) Q₀s.1)⁻¹) pPt ≥ 0 := hord_ge
        have h2 : ((e₀ + vP : ℕ) : ℤ) + Scheme.ord ((specToFF (Polynomial A) Q₀s.1)⁻¹) pPt = 0 :=
          hsum
        omega
      change Polynomial.C (jAm (ϖ ^ e₀)) * F = Polynomial.map jAm G₀ at hG₀
      rw [he₀, pow_zero, map_one, map_one, one_mul] at hG₀
      have hci : F.coeff i₀ = jAm (G₀.coeff i₀) := by
        simpa using congr_arg (fun Q => Q.coeff i₀) hG₀
      obtain ⟨a, s, has⟩ := IsLocalization.exists_mk'_eq m.primeCompl (G₀.coeff i₀)
      exact s.2 (hIm ⟨a, by
        rw [hci, ← has, ← hjcomp s.1, ← hjcomp a, ← map_mul, IsLocalization.mk'_spec']⟩)
    obtain ⟨a, ha⟩ := (Ideal.eq_top_iff_one I).mp htop
    exact ⟨a, by simpa using ha.symm⟩
  choose aFn haFn using hcoeff_mem
  let P : Polynomial A := ∑ i ∈ Finset.range (F.natDegree + 1),
    Polynomial.C (aFn i) * Polynomial.X ^ i
  have hιP : ι P = F := by
    conv_rhs => rw [F.as_sum_range]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    change Polynomial.map (algebraMap A (FractionRing A)) _ = _
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, haFn i]
  have hPQ : P₀ = Q₀s.1 * P := Polynomial.map_injective _ hinjA
    (by change ι P₀ = ι (Q₀s.1 * P); rw [map_mul, hιP, hF_eq])
  refine ⟨P, ?_⟩
  rw [hξ_eq, hPQ, map_mul, mul_comm (specToFF _ Q₀s.1), mul_assoc,
    mul_inv_cancel₀ (fun h0 => hQ₀ (specToFF_injective _ (h0.trans (map_zero (specToFF _)).symm))), mul_one]

lemma mem_away_of_ord_nonneg {A : Type u} [CommRing A] [IsDedekindDomain A]
    (hnotField : ¬ IsField A) {H : Polynomial A} (hH0 : H ≠ 0)
    {ξ : (Spec (CommRingCat.of (Polynomial A))).functionField} (hξ0 : ξ ≠ 0)
    (hord : ∀ q : PrimeSpectrum (Polynomial A), H ∉ q.asIdeal →
      Order.coheight (specPt q) = 1 →
      have : IsIntegral (Spec (CommRingCat.of (Polynomial A))) :=
        isIntegral_spec_of_isDomain (Polynomial A)
      0 ≤ Scheme.ord ξ (q : Spec (CommRingCat.of (Polynomial A)))) :
    ∃ (N : ℕ) (P : Polynomial A),
      specToFF (Polynomial A) (H ^ N) * ξ = specToFF (Polynomial A) P := by
  classical
  let _ : Algebra (Polynomial A) (Polynomial (FractionRing A)) :=
    (Polynomial.mapRingHom (algebraMap A (FractionRing A))).toAlgebra
  classical
  have : IsIntegral (Spec (CommRingCat.of (Polynomial A))) :=
    isIntegral_spec_of_isDomain (Polynomial A)
  let K := (Spec (CommRingCat.of (Polynomial A))).functionField
  let _ : Algebra (Polynomial A) K := (specToFF (Polynomial A)).toAlgebra
  have _ : IsFractionRing (Polynomial A) K := specToFF_isFractionRing (Polynomial A)
  obtain ⟨P₀, Q₀s, hmk⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (Polynomial A)) ξ
  have hQ₀ : (Q₀s : Polynomial A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp Q₀s.2
  have hQF : specToFF (Polynomial A) Q₀s.1 ≠ 0 := fun h0 =>
    hQ₀ (specToFF_injective _ (h0.trans (map_zero (specToFF _)).symm))
  have hξ_eq : ξ = specToFF (Polynomial A) P₀ * (specToFF (Polynomial A) Q₀s.1)⁻¹ :=
    mul_right_cancel₀ hQF (by
      rw [inv_mul_cancel_right₀ hQF, ← hmk]; exact IsLocalization.mk'_spec _ P₀ Q₀s)
  have hP₀ : P₀ ≠ 0 := fun h0 => hξ0 (by simp [hξ_eq, h0])
  have hHF : specToFF (Polynomial A) H ≠ 0 := fun h0 =>
    hH0 (specToFF_injective _ (h0.trans (map_zero (specToFF _)).symm))
  -- Prove there are only finitely many height-1 primes q of A[X] with H ∈ q:
  -- horizontal ones divide map H in Frac(A)[X]; vertical ones have q ∩ A dividing content(H) ≠ ⊥!
  let ι : Polynomial A →+* Polynomial (FractionRing A) :=
    Polynomial.mapRingHom (algebraMap A (FractionRing A))
  have hinjA : Function.Injective (algebraMap A (FractionRing A)) :=
    IsFractionRing.injective A (FractionRing A)
  have hιH0 : ι H ≠ 0 := fun h0 =>
    hH0 (Polynomial.map_injective _ hinjA (h0.trans (Polynomial.map_zero _).symm))
  let badSet : Set (PrimeSpectrum (Polynomial A)) :=
    {q | H ∈ q.asIdeal ∧ Order.coheight (specPt q) = 1}
  have hfin : badSet.Finite := by
    let badH : Set (PrimeSpectrum (Polynomial A)) :=
      {q ∈ badSet | q.asIdeal.comap Polynomial.C = ⊥}
    let badV : Set (PrimeSpectrum (Polynomial A)) :=
      {q ∈ badSet | q.asIdeal.comap Polynomial.C ≠ ⊥}
    have hunion : badSet = badH ∪ badV := by
      ext q; exact ⟨fun h => (eq_or_ne (q.asIdeal.comap Polynomial.C) ⊥).elim
        (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩),
        fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1)⟩
    rw [hunion]; refine Set.Finite.union ?_ ?_
    · -- Horizontal primes: localize at M = C '' (A \ {0}) to get distinct normalized factors of ι H
      let M : Submonoid (Polynomial A) := (nonZeroDivisors A).map Polynomial.C
      classical
      let snm : StrongNormalizationMonoid (Polynomial (FractionRing A)) :=
        Classical.choice UniqueFactorizationMonoid.instNonemptyStrongNormalizationMonoid
      let _ : NormalizationMonoid (Polynomial (FractionRing A)) := snm.toNormalizationMonoid
      let facSet : Finset (Polynomial (FractionRing A)) :=
        (UniqueFactorizationMonoid.normalizedFactors (ι H)).toFinset
      have hmapH : ∀ q : badH, ∃ π ∈ facSet, q.1.asIdeal = (Ideal.span {π}).comap ι := fun ⟨q, hq⟩ => by
        have hdisj : Disjoint (M : Set (Polynomial A)) (q.asIdeal : Set (Polynomial A)) :=
          Set.disjoint_left.mpr fun _ ⟨a, ha, he⟩ hmem => by
            subst he
            have ha0 : a ∈ (⊥ : Ideal A) := hq.2 ▸ hmem
            exact mem_nonZeroDivisors_iff_ne_zero.mp ha (Ideal.mem_bot.mp ha0)
        let _ : Algebra (Polynomial A) (Polynomial (FractionRing A)) := ι.toAlgebra
        have _ : IsScalarTower A (Polynomial A) (Polynomial (FractionRing A)) :=
          IsScalarTower.of_algebraMap_eq fun a =>
            (Polynomial.map_C (f := algebraMap A (FractionRing A))).symm
        have _ : IsLocalization M (Polynomial (FractionRing A)) :=
          Polynomial.isLocalization (nonZeroDivisors A) (FractionRing A)
        let qK : Ideal (Polynomial (FractionRing A)) := Ideal.map ι q.asIdeal
        have hqKp : qK.IsPrime :=
          IsLocalization.isPrime_of_isPrime_disjoint M _ q.asIdeal q.isPrime hdisj
        have hcomap : qK.comap ι = q.asIdeal :=
          IsLocalization.under_map_of_isPrime_disjoint M _ q.isPrime hdisj
        obtain ⟨π₀, hπ₀⟩ := (@IsPrincipalIdealRing.principal (Polynomial (FractionRing A)) _ _ qK).principal
        have hπ₀0 : π₀ ≠ 0 := fun h0 => by
          have : H ∈ q.asIdeal := hq.1.1
          rw [← hcomap, Ideal.mem_comap, hπ₀, h0, Submodule.span_zero_singleton, Submodule.mem_bot] at this
          exact hιH0 this
        have hπ₀' : qK = Ideal.span {π₀} := hπ₀
        have hπ₀_irr : Irreducible π₀ :=
          _root_.irreducible_iff_prime.mpr
            ((Ideal.span_singleton_prime hπ₀0).mp (by rwa [hπ₀'] at hqKp))
        have hπ₀H : π₀ ∣ ι H := Ideal.mem_span_singleton.mp
          (by rw [← hπ₀']; exact Ideal.mem_map_of_mem ι hq.1.1)
        obtain ⟨π, hπ_nf, hassoc⟩ :=
          UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hιH0 hπ₀_irr hπ₀H
        have hspan : Ideal.span {π} = qK := by
          rw [hπ₀']; exact Ideal.span_singleton_eq_span_singleton.mpr hassoc.symm
        have hπ_mem : π ∈ facSet := Multiset.mem_toFinset.mpr hπ_nf
        exact ⟨π, hπ_mem, by rw [hspan, hcomap]⟩
      choose πFn hπmem hπeq using hmapH
      have hinj : Function.Injective (fun q : badH => (⟨πFn q, hπmem q⟩ : ↥facSet)) :=
        fun q₁ q₂ he => Subtype.ext <| PrimeSpectrum.ext <| by
          have : πFn q₁ = πFn q₂ := congr_arg Subtype.val he
          rw [hπeq q₁, hπeq q₂, this]
      exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)
    · -- Vertical primes: q ∩ A is a HeightOneSpectrum of A dividing content ideal I_H ≠ ⊥
      let IH : Ideal A := Ideal.span (Set.range H.coeff)
      have hIH0 : IH ≠ 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp (show H.coeff ≠ 0 from fun h =>
          hH0 (Polynomial.ext fun j => congr_fun h j))
        intro h0; have : H.coeff i ∈ (⊥ : Ideal A) := by change _ ∈ (0 : Ideal A); rw [← h0]; exact Ideal.subset_span ⟨i, rfl⟩
        exact hi (Ideal.mem_bot.mp this)
      have hfinA := Ideal.finite_factors hIH0
      let toV : badV → {v : IsDedekindDomain.HeightOneSpectrum A | v.asIdeal ∣ IH} :=
        fun ⟨q, hq⟩ =>
          let pA : Ideal A := q.asIdeal.comap Polynomial.C
          have hpAp : pA.IsPrime := q.isPrime.comap Polynomial.C
          have hpA0 : pA ≠ ⊥ := hq.2
          have hle : IH ≤ pA := by
            rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
            have hpmax : pA.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hpA0 hpAp
            obtain ⟨hqm, _, _, _, _, _, _, _, _⟩ := poly_vertical_prime_dvr pA hpmax hq.2
            have hqm_le : Ideal.map Polynomial.C pA ≤ q.asIdeal :=
              Ideal.map_le_iff_le_comap.mpr le_rfl
            have hqm_eq : Ideal.map Polynomial.C pA = q.asIdeal := by
              by_contra hne
              let qmPt : PrimeSpectrum (Polynomial A) := ⟨Ideal.map Polynomial.C pA, hqm⟩
              have hlt : qmPt < q := lt_of_le_of_ne hqm_le (fun h => hne (congr_arg PrimeSpectrum.asIdeal h))
              have hbm : (⊥ : PrimeSpectrum (Polynomial A)) < qmPt :=
                lt_of_le_of_ne bot_le fun hb => hpA0 <| le_antisymm (fun a ha => by
                  have : Polynomial.C a ∈ (⊥ : Ideal (Polynomial A)) :=
                    by rw [← show qmPt.asIdeal = ⊥ from congr_arg PrimeSpectrum.asIdeal hb.symm]; exact Ideal.mem_map_of_mem Polynomial.C ha
                  rw [Ideal.mem_bot] at this
                  exact Ideal.mem_bot.mpr (Polynomial.C_injective (by rwa [Polynomial.C_0])))
                  bot_le
              have h2 : (2 : ℕ∞) ≤ q.asIdeal.height := by
                rw [PrimeSpectrum.height_eq_orderHeight q]
                exact (ENat.add_one_le_iff ENat.one_ne_top).mpr
                  (Order.one_lt_height_iff.mpr ⟨qmPt, (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial A)), hbm, hlt⟩)
              rw [spec_prime_height_eq_coheight q, hq.1.2] at h2
              exact absurd h2 (by norm_num)
            have hHqm : H ∈ Ideal.map Polynomial.C pA := hqm_eq.symm ▸ hq.1.1
            have : Polynomial.map (Ideal.Quotient.mk pA) H = 0 := by
              refine Submodule.span_induction
                (fun _ ⟨a, ha, he⟩ => by
                  subst he; simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha])
                (by simp)
                (fun _ _ _ _ h1 h2 => by rw [Polynomial.map_add, h1, h2, add_zero])
                (fun Q _ _ h1 => by rw [smul_eq_mul, Polynomial.map_mul, h1, mul_zero]) hHqm
            exact Ideal.Quotient.eq_zero_iff_mem.mp
              (by simpa using congr_arg (fun Q => Q.coeff i) this)
          ⟨⟨pA, hpAp, hpA0⟩, Ideal.dvd_iff_le.mpr hle⟩
      have hinjV : Function.Injective toV := fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ he => by
        have hp_eq : q₁.asIdeal.comap Polynomial.C = q₂.asIdeal.comap Polynomial.C :=
          congr_arg (fun x => x.1.asIdeal) he
        have heq_map : ∀ (q : PrimeSpectrum (Polynomial A)) (hq : q ∈ badV),
            Ideal.map Polynomial.C (q.asIdeal.comap Polynomial.C) = q.asIdeal := fun q hq => by
          let pA := q.asIdeal.comap Polynomial.C
          have hpmax : pA.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq.2 (q.isPrime.comap Polynomial.C)
          obtain ⟨hqm, _, _, _, _, _, _, _, _⟩ := poly_vertical_prime_dvr pA hpmax hq.2
          by_contra hne
          let qmPt : PrimeSpectrum (Polynomial A) := ⟨Ideal.map Polynomial.C pA, hqm⟩
          have hlt : qmPt < q := lt_of_le_of_ne (Ideal.map_le_iff_le_comap.mpr le_rfl)
            (fun h => hne (congr_arg PrimeSpectrum.asIdeal h))
          have hbm : (⊥ : PrimeSpectrum (Polynomial A)) < qmPt :=
            lt_of_le_of_ne bot_le fun hb => hq.2 <| le_antisymm (fun a ha => by
              have : Polynomial.C a ∈ (⊥ : Ideal (Polynomial A)) :=
                by rw [← show qmPt.asIdeal = ⊥ from congr_arg PrimeSpectrum.asIdeal hb.symm]; exact Ideal.mem_map_of_mem Polynomial.C ha
              exact Ideal.mem_bot.mpr (Polynomial.C_injective (by rw [Polynomial.C_0]; exact Ideal.mem_bot.mp this))) bot_le
          have h2 : (2 : ℕ∞) ≤ q.asIdeal.height := by
            rw [PrimeSpectrum.height_eq_orderHeight q]
            exact (ENat.add_one_le_iff ENat.one_ne_top).mpr
              (Order.one_lt_height_iff.mpr ⟨qmPt, (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial A)), hbm, hlt⟩)
          rw [spec_prime_height_eq_coheight q, hq.1.2] at h2
          exact absurd h2 (by norm_num)
        exact Subtype.ext (PrimeSpectrum.ext (by
          rw [← heq_map q₁ hq₁, ← heq_map q₂ hq₂, hp_eq]))
      have _ : Finite ↥{v : IsDedekindDomain.HeightOneSpectrum A | v.asIdeal ∣ IH} :=
        Set.finite_coe_iff.mpr hfinA
      exact Set.finite_coe_iff.mp (Finite.of_injective toV hinjV)
  let N : ℕ := hfin.toFinset.sup fun q => (-Scheme.ord ξ (specPt q)).toNat
  have hHN0 : specToFF (Polynomial A) (H ^ N) * ξ ≠ 0 :=
    mul_ne_zero (by rw [map_pow]; exact pow_ne_zero N hHF) hξ0
  suffices hmem : ∃ P : Polynomial A, specToFF (Polynomial A) P = specToFF (Polynomial A) (H ^ N) * ξ by
    obtain ⟨P, hP⟩ := hmem; exact ⟨N, P, hP.symm⟩
  refine mem_poly_of_ord_nonneg hnotField hHN0 fun q hq => ?_
  let qS := specPt q
  have _ : IsIntegral (Spec (CommRingCat.of (Polynomial A))) := isIntegral_spec_of_isDomain _
  have hordH_nonneg : 0 ≤ Scheme.ord (specToFF (Polynomial A) H) qS :=
    ord_germ_nonneg (X := Spec (CommRingCat.of (Polynomial A))) ⊤ (specTopNE (Polynomial A))
      (s := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv H)
      (fun h0 => hH0 (by
        have h1 := congr_arg (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).hom.hom h0
        have h1' := h1.trans (map_zero (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).hom.hom)
        change ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv ≫
          (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).hom) H = 0 at h1'
        rwa [Iso.inv_hom_id] at h1'))
      (x := qS) trivial
  have hpow_ord : ∀ n : ℕ, Scheme.ord (specToFF (Polynomial A) (H ^ n)) qS =
      (n : ℤ) * Scheme.ord (specToFF (Polynomial A) H) qS := fun n => by
    induction n with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul, map_one,
        ← map_one (@Scheme.germToFunctionField (Spec (CommRingCat.of (Polynomial A))) (specIrr _) ⊤ (specTopNE _)).hom]
      exact @Scheme.ord_of_isUnit (Spec (CommRingCat.of (Polynomial A)))
        (isIntegral_spec_of_isDomain _) _ ⊤ (specTopNE _) 1 isUnit_one qS trivial
    | succ n ih =>
      rw [pow_succ, map_mul, Scheme.ord_mul (by rw [map_pow]; exact pow_ne_zero n hHF) hHF, ih]
      push_cast; ring
  change 0 ≤ Scheme.ord (specToFF (Polynomial A) (H ^ N) * ξ) qS
  rw [Scheme.ord_mul (by rw [map_pow]; exact pow_ne_zero N hHF) hξ0, hpow_ord]
  by_cases hHq : H ∈ q.asIdeal
  · have hqbad : q ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hHq, hq⟩
    have hNge : (-Scheme.ord ξ qS).toNat ≤ N :=
      Finset.le_sup (f := fun r : PrimeSpectrum (Polynomial A) => (-Scheme.ord ξ (specPt r)).toNat) hqbad
    have hordH_pos : 1 ≤ Scheme.ord (specToFF (Polynomial A) H) qS := by
      suffices hne0 : Scheme.ord (specToFF (Polynomial A) H) qS ≠ 0 by omega
      intro h0
      rw [Scheme.ord_eq_iff hq hHF, ofAdd_zero] at h0
      let X : Scheme.{u} := Spec (CommRingCat.of (Polynomial A))
      have _ : IsIntegral X := isIntegral_spec_of_isDomain _
      let _ : Algebra (X.presheaf.stalk qS) X.functionField :=
        @stalkFunctionFieldAlgebra X (specIrr _) qS
      have _ : Ring.KrullDimLE 1 (X.presheaf.stalk qS) := krullDimLE_of_coheight_le hq.le
      let g : X.presheaf.stalk qS :=
        X.presheaf.germ (⊤ : X.Opens) qS trivial
          ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv H)
      have hgk : algebraMap (X.presheaf.stalk qS) X.functionField g = specToFF (Polynomial A) H :=
        @Scheme.algebraMap_germ_eq_germToFunctionField X (specIrr _) ⊤ (specTopNE _)
          qS trivial ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv H)
      have hg0 : g ≠ 0 := fun hg => hHF (by rw [← hgk, hg, map_zero])
      have hord1 : Ring.ordFrac (X.presheaf.stalk qS)
          (algebraMap (X.presheaf.stalk qS) X.functionField g) = 1 := by
        rw [hgk]; exact h0
      rw [Ring.ordFrac_eq_ord (X.presheaf.stalk qS) hg0] at hord1
      have hlen0 : Ring.ord (X.presheaf.stalk qS) g = 0 := by
        have hg_nzd := mem_nonZeroDivisors_iff_ne_zero.mpr hg0
        obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hg_nzd)
        have htoAdd : (l : ℤ) = 0 := congr_arg Multiplicative.toAdd
          (WithZero.coe_injective
            ((Ring.ordMonoidWithZeroHom_eq_coe _ hg_nzd hl.symm).symm.trans hord1))
        have hl0 : l = 0 := Int.ofNat.inj htoAdd
        rw [← hl, hl0]; rfl
      have hgU : IsUnit g := by
        rw [Ring.ord, Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff,
          Ideal.span_singleton_eq_top] at hlen0
        exact hlen0
      have _ : IsLocalization.AtPrime
          ((Spec.structureSheaf (Polynomial A)).presheaf.stalk q) q.asIdeal :=
        StructureSheaf.IsLocalization.to_stalk (Polynomial A) q
      have hgU' : IsUnit (algebraMap (Polynomial A)
          ((Spec.structureSheaf (Polynomial A)).presheaf.stalk q) H) := by
        have heq_g : algebraMap (Polynomial A)
            ((Spec.structureSheaf (Polynomial A)).presheaf.stalk q) H = g :=
          (congr_arg (fun m => m H)
            (StructureSheaf.algebraMap_germ (R := Polynomial A) ⊤ q trivial)).symm
        exact heq_g.symm ▸ hgU
      exact ((IsLocalization.AtPrime.isUnit_to_map_iff
        ((Spec.structureSheaf (Polynomial A)).presheaf.stalk q) q.asIdeal H).mp hgU') hHq
    have hmul_ge : (N : ℤ) ≤ (N : ℤ) * Scheme.ord (specToFF (Polynomial A) H) qS :=
      le_mul_of_one_le_right (Nat.cast_nonneg N) hordH_pos
    omega
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg N) hordH_nonneg) (hord q hHq hq)

lemma not_isField_A₂ (k : Type u) [Field k] [CharZero k] : ¬ IsField (A₂ k) := fun hf => by
  have hker : augA₂ k (xA₂ k) = 0 := MvPolynomial.eval_X 0
  obtain ⟨inv, hinv⟩ := hf.mul_inv_cancel (xA₂_ne_zero k)
  have := congr_arg (augA₂ k) hinv
  rw [map_mul, hker, zero_mul, map_one] at this
  exact zero_ne_one this

lemma not_isField_A₁ (k : Type u) [Field k] [CharZero k] : ¬ IsField (A₁ k) := fun hf => by
  obtain ⟨inv, hinv⟩ := hf.mul_inv_cancel (uA₁_ne_zero k)
  exact (mO_isMaximal k).ne_top ((Ideal.eq_top_iff_one _).mpr <| by
    rw [← hinv, mO_eq_span_u]; exact Ideal.mem_span_singleton.mpr ⟨inv, rfl⟩)

lemma section_on_jMor_basicOpen {R : Type u} [CommRing R] [IsDomain R]
    {S : Scheme.{u}} [IsIntegral S] (j : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion j]
    (H P : R) (N : ℕ) {τ : S.functionField}
    (hτ : (ffOpenEquiv j).symm (specToFF R (H ^ N)) * τ = (ffOpenEquiv j).symm (specToFF R P))
    (W : S.Opens) (hW : W ≤ j ''ᵁ PrimeSpectrum.basicOpen H) (hne : Nonempty ↥W) :
    have : IsIntegral (Spec (CommRingCat.of R)) := isIntegral_spec_of_isDomain R
    ∃ s : Γ(S, W), @Scheme.germToFunctionField S _ W hne s = τ := by
  have : IsIntegral (Spec (CommRingCat.of R)) := isIntegral_spec_of_isDomain R
  let W₀ : S.Opens := j ''ᵁ PrimeSpectrum.basicOpen H
  have hne₀ : Nonempty ↥W₀ := let ⟨⟨x, hx⟩⟩ := hne; ⟨⟨x, hW hx⟩⟩
  have hH0 : H ≠ 0 := fun h0 => by
    obtain ⟨⟨_, q, hq, _⟩⟩ := hne₀; exact hq (h0 ▸ q.asIdeal.zero_mem)
  have hHNF : (ffOpenEquiv j).symm (specToFF R (H ^ N)) ≠ 0 := fun h0 =>
    pow_ne_zero N hH0 (specToFF_injective R
      (((ffOpenEquiv j).symm.injective (by rw [map_zero]; exact h0)).trans (map_zero _).symm))
  obtain ⟨uH, huH⟩ := unit_on_jMor_basicOpen j H (H ^ 2) 1 (mul_one _) W₀ rfl hne₀
  have hHF : (ffOpenEquiv j).symm (specToFF R H) ≠ 0 := fun h0 =>
    hH0 (specToFF_injective R
      (((ffOpenEquiv j).symm.injective (by rw [map_zero]; exact h0)).trans (map_zero _).symm))
  have huH_eq : @Scheme.germToFunctionField S _ W₀ hne₀ uH.val =
      (ffOpenEquiv j).symm (specToFF R H) := by
    rw [huH, map_pow, map_pow, sq, mul_assoc, mul_inv_cancel₀ hHF, mul_one]
  -- Lift P to Γ(S, W₀) via isoOfRangeEq
  let D : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen H
  let eDW : D.toScheme ≅ W₀.toScheme :=
    IsOpenImmersion.isoOfRangeEq (D.ι ≫ j) W₀.ι (by
      rw [Scheme.Opens.range_ι]; ext x
      exact ⟨fun ⟨q, hq⟩ => ⟨q.1, q.2, hq⟩, fun ⟨q, hq, hx⟩ => ⟨⟨q, hq⟩, hx⟩⟩)
  let ringEq : Γ(S, W₀) ≃+* Γ(Spec (CommRingCat.of R), D) :=
    (W₀.topIso.symm ≪≫ (Scheme.Γ.mapIso eDW.symm.op).symm ≪≫ D.topIso).commRingCatIsoToRingEquiv
  let sPD : Γ(Spec (CommRingCat.of R), D) :=
    (Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso _).inv P)
  let sPW₀ : Γ(S, W₀) := ringEq.symm sPD
  have hsP_germ : @Scheme.germToFunctionField S _ W₀ hne₀ sPW₀ =
      (ffOpenEquiv j).symm (specToFF R P) := by
    apply (ffOpenEquiv j).injective
    rw [RingEquiv.apply_symm_apply]
    have hpre : j ⁻¹ᵁ W₀ = D := by
      ext q; exact ⟨fun ⟨q', hq', he⟩ => j.isOpenEmbedding.injective he ▸ hq',
        fun hq => ⟨q, hq, rfl⟩⟩
    have hneD : Nonempty ↥D := by
      obtain ⟨⟨_, q, hq, _⟩⟩ := hne₀; exact ⟨⟨q, hq⟩⟩
    have h1 := functionFieldPullback_germ j (openImmersion_genericPoint j) W₀ hne₀
      (hpre ▸ hneD) sPW₀
    change ffOpenEquiv j _ = _ at h1; rw [h1]
    have hefac : eDW.hom ≫ W₀.ι = D.ι ≫ j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have hres : (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op (j.app W₀ sPW₀) =
        sPD := by
      have hcomm : j.app W₀ ≫ (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op =
          W₀.topIso.inv ≫ eDW.hom.appTop ≫ D.topIso.hom := by
        rw [← cancel_mono D.topIso.inv, Category.assoc, Category.assoc, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
        have hw : W₀.topIso.inv = W₀.ι.appLE W₀ ⊤ (by simp) := by
          rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]; rfl
        have hd : D.topIso.inv = D.ι.appLE D ⊤ (by simp) := by
          rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]; rfl
        have he₁ : (⊤ : D.toScheme.Opens) ≤ eDW.hom ⁻¹ᵁ ⊤ := fun _ _ => trivial
        have hlhs : W₀.topIso.inv ≫ eDW.hom.appTop =
            (eDW.hom ≫ W₀.ι).appLE W₀ ⊤ (fun x _ => (eDW.hom.base x).2) := by
          rw [hw]
          exact (congr_arg (W₀.ι.appLE W₀ ⊤ _ ≫ ·) eDW.hom.app_eq_appLE).trans
            (Scheme.Hom.appLE_comp_appLE eDW.hom W₀.ι W₀ ⊤ ⊤ _ he₁)
        have hrhs : j.app W₀ ≫ (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre.symm).op ≫
            D.topIso.inv = (D.ι ≫ j).appLE W₀ ⊤ (fun x _ => by
              exact (hpre.symm ▸ x.2 : x.1 ∈ j ⁻¹ᵁ W₀)) := by
          rw [hd, Scheme.Hom.map_appLE, j.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
        rw [hlhs, hrhs]
        exact (appLE_congr_hom hefac W₀ ⊤ _ _).symm
      exact (congr_arg (fun m => m sPW₀) hcomm).trans (ringEq.apply_symm_apply sPD)
    have h1' := @germToFunctionField_res (Spec (CommRingCat.of R)) (isIntegral_spec_of_isDomain R)
      (j ⁻¹ᵁ W₀) D (eqToHom hpre.symm) (hpre ▸ hneD) hneD (j.app W₀ sPW₀)
    rw [hres] at h1'; rw [← h1']
    exact @germToFunctionField_res (Spec (CommRingCat.of R)) (isIntegral_spec_of_isDomain R)
      ⊤ D (homOfLE le_top) (specTopNE R) hneD ((Scheme.ΓSpecIso _).inv P)
  let s₀ : Γ(S, W₀) := sPW₀ * ((uH ^ N)⁻¹).val
  have hs₀ : @Scheme.germToFunctionField S _ W₀ hne₀ s₀ = τ := by
    apply mul_left_cancel₀ hHNF
    rw [hτ, ← hsP_germ]
    have huN : @Scheme.germToFunctionField S _ W₀ hne₀ (uH ^ N).val =
        (ffOpenEquiv j).symm (specToFF R (H ^ N)) := by
      rw [Units.val_pow_eq_pow_val, map_pow, huH_eq, map_pow, map_pow]
    rw [← huN]; dsimp only [s₀]
    rw [map_mul, show @Scheme.germToFunctionField S _ W₀ hne₀ (uH ^ N).val *
        (@Scheme.germToFunctionField S _ W₀ hne₀ sPW₀ *
          @Scheme.germToFunctionField S _ W₀ hne₀ ((uH ^ N)⁻¹).val) =
      @Scheme.germToFunctionField S _ W₀ hne₀ sPW₀ *
        (@Scheme.germToFunctionField S _ W₀ hne₀ (uH ^ N).val *
          @Scheme.germToFunctionField S _ W₀ hne₀ ((uH ^ N)⁻¹).val) by ring,
      ← map_mul, Units.mul_inv, map_one, mul_one]
  refine ⟨S.presheaf.map (homOfLE hW).op s₀, ?_⟩
  rw [germToFunctionField_res (homOfLE hW) hne₀ hne s₀, hs₀]

lemma glue_sections_of_same_germ {X : Scheme.{u}} [IsIntegral X]
    {ι : Type u} (V : ι → X.Opens) (W : X.Opens) (hcov : (⨆ a, V a) = W) (hneW : Nonempty ↥W)
    (τ : X.functionField)
    (hs : ∀ (a : ι) (ha : Nonempty ↥(V a)),
      ∃ s : Γ(X, V a), @Scheme.germToFunctionField X _ (V a) ha s = τ) :
    ∃ s : Γ(X, W), @Scheme.germToFunctionField X _ W hneW s = τ := by
  classical
  let sf : ∀ a : ι, Γ(X, V a) := fun a =>
    if ha : Nonempty ↥(V a) then Classical.choose (hs a ha) else 0
  have hsf : ∀ (a : ι) (ha : Nonempty ↥(V a)),
      @Scheme.germToFunctionField X _ (V a) ha (sf a) = τ := fun a ha => by
    simp only [sf, dif_pos ha]; exact Classical.choose_spec (hs a ha)
  have hcompat : ∀ a b : ι,
      X.presheaf.map (homOfLE inf_le_left).op (sf a) =
        X.presheaf.map (homOfLE inf_le_right).op (sf b) := fun a b => by
    by_cases hab : Nonempty ↥(V a ⊓ V b)
    · have ha : Nonempty ↥(V a) := let ⟨⟨x, hx⟩⟩ := hab; ⟨⟨x, hx.1⟩⟩
      have hb : Nonempty ↥(V b) := let ⟨⟨x, hx⟩⟩ := hab; ⟨⟨x, hx.2⟩⟩
      apply @Scheme.germToFunctionField_injective X _ (V a ⊓ V b) hab
      rw [germToFunctionField_res (X := X) (homOfLE inf_le_left) ha hab (sf a),
        germToFunctionField_res (X := X) (homOfLE inf_le_right) hb hab (sf b),
        hsf a ha, hsf b hb]
    · have hemp : V a ⊓ V b = ⊥ := eq_bot_iff.mpr fun x hx => (hab ⟨⟨x, hx⟩⟩).elim
      have _ : Subsingleton Γ(X, V a ⊓ V b) :=
        CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hemp)
      exact Subsingleton.elim _ _
  have hle : ∀ a : ι, V a ≤ W := fun a => hcov ▸ le_iSup V a
  obtain ⟨gl, hgl, _⟩ := X.sheaf.existsUnique_gluing' V W (fun a => homOfLE (hle a))
    (hcov.symm.le) sf hcompat
  obtain ⟨⟨x₀, hx₀⟩⟩ := hneW
  obtain ⟨a₀, ha₀⟩ := Opens.mem_iSup.mp (hcov.symm ▸ hx₀)
  have hnea₀ : Nonempty ↥(V a₀) := ⟨⟨x₀, ha₀⟩⟩
  refine ⟨gl, ?_⟩
  rw [← germToFunctionField_res (X := X) (homOfLE (hle a₀)) ⟨⟨x₀, hx₀⟩⟩ hnea₀ gl]
  have hga : X.presheaf.map (homOfLE (hle a₀)).op gl = sf a₀ := hgl a₀
  rw [hga, hsf a₀ hnea₀]

/-! #### Bijectivity over `punctOpen`, pushforward coefficient, and sheaf equality -/

lemma punctured_prime_lift (k : Type u) [Field k] [CharZero k]
    (p : PrimeDivisor (XSch k)) :
    ∃! d : X'Sch k, (fMor k).base d = p.1 := by
  have hp_ne : p.1 ≠ originPt k := fun he => by
    have h2 := two_le_coheight_originPt k
    rw [← he, p.2] at h2; exact absurd h2 (by norm_num)
  have hp_mem : p.1 ∈ punctOpen k := (mem_punctOpen_iff k p.1).mpr hp_ne
  have hhelper : ∀ (V : (XSch k).Opens) [IsIso (fMor k ∣_ V)], p.1 ∈ V →
      ∃! d : X'Sch k, (fMor k).base d = p.1 := fun V _ hpV => by
    let g := fMor k ∣_ V
    let e := asIso g
    let d₀ : X'Sch k := ((fMor k) ⁻¹ᵁ V).ι.base (e.inv.base ⟨p.1, hpV⟩)
    have hfd₀ : (fMor k).base d₀ = p.1 := by
      have h1 := congr_arg (fun m => m.base (e.inv.base ⟨p.1, hpV⟩))
        (morphismRestrict_ι (fMor k) V)
      change V.ι.base ((e.inv ≫ e.hom).base ⟨p.1, hpV⟩) = (fMor k).base d₀ at h1
      rw [Iso.inv_hom_id] at h1; exact h1.symm
    refine ⟨d₀, hfd₀, fun d hd => ?_⟩
    have hdV : d ∈ (fMor k) ⁻¹ᵁ V := by change (fMor k).base d ∈ V; rwa [hd]
    have hgd : g.base ⟨d, hdV⟩ = ⟨p.1, hpV⟩ := Subtype.ext (by
      have h1 : (g.base ⟨d, hdV⟩).1 = (fMor k).base d :=
        congr_arg (fun m => m.base ⟨d, hdV⟩) (morphismRestrict_ι (fMor k) V)
      exact h1.trans hd)
    have heq : (⟨d, hdV⟩ : ↥((fMor k) ⁻¹ᵁ V)) = e.inv.base ⟨p.1, hpV⟩ := by
      rw [← hgd]; change _ = (e.hom ≫ e.inv).base ⟨d, hdV⟩; rw [Iso.hom_inv_id]; rfl
    exact congr_arg Subtype.val heq
  rcases hp_mem with hpz | hpy
  · exact hhelper (PrimeSpectrum.basicOpen (z₀R k)) hpz
  · exact hhelper (PrimeSpectrum.basicOpen (y₀R k)) hpy

lemma punctured_prime_props (k : Type u) [Field k] [CharZero k]
    (p : PrimeDivisor (XSch k)) (d : X'Sch k) (hfd : (fMor k).base d = p.1) :
    Order.coheight d = 1 ∧
      pushforwardOrd (fMor k) (LDiv k) p = cartierOrd (LDiv k) d ∧
      ∀ φ : (XSch k).functionField,
        Scheme.ord φ p.1 =
          Scheme.ord (functionFieldPullback (fMor k) (hgen_fMor k) φ) d := by
  have hp_ne : p.1 ≠ originPt k := fun he => by
    have h2 := two_le_coheight_originPt k; rw [← he, p.2] at h2; exact absurd h2 (by norm_num)
  have hofV : ∀ (V : (XSch k).Opens) [IsIso (fMor k ∣_ V)], p.1 ∈ V →
      Order.coheight d = 1 ∧ (fMor k).residueDegree d = 1 ∧
      ∀ φ : (XSch k).functionField,
        Scheme.ord φ p.1 =
          Scheme.ord (functionFieldPullback (fMor k) (hgen_fMor k) φ) d := fun V _ hpV => by
    have hdV : d ∈ (fMor k) ⁻¹ᵁ V := by change (fMor k).base d ∈ V; rwa [hfd]
    let j' : ((fMor k) ⁻¹ᵁ V).toScheme ⟶ X'Sch k := ((fMor k) ⁻¹ᵁ V).ι
    have hfac : (fMor k ∣_ V) ≫ V.ι = j' ≫ fMor k := morphismRestrict_ι (fMor k) V
    have _ : IsOpenImmersion (j' ≫ fMor k) := by rw [← hfac]; infer_instance
    have hcoh : Order.coheight d = 1 := by
      let dV : ((fMor k) ⁻¹ᵁ V).toScheme := ⟨d, hdV⟩
      have h1 := coheight_eq_of_isOpenImmersion (j' ≫ fMor k) (x := dV)
      have h2 := coheight_eq_of_isOpenImmersion j' (x := dV)
      change Order.coheight ((fMor k).base d) = _ at h1
      change Order.coheight d = _ at h2
      rw [h2, ← h1, hfd, p.2]
    have hres : (fMor k).residueDegree d = 1 := by
      have h1 := residueDegree_eq_one_of_isOpenImmersion (j' ≫ fMor k) ⟨d, hdV⟩
      unfold Scheme.Hom.residueDegree at h1 ⊢
      have hcomp := Scheme.residueFieldMap_comp j' (fMor k) ⟨d, hdV⟩
      let κX := (XSch k).residueField ((fMor k).base d)
      let κX' := (X'Sch k).residueField d
      let κV := ((fMor k) ⁻¹ᵁ V).toScheme.residueField ⟨d, hdV⟩
      let _ : Algebra κX κX' := ((fMor k).residueFieldMap d).hom.toAlgebra
      let _ : Algebra κX κV := ((j' ≫ fMor k).residueFieldMap ⟨d, hdV⟩).hom.toAlgebra
      have hbij : Function.Bijective (j'.residueFieldMap ⟨d, hdV⟩).hom :=
        residueFieldMap_bijective_of_isOpenImmersion j' ⟨d, hdV⟩
      let linEq : κX' ≃ₗ[κX] κV :=
        { toFun := (j'.residueFieldMap ⟨d, hdV⟩).hom
          map_add' := map_add _
          map_smul' := fun c a => by
            have hm := map_mul (j'.residueFieldMap ⟨d, hdV⟩).hom
              (((fMor k).residueFieldMap d).hom c) a
            have hc : (j'.residueFieldMap ⟨d, hdV⟩).hom (((fMor k).residueFieldMap d).hom c) =
                ((j' ≫ fMor k).residueFieldMap ⟨d, hdV⟩).hom c := by
              rw [hcomp]; rfl
            exact hm.trans (congr_arg (· * (j'.residueFieldMap ⟨d, hdV⟩).hom a) hc)
          invFun := (Equiv.ofBijective _ hbij).symm
          left_inv := (Equiv.ofBijective _ hbij).left_inv
          right_inv := (Equiv.ofBijective _ hbij).right_inv }
      rw [LinearEquiv.finrank_eq linEq]; exact h1
    have hord : ∀ φ : (XSch k).functionField,
        Scheme.ord φ p.1 =
          Scheme.ord (functionFieldPullback (fMor k) (hgen_fMor k) φ) d := fun φ => by
      have _ : Nonempty ((fMor k) ⁻¹ᵁ V).toScheme := ⟨⟨d, hdV⟩⟩
      have _ : IsIntegral ((fMor k) ⁻¹ᵁ V).toScheme :=
        isIntegral_of_isOpenImmersion j'
      have h1 := ord_pullback_isOpenImmersion (j' ≫ fMor k)
        (by change (fMor k).base (j'.base _) = _; rw [openImmersion_genericPoint j', hgen_fMor]) φ ⟨d, hdV⟩
      have h2 := ord_pullback_isOpenImmersion j' (openImmersion_genericPoint j')
        (functionFieldPullback (fMor k) (hgen_fMor k) φ) ⟨d, hdV⟩
      rw [functionFieldPullback_comp j' (fMor k) (openImmersion_genericPoint j') (hgen_fMor k),
        RingHom.comp_apply] at h1
      change Scheme.ord _ _ = Scheme.ord φ ((fMor k).base d) at h1
      change Scheme.ord _ _ = Scheme.ord _ d at h2
      rw [← hfd, ← h1, h2]
    exact ⟨hcoh, hres, hord⟩
  obtain ⟨hcoh, hres, hord⟩ : Order.coheight d = 1 ∧ (fMor k).residueDegree d = 1 ∧
      ∀ φ, Scheme.ord φ p.1 = Scheme.ord (functionFieldPullback (fMor k) (hgen_fMor k) φ) d :=
    ((mem_punctOpen_iff k p.1).mpr hp_ne).elim
      (fun hz => @hofV (PrimeSpectrum.basicOpen (z₀R k)) (instIsIsoFMorBasicOpenZ₀ k) hz)
      (fun hy => @hofV (PrimeSpectrum.basicOpen (y₀R k)) (instIsIsoFMorBasicOpenY₀ k) hy)
  refine ⟨hcoh, ?_, hord⟩
  unfold pushforwardOrd
  let idx₀ : {d' : PrimeDivisor (X'Sch k) // (fMor k).base d'.1 = p.1} := ⟨⟨d, hcoh⟩, hfd⟩
  have huniq : ∀ idx : {d' : PrimeDivisor (X'Sch k) // (fMor k).base d'.1 = p.1}, idx = idx₀ :=
    fun idx => Subtype.ext <| Subtype.ext <|
      (punctured_prime_lift k p).unique idx.2 hfd
  rw [finsum_eq_single _ idx₀ (fun idx hne => (hne (huniq idx)).elim), hres]
  simp [idx₀]

lemma ffPullback_fMor_bijective (k : Type u) [Field k] [CharZero k] :
    Function.Bijective (functionFieldPullback (fMor k) (hgen_fMor k)) := by
  let V : (XSch k).Opens := PrimeSpectrum.basicOpen (z₀R k)
  let j' : ((fMor k) ⁻¹ᵁ V).toScheme ⟶ X'Sch k := ((fMor k) ⁻¹ᵁ V).ι
  have _ : Nonempty ((fMor k) ⁻¹ᵁ V).toScheme :=
    ⟨(asIso (fMor k ∣_ V)).inv.base
      ⟨(⊥ : PrimeSpectrum (RCone k)), fun h => by
        have h0 := congr_arg (fun r : RCone k => r.1.coeff 1) (Ideal.mem_bot.mp h)
        simp [z₀R, z₀Raw] at h0⟩⟩
  have _ : IsIntegral ((fMor k) ⁻¹ᵁ V).toScheme := isIntegral_of_isOpenImmersion j'
  have _ : IsOpenImmersion (j' ≫ fMor k) := by
    rw [← morphismRestrict_ι (fMor k) V]; infer_instance
  have hcomp := functionFieldPullback_comp j' (fMor k)
    (openImmersion_genericPoint j') (hgen_fMor k)
  have hbij_comp : Function.Bijective
      ((functionFieldPullback j' (openImmersion_genericPoint j')).comp
        (functionFieldPullback (fMor k) (hgen_fMor k))) := by
    rw [← hcomp]; exact functionFieldPullback_bijective_of_isOpenImmersion (j' ≫ fMor k) _
  have hbij_j' := functionFieldPullback_bijective_of_isOpenImmersion j'
    (openImmersion_genericPoint j')
  exact ⟨Function.Bijective.of_comp_iff' hbij_j' _ |>.mp hbij_comp |>.1,
    (Function.Bijective.of_comp_iff' hbij_j' _).mp hbij_comp |>.2⟩

lemma coheight_fMor_of_ne_ηF (k : Type u) [Field k] [CharZero k]
    {d : X'Sch k} (hd : Order.coheight d = 1) (hne : d ≠ ηF k) :
    Order.coheight ((fMor k).base d) = 1 := by
  have hfd_ne : (fMor k).base d ≠ originPt k := fun h0 => hne <| by
    rcases mem_U₂_or_U₁ k d with hd₂ | hd₁
    · rw [← j₂Mor_opensRange] at hd₂
      exact (chart_fiber_origin_eq (j₂Mor k) (rConeι k) (u₂Iso_inv_fMor k)
        (z₀R k) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) rfl
        (pZ₂ k) rfl hd₂ hd h0).symm
    · rw [← j₁Mor_opensRange] at hd₁
      exact (chart_fiber_origin_eq (j₁Mor k) (rConeToPolyA₁ k).toRingHom (u₁Iso_inv_fMor k)
        (y₀R k) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (rConeToPolyA₁_y₀ k)
        (pY₁ k) rfl hd₁ hd h0).symm.trans (j₁Mor_pY₁_eq_ηF k)
  have hofV : ∀ (V : (XSch k).Opens) [IsIso (fMor k ∣_ V)], (fMor k).base d ∈ V →
      Order.coheight ((fMor k).base d) = 1 := fun V _ hV => by
    let j' : ((fMor k) ⁻¹ᵁ V).toScheme ⟶ X'Sch k := ((fMor k) ⁻¹ᵁ V).ι
    have _ : IsOpenImmersion (j' ≫ fMor k) := by
      rw [← morphismRestrict_ι (fMor k) V]; infer_instance
    let dV : ((fMor k) ⁻¹ᵁ V).toScheme := ⟨d, hV⟩
    exact (coheight_eq_of_isOpenImmersion (j' ≫ fMor k) (x := dV)).trans
      ((coheight_eq_of_isOpenImmersion j' (x := dV)).symm.trans hd)
  exact ((mem_punctOpen_iff k _).mpr hfd_ne).elim
    (fun hz => hofV (PrimeSpectrum.basicOpen (z₀R k)) hz)
    (fun hy => hofV (PrimeSpectrum.basicOpen (y₀R k)) hy)

lemma punctured_chart_section (k : Type u) [Field k] [CharZero k]
    (U : (XSch k).Opens) {φ : (XSch k).functionField} (hφ0 : φ ≠ 0)
    (hord : ∀ p : PrimeDivisor (XSch k), p.1 ∈ U →
      0 ≤ Scheme.ord φ p.1 - pushforwardOrd (fMor k) (LDiv k) p)
    (i : Fin 3) (W : (X'Sch k).Opens)
    (hW : W = (fMor k) ⁻¹ᵁ (U ⊓ punctOpen k) ⊓ LWOpen k i) (hne : Nonempty ↥W) :
    ∃ s : Γ(X'Sch k, W),
      functionFieldPullback (fMor k) (hgen_fMor k) φ =
        (LgUnit k i).val * @Scheme.germToFunctionField (X'Sch k) _ W hne s := by
  let ψ := functionFieldPullback (fMor k) (hgen_fMor k) φ
  have hψ0 : ψ ≠ 0 := fun h0 =>
    hφ0 ((ffPullback_fMor_bijective k).1 (by rw [map_zero]; exact h0))
  let τ : (X'Sch k).functionField := ((LgUnit k i).val)⁻¹ * ψ
  have hτ0 : τ ≠ 0 := mul_ne_zero (inv_ne_zero (LgUnit k i).ne_zero) hψ0
  suffices hs : ∃ s : Γ(X'Sch k, W), @Scheme.germToFunctionField (X'Sch k) _ W hne s = τ by
    obtain ⟨s, hs⟩ := hs
    exact ⟨s, by rw [hs]; dsimp [τ]; rw [← mul_assoc, mul_inv_cancel₀ (LgUnit k i).ne_zero, one_mul]⟩
  have hord_τ : ∀ d : X'Sch k, d ∈ W → Order.coheight d = 1 → 0 ≤ Scheme.ord τ d :=
    fun d hdW hd1 => by
      rw [hW] at hdW
      have hd_ne : d ≠ ηF k := fun he => by
        have hm : (fMor k).base (ηF k) ∈ punctOpen k := (he ▸ hdW.1).2
        rw [fMor_ηF, mem_punctOpen_iff] at hm; exact hm rfl
      let p : PrimeDivisor (XSch k) := ⟨(fMor k).base d, coheight_fMor_of_ne_ηF k hd1 hd_ne⟩
      obtain ⟨_, hpf, hord_eq⟩ := punctured_prime_props k p d rfl
      have hge := hord p hdW.1.1
      rw [hord_eq φ, hpf, cartierOrd_eq_of_mem (LDiv k) (ULift.up i) hdW.2] at hge
      change 0 ≤ Scheme.ord ψ d - Scheme.ord (LgUnit k i).val d at hge
      have hsum : Scheme.ord (LgUnit k i).val d + Scheme.ord ((LgUnit k i).val)⁻¹ d = 0 := by
        rw [← Scheme.ord_mul (LgUnit k i).ne_zero (inv_ne_zero (LgUnit k i).ne_zero),
          mul_inv_cancel₀ (LgUnit k i).ne_zero]
        have h1 : (1 : (X'Sch k).functionField) =
            @Scheme.germToFunctionField (X'Sch k) _ ⊤ ⟨⟨d, trivial⟩⟩ 1 := (map_one _).symm
        rw [h1]; exact @Scheme.ord_of_isUnit (X'Sch k) _ _ ⊤ ⟨⟨d, trivial⟩⟩ 1 isUnit_one d trivial
      dsimp only [τ]
      rw [Scheme.ord_mul (inv_ne_zero (LgUnit k i).ne_zero) hψ0]; omega
  -- Cover U ⊓ punctOpen k by D_X(r) (r : RCone k with D_X(r) ≤ U ⊓ punctOpen k)
  let Idx := {r : RCone k // (PrimeSpectrum.basicOpen r : (XSch k).Opens) ≤ U ⊓ punctOpen k}
  let V : Idx → (X'Sch k).Opens := fun r =>
    (fMor k) ⁻¹ᵁ PrimeSpectrum.basicOpen r.1 ⊓ LWOpen k i
  have hcov : (⨆ r : Idx, V r) = W := le_antisymm
    (iSup_le fun r => by rw [hW]; exact inf_le_inf_right _ (fun _ hx => r.2 hx))
    (fun x hx => by
      rw [hW] at hx
      obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hxr, hrU⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx.1 (U ⊓ punctOpen k).isOpen
      exact Opens.mem_iSup.mpr ⟨⟨r, hrU⟩, hxr, hx.2⟩)
  refine glue_sections_of_same_germ V W hcov hne τ fun r hrne => ?_
  have hr_sub : ∀ d ∈ V r, d ∈ W := fun d hd => (hcov ▸ le_iSup V r) hd
  have hchart₂ : ∀ (c : Polynomial (A₂ k)), LWOpen k i = j₂Mor k ''ᵁ PrimeSpectrum.basicOpen c →
      ∃ s : Γ(X'Sch k, V r), @Scheme.germToFunctionField (X'Sch k) _ (V r) hrne s = τ :=
    fun c hc => by
      have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₂ k)))) :=
        isIntegral_spec_of_isDomain (Polynomial (A₂ k))
      let H : Polynomial (A₂ k) := r.1.1 * c
      have hVr_eq : V r = j₂Mor k ''ᵁ PrimeSpectrum.basicOpen H := by
        ext x; change x ∈ _ ∧ x ∈ LWOpen k i ↔ _; rw [hc]
        constructor
        · rintro ⟨hxr, q, hqc, rfl⟩
          have hqr : r.1.1 ∉ q.asIdeal := by
            have : (j₂Mor k ≫ fMor k).base q ∈ PrimeSpectrum.basicOpen r.1 := hxr
            rw [show j₂Mor k ≫ fMor k = _ from u₂Iso_inv_fMor k] at this; exact this
          exact ⟨q, fun hmul => (q.isPrime.mem_or_mem hmul).elim hqr hqc, rfl⟩
        · rintro ⟨q, hqH, rfl⟩
          have hqr : r.1.1 ∉ q.asIdeal := fun h => hqH (q.asIdeal.mul_mem_right c h)
          have hqc : c ∉ q.asIdeal := fun h => hqH (q.asIdeal.mul_mem_left r.1.1 h)
          refine ⟨?_, q, hqc, rfl⟩
          change (j₂Mor k ≫ fMor k).base q ∈ PrimeSpectrum.basicOpen r.1
          rw [show j₂Mor k ≫ fMor k = _ from u₂Iso_inv_fMor k]; exact hqr
      have hH0 : H ≠ 0 := fun h0 => by
        obtain ⟨⟨x, hx⟩⟩ := hrne; rw [hVr_eq] at hx
        obtain ⟨q, hq, _⟩ := hx; exact hq (h0 ▸ q.asIdeal.zero_mem)
      let τ₂ := ffOpenEquiv (j₂Mor k) τ
      have hτ₂0 : τ₂ ≠ 0 := (map_ne_zero_iff _ (ffOpenEquiv (j₂Mor k)).injective).mpr hτ0
      obtain ⟨N, P, hNP⟩ := mem_away_of_ord_nonneg (not_isField_A₂ k) hH0 hτ₂0 fun q hqH hq1 => by
        dsimp only
        have _ : IsIntegral (Spec (CommRingCat.of (Polynomial (A₂ k)))) := isIntegral_spec_of_isDomain _
        change 0 ≤ Scheme.ord (functionFieldPullback (j₂Mor k) (openImmersion_genericPoint (j₂Mor k)) τ) q
        rw [ord_pullback_isOpenImmersion (j₂Mor k) (openImmersion_genericPoint (j₂Mor k)) τ q]
        exact hord_τ ((j₂Mor k).base q) (hr_sub _ (by rw [hVr_eq]; exact ⟨q, hqH, rfl⟩))
          ((coheight_openImm (j₂Mor k) q).trans hq1)
      refine section_on_jMor_basicOpen (j₂Mor k) H P N ?_ (V r) hVr_eq.le hrne
      apply (ffOpenEquiv (j₂Mor k)).injective
      rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]; exact hNP
  fin_cases i
  · exact hchart₂ (Polynomial.C (xA₂ k ^ 2 - 1)) rfl
  · exact hchart₂ (Polynomial.C (xA₂ k)) rfl
  · have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₁ k)))) :=
      isIntegral_spec_of_isDomain (Polynomial (A₁ k))
    let H : Polynomial (A₁ k) := rConeToPolyA₁ k r.1
    have hVr_eq : V r = j₁Mor k ''ᵁ PrimeSpectrum.basicOpen H := by
      ext x; change x ∈ _ ∧ x ∈ (U₁Open k : Set (X'Sch k)) ↔ _; rw [← j₁Mor_opensRange]
      constructor
      · rintro ⟨hxr, q, rfl⟩
        have hqr : H ∉ q.asIdeal := by
          have : (j₁Mor k ≫ fMor k).base q ∈ PrimeSpectrum.basicOpen r.1 := hxr
          rw [show j₁Mor k ≫ fMor k = _ from u₁Iso_inv_fMor k] at this; exact this
        exact ⟨q, hqr, rfl⟩
      · rintro ⟨q, hqH, rfl⟩
        refine ⟨?_, q, rfl⟩
        change (j₁Mor k ≫ fMor k).base q ∈ PrimeSpectrum.basicOpen r.1
        rw [show j₁Mor k ≫ fMor k = _ from u₁Iso_inv_fMor k]; exact hqH
    have hH0 : H ≠ 0 := fun h0 => by
      obtain ⟨⟨x, hx⟩⟩ := hrne; rw [hVr_eq] at hx
      obtain ⟨q, hq, _⟩ := hx; exact hq (h0 ▸ q.asIdeal.zero_mem)
    let τ₁ := ffOpenEquiv (j₁Mor k) τ
    have hτ₁0 : τ₁ ≠ 0 := (map_ne_zero_iff _ (ffOpenEquiv (j₁Mor k)).injective).mpr hτ0
    obtain ⟨N, P, hNP⟩ := mem_away_of_ord_nonneg (not_isField_A₁ k) hH0 hτ₁0 fun q hqH hq1 => by
      dsimp only
      have _ : IsIntegral (Spec (CommRingCat.of (Polynomial (A₁ k)))) := isIntegral_spec_of_isDomain _
      change 0 ≤ Scheme.ord (functionFieldPullback (j₁Mor k) (openImmersion_genericPoint (j₁Mor k)) τ) q
      rw [ord_pullback_isOpenImmersion (j₁Mor k) (openImmersion_genericPoint (j₁Mor k)) τ q]
      exact hord_τ ((j₁Mor k).base q) (hr_sub _ (by rw [hVr_eq]; exact ⟨q, hqH, rfl⟩))
        ((coheight_openImm (j₁Mor k) q).trans hq1)
    refine section_on_jMor_basicOpen (j₁Mor k) H P N ?_ (V r) hVr_eq.le hrne
    apply (ffOpenEquiv (j₁Mor k)).injective
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]; exact hNP

lemma mem_of_sq_eq_in_FF {B : Type u} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    {F : Type u} [Field F] (ι : B →+* F)
    (hfrac : let : Algebra B F := ι.toAlgebra; IsFractionRing B F)
    {ξ : F} {b : B} (hsq : ξ ^ 2 = ι b) :
    ∃ a : B, ι a = ξ := by
  let _ : Algebra B F := ι.toAlgebra
  have hint : IsIntegral B ξ := ⟨Polynomial.X ^ 2 - Polynomial.C b,
    Polynomial.monic_X_pow_sub_C b two_ne_zero, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hsq]; exact sub_self _⟩
  exact (isIntegrallyClosed_iff F).mp ‹IsIntegrallyClosed B› hint

lemma toFF₂_isFractionRing (k : Type u) [Field k] [CharZero k] :
    let : Algebra (Polynomial (A₂ k)) (X'Sch k).functionField := (toFF₂ k).toAlgebra
    IsFractionRing (Polynomial (A₂ k)) (X'Sch k).functionField := by
  have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₂ k)))) :=
    isIntegral_spec_of_isDomain (Polynomial (A₂ k))
  let _ : Algebra (Polynomial (A₂ k)) (X'Sch k).functionField := (toFF₂ k).toAlgebra
  let _ : Algebra (Polynomial (A₂ k)) (Spec (CommRingCat.of (Polynomial (A₂ k)))).functionField :=
    (specToFF (Polynomial (A₂ k))).toAlgebra
  have _ := specToFF_isFractionRing (Polynomial (A₂ k))
  exact
    { map_units := fun Q => IsUnit.mk0 (toFF₂ k Q.1) fun h0 =>
        mem_nonZeroDivisors_iff_ne_zero.mp Q.2 (toFF₂_injective k (by rw [map_zero]; exact h0))
      surj := fun w => by
        obtain ⟨P, Q, hPQ⟩ := IsLocalization.exists_mk'_eq
          (nonZeroDivisors (Polynomial (A₂ k))) (ffOpenEquiv (j₂Mor k) w)
        refine ⟨(P, Q), (ffOpenEquiv (j₂Mor k)).injective ?_⟩
        change ffOpenEquiv (j₂Mor k) (w * toFF₂ k Q.1) = ffOpenEquiv (j₂Mor k) (toFF₂ k P)
        rw [map_mul, ← hPQ,
          show toFF₂ k Q.1 = (ffOpenEquiv (j₂Mor k)).symm (specToFF _ Q.1) from rfl,
          show toFF₂ k P = (ffOpenEquiv (j₂Mor k)).symm (specToFF _ P) from rfl,
          RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
        exact IsLocalization.mk'_spec _ P Q
      exists_of_eq := fun h => ⟨1, by rw [OneMemClass.coe_one, one_mul, one_mul]; exact toFF₂_injective k h⟩ }

lemma toFF₁_isFractionRing (k : Type u) [Field k] [CharZero k] :
    let : Algebra (Polynomial (A₁ k)) (X'Sch k).functionField := (toFF₁ k).toAlgebra
    IsFractionRing (Polynomial (A₁ k)) (X'Sch k).functionField := by
  have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₁ k)))) :=
    isIntegral_spec_of_isDomain (Polynomial (A₁ k))
  let _ : Algebra (Polynomial (A₁ k)) (X'Sch k).functionField := (toFF₁ k).toAlgebra
  let _ : Algebra (Polynomial (A₁ k)) (Spec (CommRingCat.of (Polynomial (A₁ k)))).functionField :=
    (specToFF (Polynomial (A₁ k))).toAlgebra
  have _ := specToFF_isFractionRing (Polynomial (A₁ k))
  exact
    { map_units := fun Q => IsUnit.mk0 (toFF₁ k Q.1) fun h0 =>
        mem_nonZeroDivisors_iff_ne_zero.mp Q.2 (toFF₁_injective k (by rw [map_zero]; exact h0))
      surj := fun w => by
        obtain ⟨P, Q, hPQ⟩ := IsLocalization.exists_mk'_eq
          (nonZeroDivisors (Polynomial (A₁ k))) (ffOpenEquiv (j₁Mor k) w)
        refine ⟨(P, Q), (ffOpenEquiv (j₁Mor k)).injective ?_⟩
        change ffOpenEquiv (j₁Mor k) (w * toFF₁ k Q.1) = ffOpenEquiv (j₁Mor k) (toFF₁ k P)
        rw [map_mul, ← hPQ,
          show toFF₁ k Q.1 = (ffOpenEquiv (j₁Mor k)).symm (specToFF _ Q.1) from rfl,
          show toFF₁ k P = (ffOpenEquiv (j₁Mor k)).symm (specToFF _ P) from rfl,
          RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
        exact IsLocalization.mk'_spec _ P Q
      exists_of_eq := fun h => ⟨1, by rw [OneMemClass.coe_one, one_mul, one_mul]; exact toFF₁_injective k h⟩ }

lemma poly_eq_mul_X_pow_of_coeff_zero {B : Type u} [CommRing B] (P : Polynomial B) (N : ℕ)
    (h : ∀ m < N, P.coeff m = 0) :
    ∃ P' : Polynomial B, P = Polynomial.X ^ N * P' := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1 - N),
      Polynomial.C (P.coeff (i + N)) * Polynomial.X ^ i, ?_⟩
  ext m
  rw [Polynomial.coeff_X_pow_mul', Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : N ≤ m
  · rw [if_pos hm]
    by_cases hle : m - N < P.natDegree + 1 - N
    · rw [Finset.sum_eq_single (m - N) (fun b _ hb => if_neg hb.symm)
        (fun hc => False.elim (hc (Finset.mem_range.mpr hle))), if_pos rfl, Nat.sub_add_cancel hm]
    · rw [Finset.sum_eq_zero fun b hb => if_neg (by rw [Finset.mem_range] at hb; omega)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [if_neg hm]; exact h m (by omega)

lemma toFF₂_eq_toFF₁_iff_polyLocA₁ (k : Type u) [Field k] [CharZero k]
    (P : Polynomial (A₂ k)) (Q : Polynomial (A₁ k))
    (N : ℕ)
    (heq : toFF₂ k P * (zFF k ^ N)⁻¹ = toFF₁ k Q * (y₁FF k ^ N)⁻¹) :
    polyA₂ToPolyLocA₁ k P =
      Polynomial.C (algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ N)) *
        Polynomial.map (algebraMap (A₁ k) (Localization.Away (wA₁ k))) Q := by
  -- Clear denominators using zFF = wFF * y₁FF and embed A₁[w⁻¹][Y₁] into K(X')!
  have hrel : toFF₂ k P = toFF₁ k (Polynomial.C ((wA₁ k) ^ N) * Q) := by
    have hzN : zFF k ^ N ≠ 0 := pow_ne_zero N (zFF_ne_zero k)
    have hyN : y₁FF k ^ N ≠ 0 := pow_ne_zero N (y₁FF_ne_zero k)
    have h1 : toFF₂ k P * (zFF k ^ N)⁻¹ * zFF k ^ N = toFF₁ k Q * (y₁FF k ^ N)⁻¹ * zFF k ^ N :=
      congr_arg (· * zFF k ^ N) heq
    rw [inv_mul_cancel_right₀ hzN] at h1
    rw [h1, zFF_eq, mul_pow, show toFF₁ k Q * (y₁FF k ^ N)⁻¹ * (wFF k ^ N * y₁FF k ^ N) =
      wFF k ^ N * (toFF₁ k Q * ((y₁FF k ^ N)⁻¹ * y₁FF k ^ N)) by ring,
      inv_mul_cancel₀ hyN, mul_one, map_mul, Polynomial.C_pow, map_pow]; rfl
  let Lw := Localization.Away (wA₁ k)
  have hwU : IsUnit (toFF₁ k (Polynomial.C (wA₁ k))) := (wFF_ne_zero k).isUnit
  let lwToFF : Lw →+* (X'Sch k).functionField :=
    IsLocalization.Away.lift (wA₁ k)
      (g := (toFF₁ k).comp Polynomial.C) hwU
  let polyLwToFF : Polynomial Lw →+* (X'Sch k).functionField :=
    Polynomial.eval₂RingHom lwToFF (y₁FF k)
  have hcomp₁ : ∀ R : Polynomial (A₁ k),
      polyLwToFF (Polynomial.map (algebraMap (A₁ k) Lw) R) = toFF₁ k R := fun R => by
    induction R using Polynomial.induction_on' with
    | add R₁ R₂ ih₁ ih₂ => simp only [Polynomial.map_add, map_add, ih₁, ih₂]
    | monomial m b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow]; simp only [polyLwToFF, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]; rw [map_mul, map_pow]
      congr 1; exact IsLocalization.Away.lift_eq (wA₁ k) hwU b
  have hcomp₂ : ∀ R : Polynomial (A₂ k),
      polyLwToFF (polyA₂ToPolyLocA₁ k R) = toFF₂ k R := fun R => by
    have hbase : ∀ α : A₂ k, lwToFF (locA₂ToLocA₁ k (algebraMap (A₂ k) _ α)) =
        toFF₂ k (Polynomial.C α) := fun α => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective α
      induction p using MvPolynomial.induction_on with
      | C c =>
        change lwToFF (locA₂ToLocA₁ k (algebraMap k _ c)) = toFF₂ k (Polynomial.C (algebraMap k _ c))
        rw [AlgEquiv.commutes]
        change lwToFF (algebraMap (A₁ k) Lw (algebraMap k (A₁ k) c)) = _
        rw [IsLocalization.Away.lift_eq (wA₁ k) hwU]
        have ht := (toFF₂_eq_toFF₁_of_RCone k (algebraMap k (RCone k) c)).symm
        rw [AlgHom.commutes] at ht; exact ht
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X p₁ j ih =>
        simp only [map_mul, ih]; congr 1
        have hinvW : lwToFF (IsLocalization.Away.invSelf (S := Lw) (wA₁ k)) = (wFF k)⁻¹ := by
          apply mul_left_cancel₀ (wFF_ne_zero k)
          rw [mul_inv_cancel₀ (wFF_ne_zero k)]
          have h1 : wFF k = lwToFF (algebraMap (A₁ k) Lw (wA₁ k)) :=
            (IsLocalization.Away.lift_eq (S := Lw) (wA₁ k) (g := (toFF₁ k).comp Polynomial.C) hwU (wA₁ k)).symm
          rw [h1, ← map_mul, IsLocalization.Away.mul_invSelf (S := Lw) (wA₁ k), map_one]
        fin_cases j
        · change lwToFF (locA₂ToLocA₁ k (algebraMap (A₂ k) _ (xA₂ k))) = xFF k
          rw [locA₂ToLocA₁_x, map_mul, IsLocalization.Away.lift_eq (wA₁ k) hwU, hinvW]
          apply mul_right_cancel₀ (zFF_ne_zero k)
          rw [xzFF_eq, zFF_eq]
          change uFF k * (wFF k)⁻¹ * (wFF k * y₁FF k) = uFF k * y₁FF k
          rw [← mul_assoc, inv_mul_cancel_right₀ (wFF_ne_zero k)]
        · change lwToFF (locA₂ToLocA₁ k (algebraMap (A₂ k) _ (yA₂ k))) = yFF k
          rw [locA₂ToLocA₁_y, hinvW]
          apply mul_right_cancel₀ (zFF_ne_zero k)
          rw [← y₁FF_eq, zFF_eq, ← mul_assoc, inv_mul_cancel₀ (wFF_ne_zero k), one_mul]
    rw [polyA₂ToPolyLocA₁_apply, map_sum]
    conv_rhs => rw [R.as_sum_range]
    rw [map_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_pow]
    simp only [polyLwToFF, Polynomial.coe_eval₂RingHom]
    rw [Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, hbase, map_pow,
      IsLocalization.Away.lift_eq (wA₁ k) hwU, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow, show toFF₂ k Polynomial.X = zFF k from rfl, zFF_eq, mul_pow]
    change toFF₂ k (Polynomial.C (R.coeff m)) * wFF k ^ m * y₁FF k ^ m = _
    ring
  have hinj : Function.Injective polyLwToFF := fun S₁ S₂ hS => by
    -- Clear w-powers to A₁[Y₁] and use toFF₁_injective
    let D : Polynomial Lw := S₁ - S₂
    suffices hD : D = 0 from sub_eq_zero.mp hD
    have hDF : polyLwToFF D = 0 := by dsimp [D]; rw [map_sub, hS, sub_self]
    classical
    choose aFn nFn hnFn using fun i : ℕ =>
      (show ∃ (a : A₁ k) (n : ℕ),
          algebraMap (A₁ k) Lw ((wA₁ k) ^ n) * D.coeff i = algebraMap (A₁ k) Lw a by
          obtain ⟨a, ⟨_, n, rfl⟩, h⟩ :=
            IsLocalization.exists_mk'_eq (Submonoid.powers (wA₁ k)) (D.coeff i)
          exact ⟨a, n, by
            have hs := IsLocalization.mk'_spec' Lw a (⟨(wA₁ k) ^ n, n, rfl⟩ : Submonoid.powers (wA₁ k))
            rw [← h]; exact hs⟩)
    let M : ℕ := (Finset.range (D.natDegree + 1)).sup nFn
    let R₁ : Polynomial (A₁ k) := ∑ i ∈ Finset.range (D.natDegree + 1),
      Polynomial.C ((wA₁ k) ^ (M - nFn i) * aFn i) * Polynomial.X ^ i
    have hmapR : Polynomial.C (algebraMap (A₁ k) Lw ((wA₁ k) ^ M)) * D =
        Polynomial.map (algebraMap (A₁ k) Lw) R₁ := by
      conv_lhs => rw [D.as_sum_range]
      rw [Finset.mul_sum, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : nFn i ≤ M := Finset.le_sup hi
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      congr 1; congr 1
      have hM : M = (M - nFn i) + nFn i := by omega
      conv_lhs => rw [hM]
      rw [pow_add, map_mul, mul_assoc, hnFn i, ← map_mul]
    have hR₁F : toFF₁ k R₁ = 0 := by
      rw [← hcomp₁, ← hmapR, map_mul, hDF, mul_zero]
    have hR₁0 : R₁ = 0 := toFF₁_injective k (hR₁F.trans (map_zero (toFF₁ k)).symm)
    rw [hR₁0, Polynomial.map_zero] at hmapR
    have hwM_unit : IsUnit (Polynomial.C (algebraMap (A₁ k) Lw ((wA₁ k) ^ M))) :=
      by rw [map_pow]; exact ((IsLocalization.Away.algebraMap_isUnit (S := Lw) (wA₁ k)).pow M).map Polynomial.C
    obtain ⟨invW, hinvW⟩ := hwM_unit.exists_left_inv
    rw [← one_mul D, ← hinvW, mul_assoc, hmapR, mul_zero]
  apply hinj
  rw [hcomp₂, hrel, ← hcomp₁, Polynomial.map_mul, Polynomial.map_C]

lemma origin_chart_section (k : Type u) [Field k] [CharZero k]
    (h : RCone k) (hh : originPt k ∈ (PrimeSpectrum.basicOpen h : (XSch k).Opens))
    {φ : (XSch k).functionField} (hφ0 : φ ≠ 0)
    (hord : ∀ p : PrimeDivisor (XSch k),
      p.1 ∈ (PrimeSpectrum.basicOpen h : (XSch k).Opens) →
      0 ≤ Scheme.ord φ p.1 - pushforwardOrd (fMor k) (LDiv k) p)
    (i : Fin 3) (W : (X'Sch k).Opens)
    (hW : W = (fMor k) ⁻¹ᵁ PrimeSpectrum.basicOpen h ⊓ LWOpen k i) (hne : Nonempty ↥W) :
    ∃ s : Γ(X'Sch k, W),
      functionFieldPullback (fMor k) (hgen_fMor k) φ =
        (LgUnit k i).val * @Scheme.germToFunctionField (X'Sch k) _ W hne s := by
  let ψ := functionFieldPullback (fMor k) (hgen_fMor k) φ
  have hψ0 : ψ ≠ 0 := fun h0 =>
    hφ0 ((ffPullback_fMor_bijective k).1 (by rw [map_zero]; exact h0))
  have hh0 : h ≠ 0 := fun h0 => hh (h0 ▸ (m₀Ideal k).zero_mem)
  have hh₂0 : h.1 ≠ 0 := fun h0 => hh0 (Subtype.ext h0)
  have hh₁0 : rConeToPolyA₁ k h ≠ 0 := fun h0 =>
    hh0 (rConeToPolyA₁_injective k (by rw [map_zero]; exact h0))
  let ξ : (X'Sch k).functionField := (xFF k)⁻¹ * ψ ^ 2
  have hξ0 : ξ ≠ 0 := mul_ne_zero (inv_ne_zero (xFF_ne_zero k)) (pow_ne_zero 2 hψ0)
  -- For every d ∈ f⁻¹(D_X(h)) with coheight d = 1 and d ≠ ηF, 0 ≤ ord_d(ξ)!
  have hord_ξ : ∀ d : X'Sch k, d ∈ (fMor k) ⁻¹ᵁ PrimeSpectrum.basicOpen h →
      d ≠ ηF k → Order.coheight d = 1 → 0 ≤ Scheme.ord ξ d := fun d hd hneη hd1 => by
    let p : PrimeDivisor (XSch k) := ⟨(fMor k).base d, coheight_fMor_of_ne_ηF k hd1 hneη⟩
    obtain ⟨_, hpf, hord_eq⟩ := punctured_prime_props k p d rfl
    have hge := hord p hd
    rw [hord_eq φ, hpf] at hge
    -- 2 * cartierOrd L d = ord_d(xFF) (since E(d) = 0 for d ≠ ηF!)
    have hrelQ : 2 * cartierOrd (LDiv k) d = Scheme.ord (xFF k) d := by
      have hEd : EDiv k ⟨d, hd1⟩ = 0 := by
        classical
        simp only [EDiv, Finsupp.single_apply]
        exact if_neg fun he => hneη (congr_arg Subtype.val he).symm
      obtain ⟨j, hdj⟩ := LWOpen_covers k d
      rw [cartierOrd_eq_of_mem (LDiv k) (ULift.up j) hdj]
      fin_cases j
      · obtain ⟨q, hq, hqd⟩ := hdj
        have hz0 : Scheme.ord (zFF k) d = 0 := by
          have hqd' : (j₂Mor k).base q = d := hqd
          have hzz := ord_zFF_on_U₂ k q (hqd'.symm ▸ hd1)
          have hEd' : EDiv k ⟨(j₂Mor k).base q, hqd'.symm ▸ hd1⟩ = 0 := by
            have hsub : (⟨(j₂Mor k).base q, hqd'.symm ▸ hd1⟩ : PrimeDivisor (X'Sch k)) = ⟨d, hd1⟩ :=
              Subtype.ext (show (j₂Mor k).base q = d from hqd')
            rw [hsub]; exact hEd
          rw [hEd'] at hzz; rw [← hqd]; exact_mod_cast hzz
        have hx20 := ord_toFF₂_of_mem_basicOpen k (Polynomial.C (xA₂ k ^ 2 - 1)) ⟨q, hq, hqd⟩
        have h2 : xFF k ^ 2 - 1 = toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1)) := by
          simp [xFF, map_sub, map_pow]
        have hy2 : 2 * Scheme.ord (yFF k) d = Scheme.ord (xFF k) d := by
          have h1 := congr_arg (fun t => Scheme.ord t d) (yFF_sq k)
          rw [sq, Scheme.ord_mul (yFF_ne_zero k) (yFF_ne_zero k),
            Scheme.ord_mul (xFF_ne_zero k) (x2m1FF_ne_zero k), h2, hx20, add_zero] at h1
          omega
        change 2 * Scheme.ord (zFF k * yFF k) d = _
        rw [Scheme.ord_mul (zFF_ne_zero k) (yFF_ne_zero k), hz0, zero_add, hy2]
      · obtain ⟨q, hq, hqd⟩ := hdj
        have hz0 : Scheme.ord (zFF k) d = 0 := by
          have hqd' : (j₂Mor k).base q = d := hqd
          have hzz := ord_zFF_on_U₂ k q (hqd'.symm ▸ hd1)
          have hEd' : EDiv k ⟨(j₂Mor k).base q, hqd'.symm ▸ hd1⟩ = 0 := by
            have hsub : (⟨(j₂Mor k).base q, hqd'.symm ▸ hd1⟩ : PrimeDivisor (X'Sch k)) = ⟨d, hd1⟩ :=
              Subtype.ext (show (j₂Mor k).base q = d from hqd')
            rw [hsub]; exact hEd
          rw [hEd'] at hzz; rw [← hqd]; exact_mod_cast hzz
        have hx0 := ord_toFF₂_of_mem_basicOpen k (Polynomial.C (xA₂ k)) ⟨q, hq, hqd⟩
        change 2 * Scheme.ord (zFF k) d = Scheme.ord (xFF k) d
        rw [hz0, show xFF k = toFF₂ k (Polynomial.C (xA₂ k)) from rfl, hx0]; ring
      · have hd₁ : d ∈ (j₁Mor k).opensRange := by rwa [j₁Mor_opensRange]
        obtain ⟨q, hqd⟩ := hd₁
        have hy0 : Scheme.ord (y₁FF k) d = 0 := by
          have := ord_y₁FF_on_U₁ k q (hqd ▸ hd1); simp only [hqd, hEd] at this
          exact_mod_cast this
        have hu_inv : Scheme.ord (uFF k) d + Scheme.ord ((uFF k)⁻¹) d = 0 := by
          rw [← Scheme.ord_mul (uFF_ne_zero k) (inv_ne_zero (uFF_ne_zero k)),
            mul_inv_cancel₀ (uFF_ne_zero k)]
          have h1 : (1 : (X'Sch k).functionField) =
              @Scheme.germToFunctionField (X'Sch k) _ ⊤ ⟨⟨d, trivial⟩⟩ 1 := (map_one _).symm
          rw [h1]; exact @Scheme.ord_of_isUnit (X'Sch k) _ _ ⊤ ⟨⟨d, trivial⟩⟩ 1 isUnit_one d trivial
        have hxu : Scheme.ord (xFF k) d + 2 * Scheme.ord (uFF k) d = 0 := by
          have h1 := congr_arg (fun t => Scheme.ord t d) (xFF_mul_uFF_sq k)
          rw [Scheme.ord_mul (xFF_ne_zero k) (pow_ne_zero 2 (uFF_ne_zero k)), sq,
            Scheme.ord_mul (uFF_ne_zero k) (uFF_ne_zero k),
            ord_toFF₁_of_isUnit k ((isUnit_one_add_uw k).map Polynomial.C) hdj] at h1
          omega
        change 2 * Scheme.ord (y₁FF k * (uFF k)⁻¹) d = _
        rw [Scheme.ord_mul (y₁FF_ne_zero k) (inv_ne_zero (uFF_ne_zero k)), hy0, zero_add]; omega
    have hx_inv : Scheme.ord (xFF k) d + Scheme.ord ((xFF k)⁻¹) d = 0 := by
      rw [← Scheme.ord_mul (xFF_ne_zero k) (inv_ne_zero (xFF_ne_zero k)),
        mul_inv_cancel₀ (xFF_ne_zero k)]
      have h1 : (1 : (X'Sch k).functionField) =
          @Scheme.germToFunctionField (X'Sch k) _ ⊤ ⟨⟨d, trivial⟩⟩ 1 := (map_one _).symm
      rw [h1]; exact @Scheme.ord_of_isUnit (X'Sch k) _ _ ⊤ ⟨⟨d, trivial⟩⟩ 1 isUnit_one d trivial
    dsimp only [ξ]
    rw [Scheme.ord_mul (inv_ne_zero (xFF_ne_zero k)) (pow_ne_zero 2 hψ0), sq,
      Scheme.ord_mul hψ0 hψ0]
    change 0 ≤ Scheme.ord ψ d - cartierOrd (LDiv k) d at hge
    omega
  -- Apply mem_away_of_ord_nonneg on A₂[Z] (with Z * h.1) and on A₁[Y₁] (with Y₁ * h₁)
  have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₂ k)))) :=
    isIntegral_spec_of_isDomain (Polynomial (A₂ k))
  have : IsIntegral (Spec (CommRingCat.of (Polynomial (A₁ k)))) :=
    isIntegral_spec_of_isDomain (Polynomial (A₁ k))
  obtain ⟨N₂, P₂, hP₂⟩ := mem_away_of_ord_nonneg (not_isField_A₂ k)
    (mul_ne_zero Polynomial.X_ne_zero hh₂0)
    ((map_ne_zero_iff _ (ffOpenEquiv (j₂Mor k)).injective).mpr hξ0)
    fun q hqH hq1 => by
      change 0 ≤ Scheme.ord (functionFieldPullback (j₂Mor k) (openImmersion_genericPoint (j₂Mor k)) ξ) q
      rw [ord_pullback_isOpenImmersion (j₂Mor k) (openImmersion_genericPoint (j₂Mor k)) ξ q]
      have hqX : Polynomial.X ∉ q.asIdeal := fun hx => hqH (q.asIdeal.mul_mem_right _ hx)
      have hqh : h.1 ∉ q.asIdeal := fun hx => hqH (q.asIdeal.mul_mem_left _ hx)
      refine hord_ξ ((j₂Mor k).base q) ?_ ?_
        ((coheight_openImm (j₂Mor k) q).trans hq1)
      · change (j₂Mor k ≫ fMor k).base q ∈ PrimeSpectrum.basicOpen h
        rw [show j₂Mor k ≫ fMor k = _ from u₂Iso_inv_fMor k]; exact hqh
      · intro he; have hqp := (j₂Mor k).isOpenEmbedding.injective he
        exact hqX (hqp ▸ Ideal.subset_span rfl)
  obtain ⟨N₁, Q₁, hQ₁⟩ := mem_away_of_ord_nonneg (not_isField_A₁ k)
    (mul_ne_zero Polynomial.X_ne_zero hh₁0)
    ((map_ne_zero_iff _ (ffOpenEquiv (j₁Mor k)).injective).mpr hξ0)
    fun q hqH hq1 => by
      change 0 ≤ Scheme.ord (functionFieldPullback (j₁Mor k) (openImmersion_genericPoint (j₁Mor k)) ξ) q
      rw [ord_pullback_isOpenImmersion (j₁Mor k) (openImmersion_genericPoint (j₁Mor k)) ξ q]
      have hqX : Polynomial.X ∉ q.asIdeal := fun hx => hqH (q.asIdeal.mul_mem_right _ hx)
      have hqh : rConeToPolyA₁ k h ∉ q.asIdeal := fun hx => hqH (q.asIdeal.mul_mem_left _ hx)
      refine hord_ξ ((j₁Mor k).base q) ?_ ?_
        ((coheight_openImm (j₁Mor k) q).trans hq1)
      · change (j₁Mor k ≫ fMor k).base q ∈ PrimeSpectrum.basicOpen h
        rw [show j₁Mor k ≫ fMor k = _ from u₁Iso_inv_fMor k]; exact hqh
      · rw [← j₁Mor_pY₁_eq_ηF]; intro he
        have hqp := (j₁Mor k).isOpenEmbedding.injective he
        exact hqX (hqp ▸ Ideal.subset_span rfl)
  -- Take even exponent 2 * M ≥ max N₂ N₁
  let M : ℕ := max N₂ N₁
  let P : Polynomial (A₂ k) := Polynomial.X ^ (2 * M - N₂) * h.1 ^ (2 * M - N₂) * P₂
  let Q : Polynomial (A₁ k) :=
    Polynomial.X ^ (2 * M - N₁) * (rConeToPolyA₁ k h) ^ (2 * M - N₁) * Q₁
  have hPM : zFF k ^ (2 * M) * (toFF₂ k (h.1 ^ (2 * M)) * ξ) = toFF₂ k P := by
    have h1 : toFF₂ k ((Polynomial.X * h.1) ^ N₂) * ξ = toFF₂ k P₂ := by
      have h0 := congr_arg (ffOpenEquiv (j₂Mor k)).symm hP₂
      rwa [map_mul, RingEquiv.symm_apply_apply] at h0
    rw [mul_pow, map_mul, map_pow, map_pow] at h1
    dsimp only [P]
    rw [map_mul, map_mul, map_pow, map_pow, ← h1, map_pow, show zFF k = toFF₂ k Polynomial.X from rfl]
    have hM2 : 2 * M = (2 * M - N₂) + N₂ := by omega
    conv_lhs => rw [hM2, pow_add, pow_add]
    ring
  have hQM : y₁FF k ^ (2 * M) * (toFF₂ k (h.1 ^ (2 * M)) * ξ) = toFF₁ k Q := by
    have h1 : toFF₁ k ((Polynomial.X * rConeToPolyA₁ k h) ^ N₁) * ξ = toFF₁ k Q₁ := by
      have h0 := congr_arg (ffOpenEquiv (j₁Mor k)).symm hQ₁
      rwa [map_mul, RingEquiv.symm_apply_apply] at h0
    rw [mul_pow, map_mul, map_pow, map_pow] at h1
    have hhh : toFF₂ k (h.1 ^ (2 * M)) = toFF₁ k ((rConeToPolyA₁ k h) ^ (2 * M)) := by
      rw [map_pow, map_pow, toFF₂_eq_toFF₁_of_RCone]
    rw [hhh]; dsimp only [Q]
    rw [map_mul, map_mul, map_pow, map_pow, ← h1, map_pow, show y₁FF k = toFF₁ k Polynomial.X from rfl]
    have hM1 : 2 * M = (2 * M - N₁) + N₁ := by omega
    conv_lhs => rw [hM1, pow_add, pow_add]
    ring
  have hPQ_loc : polyA₂ToPolyLocA₁ k P =
      Polynomial.C (algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ (2 * M))) *
        Polynomial.map (algebraMap (A₁ k) (Localization.Away (wA₁ k))) Q := by
    refine toFF₂_eq_toFF₁_iff_polyLocA₁ k P Q (2 * M) ?_
    rw [← hPM, ← hQM, mul_comm (zFF k ^ (2 * M)),
      mul_inv_cancel_right₀ (pow_ne_zero _ (zFF_ne_zero k)),
      mul_comm (y₁FF k ^ (2 * M)),
      mul_inv_cancel_right₀ (pow_ne_zero _ (y₁FF_ne_zero k))]
  -- Kill all coefficients m < 2 * M of P (and Q)!
  have hinj_w : Function.Injective (algebraMap (A₁ k) (Localization.Away (wA₁ k))) :=
    IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (wA₁_ne_zero k)))
  have hP_low : ∀ m < 2 * M, P.coeff m = 0 := fun m hm => by
    have hc := congr_arg (fun S => S.coeff m) hPQ_loc
    rw [coeff_polyA₂ToPolyLocA₁, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      show 2 * M = (2 * M - m) + m by omega, pow_add, map_mul, mul_comm (algebraMap _ _ ((wA₁ k) ^ (2 * M - m))),
      mul_assoc] at hc
    have hwm_nz : algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ m) ≠ 0 := fun h0 =>
      pow_ne_zero m (wA₁_ne_zero k) (hinj_w (by rw [map_zero]; exact h0))
    have hc' : locA₂ToLocA₁ k (algebraMap (A₂ k) _ (P.coeff m)) =
        algebraMap (A₁ k) _ ((wA₁ k) ^ (2 * M - m) * Q.coeff m) := by
      apply mul_left_cancel₀ hwm_nz
      rw [mul_comm, hc, map_mul]
    have hpole : poleOrd (P.coeff m) = 0 := Nat.eq_zero_of_le_zero <|
      poleOrd_le_of_mul_wA₁_pow_mem (P.coeff m) 0 ((wA₁ k) ^ (2 * M - m) * Q.coeff m)
        (by rw [pow_zero, map_one, mul_one]; exact hc')
    -- poleOrd α = 0 ⟹ α = algebraMap k (A₂ k) c
    set a := (A₂Decomp k (P.coeff m)).1
    set b := (A₂Decomp k (P.coeff m)).2
    classical
    have hpole' : max (if a = 0 then 0 else 2 * a.natDegree)
        (if b = 0 then 0 else 2 * b.natDegree + 3) = 0 := by
      simpa [poleOrd] using hpole
    have hb0 : b = 0 := by
      classical
      by_contra hbn
      rw [if_neg hbn] at hpole'
      have : 3 ≤ max (if a = 0 then 0 else 2 * a.natDegree) (2 * b.natDegree + 3) :=
        le_trans (by omega) (le_max_right _ _)
      omega
    have ha_deg : a.natDegree = 0 := by
      classical
      by_cases han : a = 0
      · simp [han]
      · rw [if_neg han, if_pos hb0, max_eq_left (Nat.zero_le _)] at hpole'; omega
    have hconst : P.coeff m = algebraMap k (A₂ k) (a.coeff 0) := by
      have heq : P.coeff m = (A₂Decomp k).symm (a, b) := ((A₂Decomp k).symm_apply_apply _).symm
      have haC : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha_deg
      rw [heq, A₂_mk_eq, hb0, map_zero, zero_mul, add_zero]
      conv_lhs => rw [haC]
      exact Polynomial.aeval_C _ _
    rw [hconst] at hc' ⊢
    have hc_eq : algebraMap k (A₁ k) (a.coeff 0) = (wA₁ k) ^ (2 * M - m) * Q.coeff m :=
      hinj_w (by
        have := (locA₂ToLocA₁ k).commutes (a.coeff 0)
        exact this.symm.trans hc')
    have hc_mO : algebraMap k (A₁ k) (a.coeff 0) ∈ mO k := by
      rw [hc_eq]
      have hw_mem : wA₁ k ∈ mO k := by
        rw [mO_eq_span]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      exact (mO k).mul_mem_right _ ((mO k).pow_mem_of_mem hw_mem _ (by omega))
    have hc0 : a.coeff 0 = 0 := by
      by_contra hcn
      exact (mO_isMaximal k).ne_top
        (Ideal.eq_top_of_isUnit_mem (mO k) hc_mO ((Ne.isUnit hcn).map _))
    rw [hc0, map_zero]
  obtain ⟨rRaw, hrRaw⟩ := poly_eq_mul_X_pow_of_coeff_zero P (2 * M) hP_low
  have hQ_low : ∀ m < 2 * M, Q.coeff m = 0 := fun m hm => by
    have hc := congr_arg (fun S => S.coeff m) hPQ_loc
    rw [coeff_polyA₂ToPolyLocA₁, hP_low m hm, map_zero, map_zero, zero_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_map, ← map_mul] at hc
    exact (mul_eq_zero.mp (hinj_w ((map_zero _).trans hc).symm)).resolve_left
      (pow_ne_zero _ (wA₁_ne_zero k))
  obtain ⟨r₁Raw, hr₁Raw⟩ := poly_eq_mul_X_pow_of_coeff_zero Q (2 * M) hQ_low
  have hr_eq_loc : polyA₂ToPolyLocA₁ k rRaw =
      Polynomial.map (algebraMap (A₁ k) (Localization.Away (wA₁ k))) r₁Raw := by
    have hXmap : polyA₂ToPolyLocA₁ k Polynomial.X =
        Polynomial.C (algebraMap (A₁ k) (Localization.Away (wA₁ k)) (wA₁ k)) * Polynomial.X := by
      simp [polyA₂ToPolyLocA₁]
    have h1 := hPQ_loc
    rw [hrRaw, hr₁Raw, map_mul, map_pow, hXmap, mul_pow, ← Polynomial.C_pow, ← map_pow,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at h1
    have hfac : Polynomial.C (algebraMap (A₁ k) (Localization.Away (wA₁ k)) ((wA₁ k) ^ (2 * M))) *
        Polynomial.X ^ (2 * M) ≠ 0 := fun h0 => by
      have hc := congr_arg (fun S => S.coeff (2 * M)) h0
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
        Polynomial.coeff_zero] at hc
      exact pow_ne_zero (2 * M) (wA₁_ne_zero k) (hinj_w (hc.trans (map_zero _).symm))
    exact mul_left_cancel₀ hfac (by linear_combination h1)
  have hr_mem : rRaw ∈ RCone k := mem_RCone_of_polyA₁_eq rRaw r₁Raw hr_eq_loc
  let r : RCone k := ⟨rRaw, hr_mem⟩
  have hr_r₁ : rConeToPolyA₁ k r = r₁Raw :=
    Polynomial.map_injective _ hinj_w ((map_rConeToPolyA₁ k r).trans hr_eq_loc)
  -- Thus (h^M * ψ)^2 = xFF * toFF₂ r.1!
  let ψM : (X'Sch k).functionField := toFF₂ k (h.1 ^ M) * ψ
  have hψM_sq : ψM ^ 2 = toFF₂ k (Polynomial.C (xA₂ k) * r.1) := by
    have hr_ξ : toFF₂ k (h.1 ^ (2 * M)) * ξ = toFF₂ k r.1 :=
      mul_left_cancel₀ (pow_ne_zero (2 * M) (zFF_ne_zero k))
        (by rw [hPM, hrRaw, map_mul, map_pow]; rfl)
    rw [map_mul]; change (toFF₂ k (h.1 ^ M) * ψ) ^ 2 = xFF k * toFF₂ k r.1
    rw [← hr_ξ]; dsimp only [ξ]
    rw [show 2 * M = M + M by omega, pow_add, map_mul]
    calc (toFF₂ k (h.1 ^ M) * ψ) ^ 2
        = (xFF k * (xFF k)⁻¹) * toFF₂ k (h.1 ^ M) * toFF₂ k (h.1 ^ M) * ψ ^ 2 := by
          rw [mul_inv_cancel₀ (xFF_ne_zero k), one_mul]; ring
      _ = xFF k * ((toFF₂ k (h.1 ^ M) * toFF₂ k (h.1 ^ M)) * ((xFF k)⁻¹ * ψ ^ 2)) := by ring
  -- By integral closedness of (A₂ k)[Z], ψM = toFF₂ ψPoly with ψPoly ∈ (A₂ k)[Z]!
  obtain ⟨ψPoly, hψPoly⟩ := mem_of_sq_eq_in_FF (toFF₂ k) (toFF₂_isFractionRing k) hψM_sq
  have hpoly_sq : ψPoly ^ 2 = Polynomial.C (xA₂ k) * r.1 :=
    toFF₂_injective k (by rw [map_pow, hψPoly, hψM_sq])
  -- Specialize at Z = 0: ψPoly(0)^2 = c * xA₂ with r.1(0) = algebraMap k (A₂ k) c!
  have hr0_const : ∃ c : k, r.1.coeff 0 = algebraMap k (A₂ k) c := by
    have hmem : ∀ (p : Polynomial (A₂ k)), p ∈ RCone k →
        ∃ c : k, p.coeff 0 = algebraMap k (A₂ k) c := fun p hp =>
      Algebra.adjoin_induction (p := fun p _ => ∃ c : k, p.coeff 0 = algebraMap k (A₂ k) c)
        (fun g hg => by rcases hg with rfl | rfl | rfl <;> exact ⟨0, by simp [x₀Raw, y₀Raw, z₀Raw]⟩)
        (fun c => ⟨c, by simp [Algebra.algebraMap_eq_smul_one]⟩)
        (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, by rw [Polynomial.coeff_add, h₁, h₂, map_add]⟩)
        (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ * c₂, by rw [Polynomial.mul_coeff_zero, h₁, h₂, map_mul]⟩)
        hp
    exact hmem r.1 r.2
  obtain ⟨c₀, hc₀⟩ := hr0_const
  have hsq0 : (ψPoly.coeff 0) ^ 2 = algebraMap k (A₂ k) c₀ * xA₂ k := by
    have h0 := congr_arg (fun S => S.coeff 0) hpoly_sq
    rw [sq, Polynomial.mul_coeff_zero, Polynomial.coeff_C_mul, hc₀, ← sq, mul_comm] at h0
    exact h0
  obtain ⟨hψ0_c, _⟩ := A₂_eq_zero_of_sq_eq_const_mul_x (ψPoly.coeff 0) c₀ hsq0
  obtain ⟨qPoly, hqPoly⟩ := poly_eq_mul_X_pow_of_coeff_zero ψPoly 1
    (fun m hm => by
      have hm0 : m = 0 := by omega
      rw [hm0]; exact hψ0_c)
  rw [pow_one] at hqPoly
  -- Now X^2 * qPoly^2 = C x * r.1, so r.1.coeff 0 = 0 and r.1.coeff 1 = 0, giving r.1 = X^2 * r₂!
  have hr_low : ∀ m < 2, r.1.coeff m = 0 := fun m hm => by
    have hcm := congr_arg (fun S => S.coeff m) hpoly_sq
    rw [hqPoly, mul_pow, show Polynomial.X ^ 2 * qPoly ^ 2 = Polynomial.X ^ 2 * (qPoly ^ 2) from rfl,
      Polynomial.coeff_X_pow_mul', if_neg (by omega), Polynomial.coeff_C_mul] at hcm
    exact (mul_eq_zero.mp hcm.symm).resolve_left (xA₂_ne_zero k)
  obtain ⟨r₂, hr₂⟩ := poly_eq_mul_X_pow_of_coeff_zero r.1 2 hr_low
  have hq_sq : qPoly ^ 2 = Polynomial.C (xA₂ k) * r₂ := by
    have h1 := hpoly_sq; rw [hqPoly, hr₂] at h1
    have hX2 : (Polynomial.X : Polynomial (A₂ k)) ^ 2 ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
    exact mul_left_cancel₀ hX2 (by linear_combination h1)
  have hr₁_low : ∀ m < 2, (rConeToPolyA₁ k r).coeff m = 0 := fun m hm => by
    have hcm := congr_arg (fun S => S.coeff m) (map_rConeToPolyA₁ k r)
    rw [Polynomial.coeff_map, coeff_polyA₂ToPolyLocA₁, hr_low m hm, map_zero, map_zero, zero_mul]
      at hcm
    exact hinj_w (hcm.trans (map_zero _).symm)
  obtain ⟨rTilde₂, hrTilde₂⟩ := poly_eq_mul_X_pow_of_coeff_zero (rConeToPolyA₁ k r) 2 hr₁_low
  -- Extract chart sections on all 3 charts!
  have hψ_from_ψM : toFF₂ k (h.1 ^ M) * ψ = toFF₂ k ψPoly := hψPoly.symm
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · -- Chart 0:
    rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl] at hW ⊢
    let ξ₀ : (X'Sch k).functionField :=
      toFF₂ k (qPoly * Polynomial.C (xA₂ k ^ 2 - 1)) * (yFF k)⁻¹
    have hξ₀_sq : ξ₀ ^ 2 = toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1) * r₂) := by
      dsimp only [ξ₀]
      have h1 := congr_arg (toFF₂ k) hq_sq
      rw [map_pow, map_mul] at h1
      have h2 : toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1)) = xFF k ^ 2 - 1 := by
        simp [xFF, map_sub, map_pow]
      apply mul_right_cancel₀ (pow_ne_zero 2 (yFF_ne_zero k))
      rw [mul_pow, inv_pow, inv_mul_cancel_right₀ (pow_ne_zero 2 (yFF_ne_zero k)),
        map_mul, mul_pow, h1, map_mul, h2, yFF_sq]; change xFF k * toFF₂ k r₂ * _ = _; ring
    obtain ⟨s₀Poly, hs₀Poly⟩ := mem_of_sq_eq_in_FF (toFF₂ k) (toFF₂_isFractionRing k) hξ₀_sq
    let H₀ : Polynomial (A₂ k) := h.1 * Polynomial.C (xA₂ k ^ 2 - 1)
    have hW_le : W ≤ j₂Mor k ''ᵁ PrimeSpectrum.basicOpen H₀ := fun x hx => by
      rw [hW] at hx; obtain ⟨hxh, q, hqc, rfl⟩ := hx
      have hqh : h.1 ∉ q.asIdeal := by
        have : (j₂Mor k ≫ fMor k).base q ∈ PrimeSpectrum.basicOpen h := hxh
        rw [show j₂Mor k ≫ fMor k = _ from u₂Iso_inv_fMor k] at this; exact this
      exact ⟨q, fun hm => (q.isPrime.mem_or_mem hm).elim hqh hqc, rfl⟩
    obtain ⟨s, hs⟩ := section_on_jMor_basicOpen (j₂Mor k) H₀
      (s₀Poly * h.1 * Polynomial.C (xA₂ k ^ 2 - 1) ^ M) (M + 1)
      (τ := ((LgUnit k 0).val)⁻¹ * ψ) (by
        change toFF₂ k (H₀ ^ (M + 1)) * ((zFF k * yFF k)⁻¹ * ψ) =
          toFF₂ k (s₀Poly * h.1 * Polynomial.C (xA₂ k ^ 2 - 1) ^ M)
        dsimp only [H₀]
        rw [mul_pow, map_mul, map_mul, map_mul, hs₀Poly, pow_succ h.1, map_mul,
          pow_succ _ M, map_mul]
        dsimp only [ξ₀]
        have hzy : zFF k * yFF k ≠ 0 := mul_ne_zero (zFF_ne_zero k) (yFF_ne_zero k)
        apply mul_right_cancel₀ hzy
        calc toFF₂ k (h.1 ^ M) * toFF₂ k h.1 *
                (toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1) ^ M) *
                  toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1))) *
                ((zFF k * yFF k)⁻¹ * ψ) * (zFF k * yFF k)
            = (toFF₂ k (h.1 ^ M) * ψ) * toFF₂ k h.1 *
                toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1) ^ M) *
                toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1)) := by
              have hinv1 : (zFF k * yFF k)⁻¹ * (zFF k * yFF k) = 1 := inv_mul_cancel₀ hzy
              calc toFF₂ k (h.1 ^ M) * toFF₂ k h.1 *
                      (toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1) ^ M) *
                        toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1))) *
                      ((zFF k * yFF k)⁻¹ * ψ) * (zFF k * yFF k)
                  = ((zFF k * yFF k)⁻¹ * (zFF k * yFF k)) *
                      ((toFF₂ k (h.1 ^ M) * ψ) * toFF₂ k h.1 *
                        toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1) ^ M) *
                        toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1))) := by ring
                _ = _ := by rw [hinv1, one_mul]
          _ = toFF₂ k (qPoly * Polynomial.C (xA₂ k ^ 2 - 1)) *
                ((yFF k)⁻¹ * yFF k) * zFF k * toFF₂ k h.1 *
                toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1) ^ M) := by
              rw [inv_mul_cancel₀ (yFF_ne_zero k), mul_one, hψ_from_ψM, hqPoly, map_mul, map_mul]
              change zFF k * toFF₂ k qPoly * _ * _ * _ = _; ring
          _ = toFF₂ k (qPoly * Polynomial.C (xA₂ k ^ 2 - 1)) * (yFF k)⁻¹ *
                toFF₂ k h.1 * toFF₂ k (Polynomial.C (xA₂ k ^ 2 - 1) ^ M) *
                (zFF k * yFF k) := by ring) W hW_le hne
    exact ⟨s, by rw [hs, ← mul_assoc, mul_inv_cancel₀ (LgUnit k 0).ne_zero, one_mul]⟩
  · -- Chart 1:
    rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl] at hW ⊢
    have hW_le : W ≤ j₂Mor k ''ᵁ PrimeSpectrum.basicOpen h.1 := fun x hx => by
      rw [hW] at hx; obtain ⟨hxh, q, _, rfl⟩ := hx
      have hqh : h.1 ∉ q.asIdeal := by
        have : (j₂Mor k ≫ fMor k).base q ∈ PrimeSpectrum.basicOpen h := hxh
        rw [show j₂Mor k ≫ fMor k = _ from u₂Iso_inv_fMor k] at this; exact this
      exact ⟨q, hqh, rfl⟩
    obtain ⟨s, hs⟩ := section_on_jMor_basicOpen (j₂Mor k) h.1 qPoly M
      (τ := ((LgUnit k 1).val)⁻¹ * ψ) (by
        change toFF₂ k (h.1 ^ M) * ((zFF k)⁻¹ * ψ) = toFF₂ k qPoly
        apply mul_left_cancel₀ (zFF_ne_zero k)
        calc zFF k * (toFF₂ k (h.1 ^ M) * ((zFF k)⁻¹ * ψ))
            = (zFF k * (zFF k)⁻¹) * (toFF₂ k (h.1 ^ M) * ψ) := by ring
          _ = toFF₂ k ψPoly := by rw [mul_inv_cancel₀ (zFF_ne_zero k), one_mul, hψ_from_ψM]
          _ = zFF k * toFF₂ k qPoly := by rw [hqPoly, map_mul]; rfl) W hW_le hne
    exact ⟨s, by rw [hs, ← mul_assoc, mul_inv_cancel₀ (LgUnit k 1).ne_zero, one_mul]⟩
  · -- Chart 2:
    rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl] at hW ⊢
    let ξ₂ : (X'Sch k).functionField := uFF k * ψM * (y₁FF k)⁻¹
    have hξ₂_sq : ξ₂ ^ 2 = toFF₁ k (Polynomial.C (1 + uA₁ k * wA₁ k) * rTilde₂) := by
      dsimp only [ξ₂]
      apply mul_right_cancel₀ (pow_ne_zero 2 (y₁FF_ne_zero k))
      rw [mul_pow, inv_pow, inv_mul_cancel_right₀ (pow_ne_zero 2 (y₁FF_ne_zero k)),
        mul_pow, hψM_sq, map_mul, toFF₂_eq_toFF₁_of_RCone k r, hrTilde₂, map_mul, map_pow, map_mul]
      change uFF k ^ 2 * (xFF k * (y₁FF k ^ 2 * toFF₁ k rTilde₂)) =
        toFF₁ k (Polynomial.C (1 + uA₁ k * wA₁ k)) * toFF₁ k rTilde₂ * y₁FF k ^ 2
      rw [← xFF_mul_uFF_sq]; ring
    obtain ⟨s₂Poly, hs₂Poly⟩ := mem_of_sq_eq_in_FF (toFF₁ k) (toFF₁_isFractionRing k) hξ₂_sq
    let h₁ := rConeToPolyA₁ k h
    have hW_le : W ≤ j₁Mor k ''ᵁ PrimeSpectrum.basicOpen h₁ := fun x hx => by
      rw [hW] at hx; obtain ⟨hxh, hx₁⟩ := hx
      rw [show LWOpen k 2 = (j₁Mor k).opensRange from (j₁Mor_opensRange k).symm] at hx₁
      obtain ⟨q, rfl⟩ := hx₁
      have hqh : h₁ ∉ q.asIdeal := by
        have : (j₁Mor k ≫ fMor k).base q ∈ PrimeSpectrum.basicOpen h := hxh
        rw [show j₁Mor k ≫ fMor k = _ from u₁Iso_inv_fMor k] at this; exact this
      exact ⟨q, hqh, rfl⟩
    obtain ⟨s, hs⟩ := section_on_jMor_basicOpen (j₁Mor k) h₁ s₂Poly M
      (τ := ((LgUnit k 2).val)⁻¹ * ψ) (by
        change toFF₁ k (h₁ ^ M) * ((y₁FF k * (uFF k)⁻¹)⁻¹ * ψ) = toFF₁ k s₂Poly
        have hhh : toFF₁ k (h₁ ^ M) = toFF₂ k (h.1 ^ M) := by
          rw [map_pow, map_pow, toFF₂_eq_toFF₁_of_RCone]
        rw [hhh, hs₂Poly]; dsimp only [ξ₂, ψM]
        rw [mul_inv, inv_inv]; ring) W hW_le hne
    exact ⟨s, by rw [hs, ← mul_assoc, mul_inv_cancel₀ (LgUnit k 2).ne_zero, one_mul]⟩

  · omega

lemma sheaf_eq_LDiv (k : Type u) [Field k] [CharZero k] (U : (XSch k).Opens) :
    cartierNegSections (LDiv k) ((fMor k) ⁻¹ᵁ U) =
      functionFieldPullback (fMor k) (hgen_fMor k) ''
        negPushforwardSections (fMor k) (LDiv k) U := by
  ext ψ; constructor
  · -- Forward inclusion ⊆
    rintro (rfl | ⟨hneU', hall⟩)
    · exact ⟨0, Or.inl rfl, map_zero _⟩
    · by_cases hψ0 : ψ = 0
      · exact ⟨0, Or.inl rfl, (map_zero _).trans hψ0.symm⟩
      obtain ⟨φ, rfl⟩ := (ffPullback_fMor_bijective k).2 ψ
      have hφ0 : φ ≠ 0 := fun h0 => hψ0 (by rw [h0, map_zero])
      have hneU : Nonempty ↥U := let ⟨⟨x, hx⟩⟩ := hneU'; ⟨⟨(fMor k).base x, hx⟩⟩
      refine ⟨φ, Or.inr ⟨hneU, hφ0, fun p hpU => ?_⟩, rfl⟩
      obtain ⟨d, hfd, _⟩ := punctured_prime_lift k p
      obtain ⟨_, hpf, hord_eq⟩ := punctured_prime_props k p d hfd
      have hdU' : d ∈ (fMor k) ⁻¹ᵁ U := by change (fMor k).base d ∈ U; rwa [hfd]
      obtain ⟨i, hdi⟩ := (LDiv k).covers d
      have hneV : Nonempty ↥((fMor k) ⁻¹ᵁ U ⊓ (LDiv k).U i) := ⟨⟨d, hdU', hdi⟩⟩
      obtain ⟨s, hs⟩ := hall i hneV
      have hs0 : s ≠ 0 := fun h0 => hψ0 (by rw [hs, h0, map_zero, mul_zero])
      have hsg : @Scheme.germToFunctionField (X'Sch k) _ _ hneV s ≠ 0 := fun h0 =>
        hs0 (@Scheme.germToFunctionField_injective (X'Sch k) _ _ hneV s 0 (h0.trans (map_zero (@Scheme.germToFunctionField (X'Sch k) _ _ hneV).hom).symm))
      rw [hord_eq φ, hpf, cartierOrd_eq_of_mem (LDiv k) i hdi, hs,
        Scheme.ord_mul ((LDiv k).g i).ne_zero hsg]
      have hnn := ord_germ_nonneg ((fMor k) ⁻¹ᵁ U ⊓ (LDiv k).U i) hneV hs0 ⟨hdU', hdi⟩
      omega
  · -- Reverse inclusion ⊇
    rintro ⟨φ, rfl | ⟨hneU, hφ0, hord⟩, rfl⟩
    · exact Or.inl (map_zero _)
    · right
      have hneU' : Nonempty ↥((fMor k) ⁻¹ᵁ U) := by
        obtain ⟨⟨x, hxU⟩⟩ := hneU
        by_cases hx0 : x = originPt k
        · exact ⟨⟨ηF k, by change (fMor k).base (ηF k) ∈ U; rwa [fMor_ηF, ← hx0]⟩⟩
        · rcases (mem_punctOpen_iff k x).mpr hx0 with hxz | hxy
          · let Uz : (XSch k).Opens := PrimeSpectrum.basicOpen (z₀R k)
            let e := asIso (fMor k ∣_ Uz)
            let y : X'Sch k := ((fMor k) ⁻¹ᵁ Uz).ι.base (e.inv.base ⟨x, hxz⟩)
            have hfy : (fMor k).base y = x := by
              have h1 := congr_arg (fun m => m.base (e.inv.base ⟨x, hxz⟩))
                (morphismRestrict_ι (fMor k) Uz)
              change Uz.ι.base ((e.inv ≫ e.hom).base ⟨x, hxz⟩) = (fMor k).base y at h1
              rw [Iso.inv_hom_id] at h1; exact h1.symm
            exact ⟨⟨y, by change (fMor k).base y ∈ U; rwa [hfy]⟩⟩
          · let Uy : (XSch k).Opens := PrimeSpectrum.basicOpen (y₀R k)
            let e := asIso (fMor k ∣_ Uy)
            let y : X'Sch k := ((fMor k) ⁻¹ᵁ Uy).ι.base (e.inv.base ⟨x, hxy⟩)
            have hfy : (fMor k).base y = x := by
              have h1 := congr_arg (fun m => m.base (e.inv.base ⟨x, hxy⟩))
                (morphismRestrict_ι (fMor k) Uy)
              change Uy.ι.base ((e.inv ≫ e.hom).base ⟨x, hxy⟩) = (fMor k).base y at h1
              rw [Iso.inv_hom_id] at h1; exact h1.symm
            exact ⟨⟨y, by change (fMor k).base y ∈ U; rwa [hfy]⟩⟩
      refine ⟨hneU', fun ⟨i⟩ hneW => ?_⟩
      by_cases h0U : originPt k ∈ U
      · obtain ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, h0h, hhU⟩ :=
          PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open h0U U.isOpen
        have hU_eq : (U ⊓ punctOpen k) ⊔ PrimeSpectrum.basicOpen h = U := le_antisymm
          (sup_le inf_le_left hhU)
          (fun x hx => by
            by_cases hx0 : x = originPt k
            · exact Or.inr (hx0 ▸ h0h)
            · exact Or.inl ⟨hx, (mem_punctOpen_iff k x).mpr hx0⟩)
        let Vfn : ULift.{u} Bool → (X'Sch k).Opens := fun b =>
          if b.down then (fMor k) ⁻¹ᵁ (U ⊓ punctOpen k) ⊓ LWOpen k i
          else (fMor k) ⁻¹ᵁ PrimeSpectrum.basicOpen h ⊓ LWOpen k i
        have hcov : (⨆ b, Vfn b) = (fMor k) ⁻¹ᵁ U ⊓ LWOpen k i := le_antisymm
          (iSup_le fun ⟨b⟩ => by
            cases b
            · exact inf_le_inf_right _ (fun _ hx => hhU hx)
            · exact inf_le_inf_right _ (fun _ hx => hx.1))
          (fun x ⟨hxU, hxi⟩ => by
            have hx' : (fMor k).base x ∈ (U ⊓ punctOpen k) ⊔ PrimeSpectrum.basicOpen h :=
              hU_eq.symm ▸ hxU
            rcases hx' with h1 | h2
            · exact Opens.mem_iSup.mpr ⟨⟨true⟩, h1, hxi⟩
            · exact Opens.mem_iSup.mpr ⟨⟨false⟩, h2, hxi⟩)
        let τ := ((LgUnit k i).val)⁻¹ * functionFieldPullback (fMor k) (hgen_fMor k) φ
        obtain ⟨s, hs⟩ := glue_sections_of_same_germ Vfn _ hcov hneW τ fun ⟨b⟩ hb => by
          cases b
          · obtain ⟨s₀, hs₀⟩ := origin_chart_section k h h0h hφ0
              (fun p hp => hord p (hhU hp)) i (Vfn ⟨false⟩) rfl hb
            exact ⟨s₀, by symm; dsimp only [τ]; rw [hs₀, ← mul_assoc,
              inv_mul_cancel₀ (LgUnit k i).ne_zero, one_mul]⟩
          · obtain ⟨s₁, hs₁⟩ := punctured_chart_section k U hφ0 hord i (Vfn ⟨true⟩) rfl hb
            exact ⟨s₁, by symm; dsimp only [τ]; rw [hs₁, ← mul_assoc,
              inv_mul_cancel₀ (LgUnit k i).ne_zero, one_mul]⟩
        refine ⟨s, ?_⟩
        symm
        have hs' : @Scheme.germToFunctionField (X'Sch k) _ _ hneW s = τ := hs
        calc (LgUnit k i).val * @Scheme.germToFunctionField (X'Sch k) _ _ hneW s
            = (LgUnit k i).val * τ := by rw [hs']
          _ = functionFieldPullback (fMor k) (hgen_fMor k) φ := by
              dsimp only [τ]; rw [← mul_assoc, mul_inv_cancel₀ (LgUnit k i).ne_zero, one_mul]
      · have hU_eq : U = U ⊓ punctOpen k := le_antisymm
          (fun x hx => ⟨hx, (mem_punctOpen_iff k x).mpr fun h0 => h0U (h0 ▸ hx)⟩) inf_le_left
        exact punctured_chart_section k U hφ0 hord i ((fMor k) ⁻¹ᵁ U ⊓ LWOpen k i)
          (by conv_lhs => rw [hU_eq]) hneW

structure BaseQ : Type u where
  down : ℚ

lemma BaseQ.ext {a b : BaseQ.{u}} (h : a.down = b.down) : a = b := by
  cases a; cases b; cases h; rfl

noncomputable instance instFieldBaseQ : Field BaseQ.{u} where
  add a b := ⟨a.down + b.down⟩
  add_assoc _ _ _ := BaseQ.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := BaseQ.ext (zero_add _)
  add_zero _ := BaseQ.ext (add_zero _)
  nsmul n a := ⟨n • a.down⟩
  nsmul_zero _ := BaseQ.ext (zero_nsmul _)
  nsmul_succ n a := BaseQ.ext (succ_nsmul a.down n)
  neg a := ⟨-a.down⟩
  sub a b := ⟨a.down - b.down⟩
  sub_eq_add_neg _ _ := BaseQ.ext (sub_eq_add_neg _ _)
  zsmul n a := ⟨n • a.down⟩
  zsmul_zero' _ := BaseQ.ext (zero_zsmul _)
  zsmul_succ' n a := BaseQ.ext (SubNegMonoid.zsmul_succ' n a.down)
  zsmul_neg' n a := BaseQ.ext (SubNegMonoid.zsmul_neg' n a.down)
  neg_add_cancel _ := BaseQ.ext (neg_add_cancel _)
  add_comm _ _ := BaseQ.ext (add_comm _ _)
  mul a b := ⟨a.down * b.down⟩
  left_distrib _ _ _ := BaseQ.ext (left_distrib _ _ _)
  right_distrib _ _ _ := BaseQ.ext (right_distrib _ _ _)
  zero_mul _ := BaseQ.ext (zero_mul _)
  mul_zero _ := BaseQ.ext (mul_zero _)
  mul_assoc _ _ _ := BaseQ.ext (mul_assoc _ _ _)
  one := ⟨1⟩
  one_mul _ := BaseQ.ext (one_mul _)
  mul_one _ := BaseQ.ext (mul_one _)
  natCast n := ⟨(n : ℚ)⟩
  natCast_zero := BaseQ.ext Nat.cast_zero
  natCast_succ n := BaseQ.ext (Nat.cast_succ n)
  intCast n := ⟨(n : ℚ)⟩
  intCast_ofNat _ := BaseQ.ext rfl
  intCast_negSucc _ := BaseQ.ext rfl
  npow n a := ⟨a.down ^ n⟩
  npow_zero _ := BaseQ.ext (pow_zero _)
  npow_succ n a := BaseQ.ext (pow_succ a.down n)
  mul_comm _ _ := BaseQ.ext (mul_comm _ _)
  inv a := ⟨a.down⁻¹⟩
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (congr_arg BaseQ.down h)⟩
  mul_inv_cancel a ha := BaseQ.ext (mul_inv_cancel₀ fun h => ha (BaseQ.ext h))
  inv_zero := BaseQ.ext inv_zero
  div a b := ⟨a.down / b.down⟩
  div_eq_mul_inv _ _ := BaseQ.ext (div_eq_mul_inv _ _)
  zpow n a := ⟨a.down ^ n⟩
  zpow_zero' _ := BaseQ.ext (zpow_zero _)
  zpow_succ' n a := BaseQ.ext (by
    change a.down ^ ((n + 1 : ℕ) : ℤ) = a.down ^ (n : ℤ) * a.down
    rw [zpow_natCast, zpow_natCast, pow_succ])
  zpow_neg' n a := BaseQ.ext (zpow_negSucc a.down n)
  nnqsmul q a := ⟨q • a.down⟩
  nnqsmul_def _ _ := BaseQ.ext (NNRat.smul_def _ _)
  qsmul q a := ⟨q • a.down⟩
  qsmul_def _ _ := BaseQ.ext (Rat.smul_def _ _)
  nnratCast q := ⟨q⟩
  nnratCast_def q := BaseQ.ext (NNRat.cast_def q)
  ratCast q := ⟨q⟩
  ratCast_def q := BaseQ.ext (Rat.cast_def q)

lemma disproof_univ (hmain : type_of% @OMA.S_mo_467254.main.{u}) : False := by
  have _ : CharZero BaseQ.{u} :=
    ⟨fun n m h => Nat.cast_injective (R := ℚ) (congr_arg BaseQ.down h)⟩
  let k : Type u := AlgebraicClosure BaseQ.{u}
  have _ : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap BaseQ.{u} k).injective
  exact floorQDiv_EDiv_ne_zero k <|
    hmain k (XSch k) (X'Sch k) (πX k) (πX' k) (fMor k)
      (isNormalVarietyOver_πX k) (isLogResolution_fMor k) (hgen_fMor k)
      (LDiv k) (EDiv k) (isEffectiveQDiv_EDiv k) (isExceptionalQDiv_EDiv k)
      (relQLinearEquiv_LDiv_EDiv k) (sheaf_eq_LDiv k)

end MO467254Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467254.main) := fun h =>
  MO467254Proof.disproof_univ h
