import OMAStatements.S_mo_171491
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Disproof of MO 171491 (Question 2 for the fppf topology)

We show that for every universe `u`, over the rational field `k = QField.{u}` (isomorphic to `ℚ`),
the affine commutative group scheme `F = prod_p mu_p = Spec(k[X_p : p prime] / (X_p^p - 1))`
defines a representable sheaf of abelian groups on `Sch_k = Over (Spec k)` whose degree-`1` fppf
sheaf cohomology `H^1_fppf(k, F)` is not isomorphic (even as an abstract abelian group) to its
degree-`1` canonical-topology sheaf cohomology `H^1_can(k, F)`:

1. The Kummer sequence `0 -> prod_p mu_p -> prod_p G_m -> prod_p G_m -> 0` (sending `(u_p)` to
   `(u_p^p)`) is short exact in the canonical topology because over any affine scheme `Spec R` and
   units `(r_p)`, the infinite Kummer algebra `R[X_p] / (X_p^p - r_p)` is free with nonempty basis
   of reduced monomials, hence faithfully flat (so an fpqc and therefore canonical cover). The
   connecting class of the constant family `(2)_p` has infinite order in `H^1_can(k, F)`, as `2^D`
   is not a `p`-th power in `ℚ` for any prime `p > D >= 1`.
2. Conversely, every class `xi` in `H^1_fppf(k, F)` is torsion: embedding `F` into an injective
   fppf sheaf `0 -> F -> I -> Q -> 0`, any preimage global section in `Q(Spec k)` lifts along an
   fppf cover, hence over `Spec M` for a finite Galois extension `M / k` (by Zariski's lemma and
   normal closure in characteristic zero); summing the lift over `Gal(M / k)` descends along the
   singleton fppf cover `Spec M -> Spec k` via the Galois splitting of `M tensor_k M`, killing
   `[M : k] • xi`.
-/

namespace MO171491Proof

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Limits Opposite

universe u

abbrev PrimeIdx : Type u := ULift.{u} { p : ℕ // Nat.Prime p }

abbrev PolyEmpty : Type u := MvPolynomial PEmpty.{u + 1} ℚ

abbrev QField : Type u := FractionRing PolyEmpty.{u}

lemma qField_equiv_rat : Nonempty (QField.{u} ≃+* ℚ) := by
  let e₀ : PolyEmpty.{u} ≃+* ℚ := (MvPolynomial.isEmptyAlgEquiv ℚ PEmpty.{u + 1}).toRingEquiv
  have hφ : ∀ y : nonZeroDivisors PolyEmpty.{u}, IsUnit (e₀.toRingHom y) := fun y =>
    Ne.isUnit (fun h => nonZeroDivisors.ne_zero y.2 (e₀.injective (h.trans e₀.map_zero.symm)))
  let lift : QField.{u} →+* ℚ := IsLocalization.lift hφ
  have hsurj : Function.Surjective lift := fun q =>
    ⟨algebraMap PolyEmpty.{u} QField.{u} (e₀.symm q), by
      rw [IsLocalization.lift_eq]
      exact e₀.apply_symm_apply q⟩
  exact ⟨RingEquiv.ofBijective lift ⟨lift.injective, hsurj⟩⟩

lemma qField_charZero : CharZero QField.{u} := by
  obtain ⟨e⟩ := qField_equiv_rat.{u}
  exact ⟨fun _ _ h => Nat.cast_injective (R := ℚ) (by simpa using congrArg e h)⟩

section KummerExt

variable (R : Type u) [CommRing R] (r : PrimeIdx.{u} → Rˣ)

noncomputable def kummerRelIdeal : Ideal (MvPolynomial PrimeIdx.{u} R) :=
  Ideal.span (Set.range fun p : PrimeIdx.{u} =>
    MvPolynomial.X p ^ p.down.1 - MvPolynomial.C (r p : R))

abbrev KummerAlg : Type u := MvPolynomial PrimeIdx.{u} R ⧸ kummerRelIdeal R r

def RedExp : Type u := { d : PrimeIdx.{u} →₀ ℕ // ∀ p : PrimeIdx.{u}, d p < p.down.1 }

def zeroRedExp : RedExp.{u} := ⟨0, fun p => p.down.2.pos⟩

noncomputable def expRem (e : PrimeIdx.{u} →₀ ℕ) : RedExp.{u} :=
  ⟨Finsupp.onFinset e.support (fun p => e p % p.down.1)
      (fun p hp => Finsupp.mem_support_iff.2 fun h0 => hp (by simp [h0])),
    fun p => Nat.mod_lt (e p) p.down.2.pos⟩

noncomputable def expCoeff (e : PrimeIdx.{u} →₀ ℕ) : R :=
  ∏ p ∈ e.support, (r p : R) ^ (e p / p.down.1)

noncomputable def kummerRedLin : MvPolynomial PrimeIdx.{u} R →ₗ[R] (RedExp.{u} →₀ R) where
  toFun f := ∑ e ∈ f.support,
    Finsupp.single (expRem e) (MvPolynomial.coeff e f * expCoeff R r e)
  map_add' f g := by
    classical
    let S := f.support ∪ g.support
    have hf : ∑ e ∈ f.support,
        Finsupp.single (expRem e) (MvPolynomial.coeff e f * expCoeff R r e) =
        ∑ e ∈ S, Finsupp.single (expRem e) (MvPolynomial.coeff e f * expCoeff R r e) :=
      Finset.sum_subset Finset.subset_union_left fun e _ he => by
        rw [MvPolynomial.notMem_support_iff.1 he, zero_mul, Finsupp.single_zero]
    have hg : ∑ e ∈ g.support,
        Finsupp.single (expRem e) (MvPolynomial.coeff e g * expCoeff R r e) =
        ∑ e ∈ S, Finsupp.single (expRem e) (MvPolynomial.coeff e g * expCoeff R r e) :=
      Finset.sum_subset Finset.subset_union_right fun e _ he => by
        rw [MvPolynomial.notMem_support_iff.1 he, zero_mul, Finsupp.single_zero]
    have hfg : ∑ e ∈ (f + g).support,
        Finsupp.single (expRem e) (MvPolynomial.coeff e (f + g) * expCoeff R r e) =
        ∑ e ∈ S, Finsupp.single (expRem e) (MvPolynomial.coeff e (f + g) * expCoeff R r e) :=
      Finset.sum_subset MvPolynomial.support_add fun e _ he => by
        rw [MvPolynomial.notMem_support_iff.1 he, zero_mul, Finsupp.single_zero]
    rw [hfg, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.coeff_add, add_mul, Finsupp.single_add]
  map_smul' c f := by
    classical
    dsimp
    have hcf : ∑ e ∈ (c • f).support,
        Finsupp.single (expRem e) (MvPolynomial.coeff e (c • f) * expCoeff R r e) =
        ∑ e ∈ f.support,
          Finsupp.single (expRem e) (MvPolynomial.coeff e (c • f) * expCoeff R r e) :=
      Finset.sum_subset MvPolynomial.support_smul fun e _ he => by
        rw [MvPolynomial.notMem_support_iff.1 he, zero_mul, Finsupp.single_zero]
    rw [hcf, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc, Finsupp.smul_single, smul_eq_mul]

lemma kummerRedLin_monomial (e : PrimeIdx.{u} →₀ ℕ) (a : R) :
    kummerRedLin R r (MvPolynomial.monomial e a) =
      Finsupp.single (expRem e) (a * expCoeff R r e) := by
  classical
  change ∑ d ∈ (MvPolynomial.monomial e a).support,
    Finsupp.single (expRem d) (MvPolynomial.coeff d (MvPolynomial.monomial e a) *
      expCoeff R r d) = _
  rw [Finset.sum_subset MvPolynomial.support_monomial_subset fun d _ hd => by
    rw [MvPolynomial.notMem_support_iff.1 hd, zero_mul, Finsupp.single_zero]]
  rw [Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

lemma expRem_add_prime (e : PrimeIdx.{u} →₀ ℕ) (p : PrimeIdx.{u}) :
    expRem (e + Finsupp.single p p.down.1) = expRem e := by
  apply Subtype.ext
  ext q
  change (e + Finsupp.single p p.down.1) q % q.down.1 = e q % q.down.1
  by_cases h : p = q
  · subst h
    simp [Nat.add_mod_right]
  · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne' h, add_zero]

lemma expCoeff_add_prime (e : PrimeIdx.{u} →₀ ℕ) (p : PrimeIdx.{u}) :
    expCoeff R r (e + Finsupp.single p p.down.1) = (r p : R) * expCoeff R r e := by
  classical
  let S : Finset PrimeIdx.{u} := insert p (e.support.erase p)
  have hp_not : p ∉ e.support.erase p := Finset.notMem_erase p e.support
  have h1 : expCoeff R r (e + Finsupp.single p p.down.1) =
      ∏ q ∈ S, (r q : R) ^ ((e + Finsupp.single p p.down.1) q / q.down.1) := by
    refine Finset.prod_subset (fun q hq => ?_) (fun q _ hq => ?_)
    · by_cases hqp : q = p
      · rw [hqp]
        exact Finset.mem_insert_self p _
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hqp, ?_⟩)
        rw [Finsupp.mem_support_iff] at hq ⊢
        intro h0
        apply hq
        rw [Finsupp.add_apply, h0, zero_add, Finsupp.single_eq_of_ne hqp]
    · rw [Finsupp.notMem_support_iff] at hq
      simp [hq]
  have h2 : expCoeff R r e = ∏ q ∈ S, (r q : R) ^ (e q / q.down.1) := by
    refine Finset.prod_subset (fun q hq => ?_) (fun q _ hq => ?_)
    · by_cases hqp : q = p
      · rw [hqp]
        exact Finset.mem_insert_self p _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hqp, hq⟩)
    · rw [Finsupp.notMem_support_iff] at hq
      simp [hq]
  rw [h1, h2, Finset.prod_insert hp_not, Finset.prod_insert hp_not]
  have hp_div : (e + Finsupp.single p p.down.1) p / p.down.1 = e p / p.down.1 + 1 := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same]
    exact Nat.add_div_right (e p) p.down.2.pos
  have hrest : ∏ q ∈ e.support.erase p,
      (r q : R) ^ ((e + Finsupp.single p p.down.1) q / q.down.1) =
      ∏ q ∈ e.support.erase p, (r q : R) ^ (e q / q.down.1) := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp : q ≠ p := (Finset.mem_erase.1 hq).1
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hqp, add_zero]
  rw [hp_div, hrest, pow_succ', mul_assoc]

lemma kummerRedLin_mul_gen (f : MvPolynomial PrimeIdx.{u} R) (p : PrimeIdx.{u}) :
    kummerRedLin R r (f * (MvPolynomial.X p ^ p.down.1 - MvPolynomial.C (r p : R))) = 0 := by
  refine MvPolynomial.induction_on' f (fun e a => ?_) (fun u v hu hv => by
    rw [add_mul, map_add, hu, hv, add_zero])
  have hmc : MvPolynomial.monomial e a * MvPolynomial.C (r p : R) =
      MvPolynomial.monomial e (a * (r p : R)) := by
    change MvPolynomial.monomial e a * MvPolynomial.monomial 0 (r p : R) = _
    rw [MvPolynomial.monomial_mul, add_zero]
  rw [mul_sub, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, hmc, map_sub,
    kummerRedLin_monomial, kummerRedLin_monomial, expRem_add_prime, expCoeff_add_prime,
    mul_one, mul_assoc]
  exact sub_self _

lemma kummerRedLin_vanishes {f : MvPolynomial PrimeIdx.{u} R}
    (hf : f ∈ kummerRelIdeal R r) : kummerRedLin R r f = 0 := by
  have hstrong : ∀ y ∈ kummerRelIdeal R r,
      ∀ q : MvPolynomial PrimeIdx.{u} R, kummerRedLin R r (q * y) = 0 := fun y hy =>
    Submodule.span_induction
      (by rintro _ ⟨p, rfl⟩ q; exact kummerRedLin_mul_gen R r q p)
      (fun q => by rw [mul_zero, map_zero])
      (fun a b _ _ ha hb q => by rw [mul_add, map_add, ha q, hb q, add_zero])
      (fun c a _ ha q => by rw [smul_eq_mul, ← mul_assoc]; exact ha (q * c)) hy
  simpa only [one_mul] using hstrong f hf 1

noncomputable def kummerRedQuot : KummerAlg R r →ₗ[R] (RedExp.{u} →₀ R) :=
  Submodule.liftQ ((kummerRelIdeal R r).restrictScalars R) (kummerRedLin R r)
    (fun _ hf => LinearMap.mem_ker.2 (kummerRedLin_vanishes R r hf))

noncomputable def kummerBasisVec (d : RedExp.{u}) : KummerAlg R r :=
  Ideal.Quotient.mk (kummerRelIdeal R r) (MvPolynomial.monomial d.1 1)

lemma kummerX_pow (p : PrimeIdx.{u}) :
    (Ideal.Quotient.mk (kummerRelIdeal R r) (MvPolynomial.X p)) ^ p.down.1 =
      algebraMap R (KummerAlg R r) (r p : R) := by
  rw [← sub_eq_zero]
  change (Ideal.Quotient.mk (kummerRelIdeal R r))
    (MvPolynomial.X p ^ p.down.1 - MvPolynomial.C (r p : R)) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨p, rfl⟩)

lemma monomial_eq_rem_in_quot (e : PrimeIdx.{u} →₀ ℕ) :
    Ideal.Quotient.mk (kummerRelIdeal R r) (MvPolynomial.monomial e (1 : R)) =
      expCoeff R r e • kummerBasisVec R r (expRem e) := by
  classical
  have hmk_pow : ∀ (p : PrimeIdx.{u}) (n : ℕ),
      Ideal.Quotient.mk (kummerRelIdeal R r)
        ((MvPolynomial.X p : MvPolynomial PrimeIdx.{u} R) ^ n) =
        algebraMap R (KummerAlg R r) ((r p : R) ^ (n / p.down.1)) *
          Ideal.Quotient.mk (kummerRelIdeal R r) (MvPolynomial.X p ^ (n % p.down.1)) := by
    intro p n
    conv_lhs => rw [← Nat.div_add_mod n p.down.1, pow_add, pow_mul, map_mul, map_pow, map_pow,
      kummerX_pow R r p, ← map_pow]
  have hmono : ∀ d : PrimeIdx.{u} →₀ ℕ,
      (MvPolynomial.monomial d (1 : R)) =
        ∏ p ∈ d.support, (MvPolynomial.X p : MvPolynomial PrimeIdx.{u} R) ^ d p := by
    intro d
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod]
  have hrem_prod : ∏ p ∈ e.support,
      Ideal.Quotient.mk (kummerRelIdeal R r)
        ((MvPolynomial.X p : MvPolynomial PrimeIdx.{u} R) ^ (e p % p.down.1)) =
      kummerBasisVec R r (expRem e) := by
    rw [kummerBasisVec, hmono (expRem e).1, map_prod]
    symm
    refine Finset.prod_subset (fun p hp => ?_) (fun p _ hp => ?_)
    · rw [Finsupp.mem_support_iff] at hp ⊢
      intro h0
      apply hp
      change e p % p.down.1 = 0
      simp [h0]
    · rw [Finsupp.notMem_support_iff] at hp
      change Ideal.Quotient.mk _ (MvPolynomial.X p ^ ((expRem e).1 p)) = 1
      rw [hp, pow_zero, map_one]
  rw [hmono e, map_prod]
  trans ∏ p ∈ e.support,
      (algebraMap R (KummerAlg R r) ((r p : R) ^ (e p / p.down.1)) *
        Ideal.Quotient.mk (kummerRelIdeal R r) (MvPolynomial.X p ^ (e p % p.down.1)))
  · exact Finset.prod_congr rfl fun p _ => hmk_pow p (e p)
  · rw [Finset.prod_mul_distrib, ← map_prod, hrem_prod]
    exact (Algebra.smul_def (expCoeff R r e) (kummerBasisVec R r (expRem e))).symm

lemma kummerRedQuot_mk (f : MvPolynomial PrimeIdx.{u} R) :
    kummerRedQuot R r (Ideal.Quotient.mk (kummerRelIdeal R r) f) = kummerRedLin R r f := rfl

noncomputable def kummerBasisEquiv : KummerAlg R r ≃ₗ[R] (RedExp.{u} →₀ R) :=
  LinearEquiv.ofLinearMap (kummerRedQuot R r)
    (Finsupp.linearCombination R (kummerBasisVec R r))
    (by
      refine Finsupp.lhom_ext' fun d => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
        Finsupp.linearCombination_single, one_smul, kummerBasisVec, kummerRedQuot_mk,
        kummerRedLin_monomial, one_mul]
      have hd_rem : expRem d.1 = d := Subtype.ext (Finsupp.ext fun p => Nat.mod_eq_of_lt (d.2 p))
      have hd_coeff : expCoeff R r d.1 = 1 :=
        Finset.prod_eq_one fun p _ => by rw [Nat.div_eq_of_lt (d.2 p), pow_zero]
      rw [hd_rem, hd_coeff])
    (by
      apply LinearMap.ext
      intro z
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine MvPolynomial.induction_on' f (fun e a => ?_) (fun u v hu hv => by
        simp only [map_add] at hu hv ⊢
        rw [hu, hv])
      simp only [LinearMap.comp_apply, LinearMap.id_apply, kummerRedQuot_mk,
        kummerRedLin_monomial, Finsupp.linearCombination_single, mul_smul,
        ← monomial_eq_rem_in_quot R r e]
      have ha : MvPolynomial.monomial e a = a • MvPolynomial.monomial e (1 : R) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [ha]
      exact (map_smul (Ideal.Quotient.mkₐ R (kummerRelIdeal R r)) a _).symm)

lemma kummerAlg_faithfullyFlat : Module.FaithfullyFlat R (KummerAlg R r) := by
  have _ : Module.Free R (KummerAlg R r) :=
    Module.Free.of_basis (Module.Basis.ofRepr (kummerBasisEquiv R r))
  have hflat : Module.Flat R (KummerAlg R r) := inferInstance
  rw [Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top]
  refine ⟨hflat, fun I htop => (Ideal.eq_top_iff_one I).2 ?_⟩
  let proj0 : KummerAlg R r →ₗ[R] R :=
    (Finsupp.lapply zeroRedExp.{u}).comp (kummerRedQuot R r)
  have hproj_one : proj0 1 = 1 := by
    have h1eq : (1 : KummerAlg R r) =
        Ideal.Quotient.mk (kummerRelIdeal R r) (MvPolynomial.monomial 0 1) := rfl
    rw [h1eq]
    simp only [proj0, LinearMap.comp_apply, Finsupp.lapply_apply, kummerRedQuot_mk,
      kummerRedLin_monomial, one_mul]
    have hr0 : expRem (0 : PrimeIdx.{u} →₀ ℕ) = zeroRedExp.{u} :=
      Subtype.ext (Finsupp.ext fun _ => Nat.zero_mod _)
    have hc0 : expCoeff R r 0 = 1 := by simp [expCoeff]
    rw [hr0, hc0, Finsupp.single_eq_same]
  have hmem : ∀ z ∈ I • (⊤ : Submodule R (KummerAlg R r)), proj0 z ∈ I := fun z hz =>
    Submodule.smul_induction_on hz
      (fun a ha x _ => by
        rw [map_smul, smul_eq_mul]
        exact I.mul_mem_right (proj0 x) ha)
      (fun _ _ hx hy => by
        rw [map_add]
        exact I.add_mem hx hy)
  have h1 : (1 : KummerAlg R r) ∈ I • (⊤ : Submodule R (KummerAlg R r)) := by
    rw [htop]
    trivial
  simpa [hproj_one] using hmem 1 h1

noncomputable def kummerRoot (p : PrimeIdx.{u}) : (KummerAlg R r)ˣ :=
  let x : KummerAlg R r := Ideal.Quotient.mk (kummerRelIdeal R r) (MvPolynomial.X p)
  let rinv : R := ↑((r p)⁻¹)
  let y : KummerAlg R r := x ^ (p.down.1 - 1) * algebraMap R (KummerAlg R r) rinv
  have hxy : x * y = 1 := by
    dsimp only [x, y, rinv]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel p.down.2.pos, kummerX_pow, ← map_mul,
      Units.mul_inv, map_one]
  ⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩

lemma kummerRoot_pow (p : PrimeIdx.{u}) :
    kummerRoot R r p ^ p.down.1 =
      Units.map (algebraMap R (KummerAlg R r)).toMonoidHom (r p) :=
  Units.ext (kummerX_pow R r p)

end KummerExt

section MainProof

noncomputable abbrev baseSpec : Scheme.{u} := Spec (CommRingCat.of QField.{u})

abbrev SchQ : Type (u + 1) := Over baseSpec.{u}

noncomputable abbrev fppfQ : GrothendieckTopology SchQ.{u} :=
  Scheme.fppfTopology.over baseSpec.{u}

noncomputable abbrev canQ : GrothendieckTopology SchQ.{u} :=
  Sheaf.canonicalTopology SchQ.{u}

def MuSubgroup (R : Type u) [CommRing R] : Subgroup (PrimeIdx.{u} → Rˣ) where
  carrier := { u | ∀ p : PrimeIdx.{u}, u p ^ p.down.1 = 1 }
  mul_mem' := fun {a b} ha hb p => by
    change (a p * b p) ^ p.down.1 = 1
    rw [mul_pow, ha p, hb p, one_mul]
  one_mem' := fun _ => one_pow _
  inv_mem' := fun {a} ha p => by
    change (a p)⁻¹ ^ p.down.1 = 1
    rw [inv_pow, ha p, inv_one]

abbrev MuProd (R : Type u) [CommRing R] : Type u := Additive (MuSubgroup.{u} R)

def muProdMap {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    MuProd.{u} R →+ MuProd.{u} S where
  toFun u := Additive.ofMul
    ⟨fun p => Units.map φ.toMonoidHom ((Additive.toMul u).1 p), fun p => by
      rw [← map_pow, (Additive.toMul u).2 p, map_one]⟩
  map_zero' := Subtype.ext (funext fun _ => map_one (Units.map φ.toMonoidHom))
  map_add' a b := Subtype.ext (funext fun p =>
    map_mul (Units.map φ.toMonoidHom) ((Additive.toMul a).1 p) ((Additive.toMul b).1 p))

noncomputable def muProdPresheaf : (SchQ.{u})ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of (MuProd.{u} Γ(T.unop.left, ⊤))
  map f := AddCommGrpCat.ofHom (muProdMap f.unop.left.appTop.hom)
  map_id _ := AddCommGrpCat.ext fun _ => Subtype.ext (funext fun _ => Units.ext rfl)
  map_comp _ _ := AddCommGrpCat.ext fun _ => Subtype.ext (funext fun _ => Units.ext rfl)

abbrev GmProd (R : Type u) [CommRing R] : Type u := Additive (PrimeIdx.{u} → Rˣ)

def gmProdMap {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    GmProd.{u} R →+ GmProd.{u} S where
  toFun u := Additive.ofMul (fun p => Units.map φ.toMonoidHom (Additive.toMul u p))
  map_zero' := funext fun _ => map_one (Units.map φ.toMonoidHom)
  map_add' a b := funext fun p =>
    map_mul (Units.map φ.toMonoidHom) (Additive.toMul a p) (Additive.toMul b p)

noncomputable def gmProdPresheaf : (SchQ.{u})ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of (GmProd.{u} Γ(T.unop.left, ⊤))
  map f := AddCommGrpCat.ofHom (gmProdMap f.unop.left.appTop.hom)
  map_id _ := AddCommGrpCat.ext fun _ => funext fun _ => Units.ext rfl
  map_comp _ _ := AddCommGrpCat.ext fun _ => funext fun _ => Units.ext rfl

noncomputable def toSpecHom {A : Type u} [CommRing A] (X : Scheme.{u})
    (φ : A →+* Γ(X, ⊤)) : X ⟶ Spec (CommRingCat.of A) :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)

lemma toSpecHom_appTop {A : Type u} [CommRing A] (X : Scheme.{u}) (φ : A →+* Γ(X, ⊤)) :
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (toSpecHom X φ).appTop).hom = φ := by
  ext a
  have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  have h1 := congrArg (fun m => (m ≫ X.toSpecΓ.appTop).hom a) hnat.symm
  have h2 := congrArg (fun m => m.hom ((Scheme.ΓSpecIso Γ(X, ⊤)).inv.hom (φ a)))
    (Scheme.toSpecΓ_appTop X)
  have h3 : ((Scheme.ΓSpecIso Γ(X, ⊤)).inv ≫ (Scheme.ΓSpecIso Γ(X, ⊤)).hom).hom (φ a) = φ a := by
    rw [Iso.inv_hom_id]; rfl
  exact h1.trans (h2.trans h3)

lemma eq_toSpecHom {A : Type u} [CommRing A] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A)) :
    toSpecHom X ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appTop).hom = g := by
  dsimp only [toSpecHom]
  have h : CommRingCat.ofHom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appTop).hom =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appTop := rfl
  rw [h, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc]
  have hiso : (Spec (CommRingCat.of A)).toSpecΓ ≫
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv = 𝟙 _ :=
    ΓSpec.adjunction.right_triangle_components (op (CommRingCat.of A))
  rw [hiso, Category.comp_id]

noncomputable def overSpecHomEquiv {A : Type u} [CommRing A]
    (α : CommRingCat.of QField.{u} ⟶ CommRingCat.of A) (T : SchQ.{u}) :
    (T ⟶ Over.mk (Spec.map α)) ≃
      { φ : A →+* Γ(T.left, ⊤) //
        φ.comp α.hom =
          T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of QField.{u})).inv.hom } :=
  { toFun := fun g =>
      ⟨((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.left.appTop).hom, by
        ext q
        have hw : g.left ≫ Spec.map α = T.hom := Over.w g
        have hnat := Scheme.ΓSpecIso_inv_naturality α
        have h1 : g.left.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (α.hom q)) =
            g.left.appTop.hom ((Spec.map α).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of QField.{u})).inv.hom q)) :=
          congrArg (fun m => (m ≫ g.left.appTop).hom q) hnat
        have h2 : (g.left ≫ Spec.map α).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of QField.{u})).inv.hom q) =
            T.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of QField.{u})).inv.hom q) :=
          congrArg (fun m => m.appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of QField.{u})).inv.hom q)) hw
        exact h1.trans h2⟩
    invFun := fun φ =>
      Over.homMk (toSpecHom T.left φ.1) (by
        dsimp only [toSpecHom, Over.mk_hom]
        rw [Category.assoc, ← Spec.map_comp]
        have hcomp : α ≫ CommRingCat.ofHom φ.1 =
            (Scheme.ΓSpecIso (CommRingCat.of QField.{u})).inv ≫ T.hom.appTop :=
          CommRingCat.hom_ext (RingHom.ext fun q => congrArg (fun f => f q) φ.2)
        rw [hcomp]
        exact eq_toSpecHom T.hom)
    left_inv := fun g => Over.OverMorphism.ext (eq_toSpecHom g.left)
    right_inv := fun φ => Subtype.ext (toSpecHom_appTop T.left φ.1) }

lemma overSpecHomEquiv_natural {A : Type u} [CommRing A]
    (α : CommRingCat.of QField.{u} ⟶ CommRingCat.of A)
    {T₁ T₂ : SchQ.{u}} (f : T₂ ⟶ T₁)
    (g : T₁ ⟶ Over.mk (Spec.map α)) :
    (overSpecHomEquiv α T₂ (f ≫ g)).1 =
      f.left.appTop.hom.comp (overSpecHomEquiv α T₁ g).1 := by
  ext
  rfl

noncomputable def muRepIdeal : Ideal (MvPolynomial PrimeIdx.{u} QField.{u}) :=
  Ideal.span (Set.range fun p : PrimeIdx.{u} => MvPolynomial.X p ^ p.down.1 - 1)

abbrev MuRepRing : Type u := MvPolynomial PrimeIdx.{u} QField.{u} ⧸ muRepIdeal.{u}

lemma muProdPresheaf_isRepresentable :
    (muProdPresheaf.{u} ⋙ forget AddCommGrpCat.{u}).IsRepresentable := by
  let αMu : CommRingCat.of QField.{u} ⟶ CommRingCat.of MuRepRing.{u} :=
    CommRingCat.ofHom (MvPolynomial.C (R := QField.{u}) (σ := PrimeIdx.{u})) ≫
      CommRingCat.ofHom (Ideal.Quotient.mk muRepIdeal.{u})
  let X₀ : SchQ.{u} := Over.mk (Spec.map αMu)
  have hmk_pow : ∀ p : PrimeIdx.{u},
      (Ideal.Quotient.mk muRepIdeal.{u} (MvPolynomial.X p)) ^ p.down.1 = 1 := fun p => by
    rw [← sub_eq_zero, ← map_pow, ← map_one (Ideal.Quotient.mk muRepIdeal.{u}), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨p, rfl⟩)
  let eObj : ∀ T : SchQ.{u}, (T ⟶ X₀) ≃ MuProd.{u} Γ(T.left, ⊤) := fun T =>
    (overSpecHomEquiv αMu T).trans
      { toFun := fun φ => Additive.ofMul
          ⟨fun p =>
            let x := φ.1 (Ideal.Quotient.mk muRepIdeal.{u} (MvPolynomial.X p))
            have hxp : x ^ p.down.1 = 1 := by
              dsimp only [x]
              rw [← map_pow, hmk_pow p, map_one]
            have hmul : x * x ^ (p.down.1 - 1) = 1 := by
              rw [← pow_succ', Nat.sub_add_cancel p.down.2.pos, hxp]
            ⟨x, x ^ (p.down.1 - 1), hmul, by rw [mul_comm]; exact hmul⟩,
           fun p => Units.ext (by
            change φ.1 (Ideal.Quotient.mk muRepIdeal.{u} (MvPolynomial.X p)) ^ p.down.1 = 1
            rw [← map_pow, hmk_pow p, map_one])⟩
        invFun := fun u =>
          let c : QField.{u} →+* Γ(T.left, ⊤) :=
            T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of QField.{u})).inv.hom
          let ψ : MvPolynomial PrimeIdx.{u} QField.{u} →+* Γ(T.left, ⊤) :=
            MvPolynomial.eval₂Hom c (fun p => ((Additive.toMul u).1 p : Γ(T.left, ⊤)))
          have hker : muRepIdeal.{u} ≤ RingHom.ker ψ := Ideal.span_le.2 (by
            rintro _ ⟨p, rfl⟩
            change ψ (MvPolynomial.X p ^ p.down.1 - 1) = 0
            simp only [ψ, map_sub, map_pow, map_one, MvPolynomial.eval₂Hom_X']
            rw [show ((Additive.toMul u).1 p : Γ(T.left, ⊤)) ^ p.down.1 = 1 from
              congrArg Units.val ((Additive.toMul u).2 p), sub_self])
          ⟨Ideal.Quotient.lift muRepIdeal.{u} ψ hker, by
            ext q
            exact MvPolynomial.eval₂Hom_C c _ q⟩
        left_inv := fun φ => by
          apply Subtype.ext
          apply Ideal.Quotient.ringHom_ext
          apply MvPolynomial.ringHom_ext
          · intro q
            exact (MvPolynomial.eval₂Hom_C _ _ q).trans (congrArg (fun f => f q) φ.2).symm
          · intro p
            simp
        right_inv := fun u => by
          apply Subtype.ext
          funext p
          exact Units.ext (MvPolynomial.eval₂Hom_X' _ _ p) }
  refine ⟨X₀, ⟨{ homEquiv := fun {T} => eObj T, homEquiv_comp := fun {T₁ T₂} f g => ?_ }⟩⟩
  apply Subtype.ext
  funext p
  exact Units.ext (show ((overSpecHomEquiv αMu T₁) (f ≫ g)).1
      (Ideal.Quotient.mk muRepIdeal.{u} (MvPolynomial.X p)) =
      (f.left.appTop.hom.comp ((overSpecHomEquiv αMu T₂) g).1)
        (Ideal.Quotient.mk muRepIdeal.{u} (MvPolynomial.X p)) from
    congrArg (fun h => h (Ideal.Quotient.mk muRepIdeal.{u} (MvPolynomial.X p)))
      (overSpecHomEquiv_natural αMu f g))

noncomputable def gmRepIdeal : Ideal (MvPolynomial (PrimeIdx.{u} × Bool) QField.{u}) :=
  Ideal.span (Set.range fun p : PrimeIdx.{u} =>
    MvPolynomial.X (p, true) * MvPolynomial.X (p, false) - 1)

abbrev GmRepRing : Type u := MvPolynomial (PrimeIdx.{u} × Bool) QField.{u} ⧸ gmRepIdeal.{u}

lemma gmProdPresheaf_isRepresentable :
    (gmProdPresheaf.{u} ⋙ forget AddCommGrpCat.{u}).IsRepresentable := by
  let αGm : CommRingCat.of QField.{u} ⟶ CommRingCat.of GmRepRing.{u} :=
    CommRingCat.ofHom (MvPolynomial.C (R := QField.{u}) (σ := PrimeIdx.{u} × Bool)) ≫
      CommRingCat.ofHom (Ideal.Quotient.mk gmRepIdeal.{u})
  let X₀ : SchQ.{u} := Over.mk (Spec.map αGm)
  have hmk_mul : ∀ p : PrimeIdx.{u},
      Ideal.Quotient.mk gmRepIdeal.{u} (MvPolynomial.X (p, true)) *
        Ideal.Quotient.mk gmRepIdeal.{u} (MvPolynomial.X (p, false)) = 1 := fun p => by
    rw [← sub_eq_zero, ← map_mul, ← map_one (Ideal.Quotient.mk gmRepIdeal.{u}), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨p, rfl⟩)
  let eObj : ∀ T : SchQ.{u}, (T ⟶ X₀) ≃ GmProd.{u} Γ(T.left, ⊤) := fun T =>
    (overSpecHomEquiv αGm T).trans
      { toFun := fun φ => Additive.ofMul fun p =>
          let x := φ.1 (Ideal.Quotient.mk gmRepIdeal.{u} (MvPolynomial.X (p, true)))
          let y := φ.1 (Ideal.Quotient.mk gmRepIdeal.{u} (MvPolynomial.X (p, false)))
          have hxy : x * y = 1 := by
            dsimp only [x, y]
            rw [← map_mul, hmk_mul p, map_one]
          ⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩
        invFun := fun u =>
          let c : QField.{u} →+* Γ(T.left, ⊤) :=
            T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of QField.{u})).inv.hom
          let ψ : MvPolynomial (PrimeIdx.{u} × Bool) QField.{u} →+* Γ(T.left, ⊤) :=
            MvPolynomial.eval₂Hom c
              (fun pb => if pb.2 then (Additive.toMul u pb.1 : Γ(T.left, ⊤))
                else ↑((Additive.toMul u pb.1)⁻¹))
          have hker : gmRepIdeal.{u} ≤ RingHom.ker ψ := Ideal.span_le.2 (by
            rintro _ ⟨p, rfl⟩
            change ψ (MvPolynomial.X (p, true) * MvPolynomial.X (p, false) - 1) = 0
            simp [ψ])
          ⟨Ideal.Quotient.lift gmRepIdeal.{u} ψ hker, by
            ext q
            exact MvPolynomial.eval₂Hom_C c _ q⟩
        left_inv := fun φ => by
          apply Subtype.ext
          apply Ideal.Quotient.ringHom_ext
          apply MvPolynomial.ringHom_ext
          · intro q
            exact (MvPolynomial.eval₂Hom_C _ _ q).trans (congrArg (fun f => f q) φ.2).symm
          · rintro ⟨p, b⟩
            cases b <;> simp
        right_inv := fun u => by
          funext p
          exact Units.ext (MvPolynomial.eval₂Hom_X' _ _ (p, true)) }
  refine ⟨X₀, ⟨{ homEquiv := fun {T} => eObj T, homEquiv_comp := fun {T₁ T₂} f g => ?_ }⟩⟩
  funext p
  exact Units.ext (show ((overSpecHomEquiv αGm T₁) (f ≫ g)).1
      (Ideal.Quotient.mk gmRepIdeal.{u} (MvPolynomial.X (p, true))) =
      (f.left.appTop.hom.comp ((overSpecHomEquiv αGm T₂) g).1)
        (Ideal.Quotient.mk gmRepIdeal.{u} (MvPolynomial.X (p, true))) from
    congrArg (fun h => h (Ideal.Quotient.mk gmRepIdeal.{u} (MvPolynomial.X (p, true))))
      (overSpecHomEquiv_natural αGm f g))

noncomputable abbrev muCanSheaf : Sheaf canQ.{u} AddCommGrpCat.{u + 1} :=
  OMA.S_mo_171491.representableAbSheaf canQ.{u} muProdPresheaf.{u} muProdPresheaf_isRepresentable

noncomputable abbrev gmCanSheaf : Sheaf canQ.{u} AddCommGrpCat.{u + 1} :=
  OMA.S_mo_171491.representableAbSheaf canQ.{u} gmProdPresheaf.{u} gmProdPresheaf_isRepresentable

noncomputable abbrev muFppfSheaf : Sheaf fppfQ.{u} AddCommGrpCat.{u + 1} :=
  OMA.S_mo_171491.representableAbSheaf fppfQ.{u} muProdPresheaf.{u} muProdPresheaf_isRepresentable

lemma enoughInjectives_fppfQ : EnoughInjectives (Sheaf fppfQ.{u} AddCommGrpCat.{u + 1}) := by
  have _ : EssentiallySmall.{u + 1} SchQ.{u} :=
    essentiallySmall_of_small_of_locallySmall.{u + 1} SchQ.{u}
  have _ : IsGrothendieckAbelian.{u + 1} (Sheaf fppfQ.{u} AddCommGrpCat.{u + 1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u + 1} fppfQ.{u} AddCommGrpCat.{u + 1}
  exact inferInstance

noncomputable def kummerInclPre : muProdPresheaf.{u} ⟶ gmProdPresheaf.{u} where
  app _ := AddCommGrpCat.ofHom
    { toFun := fun u => Additive.ofMul (Additive.toMul u).1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  naturality _ _ _ := rfl

noncomputable def kummerPowPre : gmProdPresheaf.{u} ⟶ gmProdPresheaf.{u} where
  app _ := AddCommGrpCat.ofHom
    { toFun := fun u => Additive.ofMul fun p : PrimeIdx.{u} => (Additive.toMul u p) ^ p.down.1
      map_zero' := funext fun _ => one_pow _
      map_add' := fun a b => funext fun p =>
        mul_pow (Additive.toMul a p) (Additive.toMul b p) p.down.1 }
  naturality _ _ f := AddCommGrpCat.ext fun u =>
    funext fun p => (map_pow (Units.map f.unop.left.appTop.hom.toMonoidHom)
      (Additive.toMul u p) p.down.1).symm

def uliftAddEquiv (G : AddCommGrpCat.{u}) :
    (AddCommGrpCat.uliftFunctor.{u + 1, u}.obj G) ≃+ G :=
  AddEquiv.ulift

noncomputable def gmObjEquiv (J : GrothendieckTopology SchQ.{u}) [J.Subcanonical]
    (T : (SchQ.{u})ᵒᵖ) :
    (OMA.S_mo_171491.representableAbSheaf J gmProdPresheaf.{u}
      gmProdPresheaf_isRepresentable.{u}).obj.obj T ≃+ GmProd.{u} Γ(T.unop.left, ⊤) :=
  uliftAddEquiv (gmProdPresheaf.{u}.obj T)

noncomputable def muObjEquiv (J : GrothendieckTopology SchQ.{u}) [J.Subcanonical]
    (T : (SchQ.{u})ᵒᵖ) :
    (OMA.S_mo_171491.representableAbSheaf J muProdPresheaf.{u}
      muProdPresheaf_isRepresentable.{u}).obj.obj T ≃+ MuProd.{u} Γ(T.unop.left, ⊤) :=
  uliftAddEquiv (muProdPresheaf.{u}.obj T)

noncomputable def kummerIncl : muCanSheaf.{u} ⟶ gmCanSheaf.{u} where
  hom := ((Functor.whiskeringRight _ _ _).obj
    AddCommGrpCat.uliftFunctor.{u + 1, u}).map kummerInclPre.{u}

noncomputable def kummerPow : gmCanSheaf.{u} ⟶ gmCanSheaf.{u} where
  hom := ((Functor.whiskeringRight _ _ _).obj
    AddCommGrpCat.uliftFunctor.{u + 1, u}).map kummerPowPre.{u}

lemma gmObjEquiv_kummerIncl (T : (SchQ.{u})ᵒᵖ) (u : muCanSheaf.{u}.obj.obj T) :
    Additive.toMul (gmObjEquiv canQ.{u} T (kummerIncl.{u}.hom.app T u)) =
      (Additive.toMul (muObjEquiv canQ.{u} T u)).1 := rfl

lemma gmObjEquiv_kummerPow (T : (SchQ.{u})ᵒᵖ) (u : gmCanSheaf.{u}.obj.obj T) (p : PrimeIdx.{u}) :
    Additive.toMul (gmObjEquiv canQ.{u} T (kummerPow.{u}.hom.app T u)) p =
      (Additive.toMul (gmObjEquiv canQ.{u} T u) p) ^ p.down.1 := rfl

lemma kummerIncl_comp_pow : kummerIncl.{u} ≫ kummerPow.{u} = 0 :=
  Sheaf.hom_ext (NatTrans.ext (funext fun T => AddCommGrpCat.ext fun u =>
    (gmObjEquiv canQ.{u} T).injective
      (show Additive.toMul (gmObjEquiv canQ.{u} T
            (kummerPow.{u}.hom.app T (kummerIncl.{u}.hom.app T u))) = 1 from
        funext fun p => (Additive.toMul (muObjEquiv canQ.{u} T u)).2 p)))

lemma kummerPow_epi : Epi kummerPow.{u} := by
  rw [← Sheaf.isLocallySurjective_iff_epi']
  constructor
  intro T y
  have hle : Scheme.fpqcTopology.over baseSpec.{u} ≤ canQ.{u} :=
    GrothendieckTopology.le_canonical (Scheme.fpqcTopology.over baseSpec.{u})
  apply hle T
  rw [GrothendieckTopology.mem_over_iff]
  let 𝒰 := T.left.affineCover
  have hzar : 𝒰.sieve₀ ∈ Scheme.fpqcTopology T.left :=
    Scheme.zariskiTopology_le_fpqcTopology T.left
      (Precoverage.generate_mem_toGrothendieck 𝒰.mem₀)
  refine Scheme.fpqcTopology.transitive hzar _ fun W _ hg => ?_
  obtain ⟨_, h, _, ⟨i⟩, rfl⟩ := hg
  rw [Sieve.pullback_comp]
  refine Scheme.fpqcTopology.pullback_stable h ?_
  let R0 : Type u := Γ(𝒰.X i, ⊤)
  let RC : CommRingCat.{u} := CommRingCat.of R0
  let fSpec : Spec RC ⟶ T.left := (𝒰.X i).isoSpec.inv ≫ 𝒰.f i
  have hpb : Sieve.pullback (𝒰.f i)
      ((Sieve.overEquiv T) (Presheaf.imageSieve kummerPow.{u}.hom y)) =
      Sieve.pullback (𝒰.X i).isoSpec.hom (Sieve.pullback fSpec
        ((Sieve.overEquiv T) (Presheaf.imageSieve kummerPow.{u}.hom y))) := by
    rw [← Sieve.pullback_comp, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [hpb]
  refine Scheme.fpqcTopology.pullback_stable (𝒰.X i).isoSpec.hom ?_
  let gOver : Over.mk (fSpec ≫ T.hom) ⟶ T := Over.homMk fSpec rfl
  let yR : PrimeIdx.{u} → Γ(Spec RC, ⊤)ˣ :=
    Additive.toMul (gmObjEquiv canQ.{u} (op (Over.mk (fSpec ≫ T.hom)))
      (gmCanSheaf.{u}.obj.map gOver.op y))
  let eR : R0 ≃+* Γ(Spec RC, ⊤) := (Scheme.ΓSpecIso RC).symm.commRingCatIsoToRingEquiv
  let r : PrimeIdx.{u} → R0ˣ := fun p => Units.map eR.symm.toRingHom.toMonoidHom (yR p)
  have _ : Module.FaithfullyFlat R0 (KummerAlg R0 r) := kummerAlg_faithfullyFlat R0 r
  have _ : Module.Flat R0 (KummerAlg R0 r) := inferInstance
  let φR : RC ⟶ CommRingCat.of (KummerAlg R0 r) :=
    CommRingCat.ofHom (algebraMap R0 (KummerAlg R0 r))
  let π : Spec (CommRingCat.of (KummerAlg R0 r)) ⟶ Spec RC := Spec.map φR
  have _ : Flat π := HasRingHomProperty.Spec_iff.2 (by
    rw [show φR.hom = algebraMap R0 (KummerAlg R0 r) from rfl, RingHom.flat_algebraMap_iff]
    infer_instance)
  have _ : Surjective π :=
    ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R0) (B := KummerAlg R0 r)⟩
  have hcov : Sieve.generate (Presieve.singleton π) ∈
      Scheme.fpqcTopology (Spec RC) :=
    Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fpqcPrecoverage π)
  refine Scheme.fpqcTopology.superset_covering ?_ hcov
  rintro V _ ⟨_, l, _, ⟨⟩, rfl⟩
  rw [Sieve.pullback_apply, Sieve.overEquiv_iff]
  let TV : SchQ.{u} := Over.mk (((l ≫ π) ≫ fSpec) ≫ T.hom)
  let πOver : TV ⟶ T := Over.homMk ((l ≫ π) ≫ fSpec) rfl
  show Presheaf.imageSieve kummerPow.{u}.hom y πOver
  let eB : KummerAlg R0 r →+* Γ(Spec (CommRingCat.of (KummerAlg R0 r)), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (KummerAlg R0 r))).inv.hom
  let xV : gmCanSheaf.{u}.obj.obj (op TV) :=
    (gmObjEquiv canQ.{u} (op TV)).symm (Additive.ofMul fun p : PrimeIdx.{u} =>
      Units.map (l.appTop.hom.comp eB).toMonoidHom (kummerRoot R0 r p))
  refine ⟨xV, ?_⟩
  apply (gmObjEquiv canQ.{u} (op TV)).injective
  apply Equiv.injective Additive.toMul
  funext p
  rw [gmObjEquiv_kummerPow]
  have hxV : Additive.toMul (gmObjEquiv canQ.{u} (op TV) xV) p =
      Units.map (l.appTop.hom.comp eB).toMonoidHom (kummerRoot R0 r p) :=
    congrArg (fun (v : GmProd.{u} Γ(TV.left, ⊤)) => Additive.toMul v p)
      ((gmObjEquiv canQ.{u} (op TV)).apply_symm_apply _)
  rw [hxV, ← map_pow, kummerRoot_pow]
  apply Units.ext
  have hnat := Scheme.ΓSpecIso_inv_naturality φR
  have h1 : eB (algebraMap R0 (KummerAlg R0 r) (r p : R0)) =
      π.appTop.hom (eR (r p : R0)) :=
    congrArg (fun m => m.hom (r p : R0)) hnat
  have her : eR (r p : R0) = (yR p : Γ(Spec RC, ⊤)) := eR.apply_symm_apply _
  change l.appTop.hom (eB (algebraMap R0 (KummerAlg R0 r) (r p : R0))) =
    (l ≫ π).appTop.hom (yR p : Γ(Spec RC, ⊤))
  rw [h1, her]
  rfl

lemma kummerShortExact :
    (ShortComplex.mk kummerIncl.{u} kummerPow.{u} kummerIncl_comp_pow.{u}).ShortExact where
  mono_f := ⟨fun a b hab => Sheaf.hom_ext (NatTrans.ext (funext fun T =>
    AddCommGrpCat.ext fun z => (muObjEquiv canQ.{u} T).injective (Subtype.ext
      (congrArg (fun m : _ ⟶ gmCanSheaf.{u} =>
        Additive.toMul (gmObjEquiv canQ.{u} T (m.hom.app T z))) hab))))⟩
  epi_g := kummerPow_epi.{u}
  exact :=
    ShortComplex.exact_of_f_is_kernel _
      (Fork.IsLimit.mk _
        (fun s =>
          { hom :=
              { app := fun T => AddCommGrpCat.ofHom
                  { toFun := fun w =>
                      (muObjEquiv canQ.{u} T).symm (Additive.ofMul
                        ⟨Additive.toMul (gmObjEquiv canQ.{u} T (s.ι.hom.app T w)),
                          fun p => congrArg (fun m =>
                            Additive.toMul (gmObjEquiv canQ.{u} T (m.hom.app T w)) p)
                            s.condition⟩)
                    map_zero' := (muObjEquiv canQ.{u} T).injective (by
                      have h0 : gmObjEquiv canQ.{u} T (s.ι.hom.app T 0) = 0 := by
                        rw [map_zero, map_zero]
                      exact ((muObjEquiv canQ.{u} T).apply_symm_apply _).trans
                        ((Subtype.ext (congrArg Additive.toMul h0)).trans
                          (muObjEquiv canQ.{u} T).map_zero.symm))
                    map_add' := fun a b => (muObjEquiv canQ.{u} T).injective (by
                      have hab : gmObjEquiv canQ.{u} T (s.ι.hom.app T (a + b)) =
                          gmObjEquiv canQ.{u} T (s.ι.hom.app T a) +
                            gmObjEquiv canQ.{u} T (s.ι.hom.app T b) := by
                        rw [map_add, map_add]
                      have hsub : (Additive.ofMul
                          ⟨Additive.toMul (gmObjEquiv canQ.{u} T (s.ι.hom.app T (a + b))),
                            fun p => congrArg (fun m => Additive.toMul
                              (gmObjEquiv canQ.{u} T (m.hom.app T (a + b))) p) s.condition⟩ :
                            MuProd.{u} Γ(T.unop.left, ⊤)) =
                          Additive.ofMul
                            ⟨Additive.toMul (gmObjEquiv canQ.{u} T (s.ι.hom.app T a)),
                              fun p => congrArg (fun m => Additive.toMul
                                (gmObjEquiv canQ.{u} T (m.hom.app T a)) p) s.condition⟩ +
                          Additive.ofMul
                            ⟨Additive.toMul (gmObjEquiv canQ.{u} T (s.ι.hom.app T b)),
                              fun p => congrArg (fun m => Additive.toMul
                                (gmObjEquiv canQ.{u} T (m.hom.app T b)) p) s.condition⟩ :=
                        Subtype.ext (congrArg Additive.toMul hab)
                      have hsum := congrArg₂ (· + ·)
                        ((muObjEquiv canQ.{u} T).apply_symm_apply
                          (Additive.ofMul
                            ⟨Additive.toMul (gmObjEquiv canQ.{u} T (s.ι.hom.app T a)),
                              fun p => congrArg (fun m => Additive.toMul
                                (gmObjEquiv canQ.{u} T (m.hom.app T a)) p) s.condition⟩)).symm
                        ((muObjEquiv canQ.{u} T).apply_symm_apply
                          (Additive.ofMul
                            ⟨Additive.toMul (gmObjEquiv canQ.{u} T (s.ι.hom.app T b)),
                              fun p => congrArg (fun m => Additive.toMul
                                (gmObjEquiv canQ.{u} T (m.hom.app T b)) p) s.condition⟩)).symm
                      exact ((muObjEquiv canQ.{u} T).apply_symm_apply _).trans
                        (hsub.trans (hsum.trans ((muObjEquiv canQ.{u} T).map_add _ _).symm))) }
                naturality := fun T₁ T₂ f => AddCommGrpCat.ext fun w => by
                  apply (muObjEquiv canQ.{u} T₂).injective
                  apply Subtype.ext
                  exact congrArg (fun m => Additive.toMul (gmObjEquiv canQ.{u} T₂ (m w)))
                    (s.ι.hom.naturality f) } })
        (fun s => Sheaf.hom_ext (NatTrans.ext (funext fun T =>
          AddCommGrpCat.ext fun w => (gmObjEquiv canQ.{u} T).injective rfl)))
        (fun s m hm => Sheaf.hom_ext (NatTrans.ext (funext fun T =>
          AddCommGrpCat.ext fun w => (muObjEquiv canQ.{u} T).injective (Subtype.ext
            (by
              exact congrArg (fun n : s.pt ⟶ gmCanSheaf.{u} =>
                Additive.toMul (gmObjEquiv canQ.{u} T (n.hom.app T w))) hm))))))

lemma rat_two_pow_not_prime_pow {D p : ℕ} (hD : 0 < D) (hp : Nat.Prime p) (hpD : D < p)
    (q : ℚ) : q ^ p ≠ (2 : ℚ) ^ D := by
  intro heq
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at heq
    exact absurd heq.symm (by positivity)
  have hnum_den : (q.num : ℚ) ^ p = (2 : ℚ) ^ D * (q.den : ℚ) ^ p := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq, div_pow, div_eq_iff (pow_ne_zero p (Nat.cast_ne_zero.2 q.pos.ne'))] at heq
    exact heq
  have hint : q.num ^ p = (2 : ℤ) ^ D * (q.den : ℤ) ^ p := by exact_mod_cast hnum_den
  have hnat : q.num.natAbs ^ p = 2 ^ D * q.den ^ p := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hint
  have hden1 : q.den = 1 := by
    by_contra hne
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
    have hrn : r ∣ q.num.natAbs :=
      hr.dvd_of_dvd_pow (hnat ▸ dvd_mul_of_dvd_right (dvd_pow hrd hp.ne_zero) _)
    exact hr.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hrn hrd)
  rw [hden1, one_pow, mul_one] at hnat
  have hne1 : q.num.natAbs ≠ 1 := by
    intro h1
    rw [h1, one_pow] at hnat
    have _ : 1 < 2 ^ D := Nat.one_lt_pow hD.ne' (by norm_num)
    omega
  have hge2 : 2 ≤ q.num.natAbs := by
    have _ : 0 < q.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hq0)
    omega
  have _ : 2 ^ D < q.num.natAbs ^ p :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) hpD) (Nat.pow_le_pow_left hge2 p)
  omega

lemma exists_non_torsion_can :
    let _ := HasExt.standard (C := Sheaf canQ.{u} AddCommGrpCat.{u + 1})
    ∃ ξ : Sheaf.H.{u + 2} muCanSheaf.{u} 1, ∀ D : ℕ, 0 < D → D • ξ ≠ 0 := by
  intro _
  obtain ⟨eRat⟩ := qField_equiv_rat.{u}
  let hS := kummerShortExact.{u}
  let T₀ : SchQ.{u} := Over.mk (𝟙 baseSpec.{u})
  let hT₀ : IsTerminal T₀ := Over.mkIdTerminal
  let Z := (constantSheaf canQ.{u} AddCommGrpCat.{u + 1}).obj
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  let eG : Ext.{u + 2} Z gmCanSheaf.{u} 0 ≃+ gmCanSheaf.{u}.obj.obj (op T₀) :=
    Sheaf.H.equiv₀ gmCanSheaf.{u} hT₀
  let eQ : ℚ ≃+* Γ(T₀.left, ⊤) :=
    eRat.symm.trans (Scheme.ΓSpecIso (CommRingCat.of QField.{u})).symm.commRingCatIsoToRingEquiv
  let twoUnit : Γ(T₀.left, ⊤)ˣ :=
    Units.map eQ.toRingHom.toMonoidHom (Units.mk0 (2 : ℚ) (by norm_num))
  let u₀ : gmCanSheaf.{u}.obj.obj (op T₀) :=
    (gmObjEquiv canQ.{u} (op T₀)).symm (Additive.ofMul (fun _ : PrimeIdx.{u} => twoUnit))
  let α₀ : Ext.{u + 2} Z gmCanSheaf.{u} 0 := eG.symm u₀
  refine ⟨α₀.comp hS.extClass (zero_add 1), fun D hD hzero => ?_⟩
  have hnsmul : (D • α₀).comp hS.extClass (zero_add 1) = D • α₀.comp hS.extClass (zero_add 1) :=
    map_nsmul (hS.extClass.postcomp Z (zero_add 1)) D α₀
  rw [← hnsmul] at hzero
  obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₃ Z hS (D • α₀) (zero_add 1) hzero
  obtain ⟨p, hpD, hp⟩ := Nat.exists_infinite_primes (D + 1)
  have hDlt : D < p := by omega
  let pIdx : PrimeIdx.{u} := ULift.up ⟨p, hp⟩
  have happ : kummerPow.{u}.hom.app (op T₀) (eG β) = D • u₀ := by
    rw [Sheaf.H.equiv₀_naturality (hT := hT₀) (f := kummerPow.{u}) β]
    change eG (β.comp (Ext.mk₀ kummerPow.{u}) (add_zero 0)) = D • u₀
    rw [hβ, map_nsmul, eG.apply_symm_apply]
  let bVal : GmProd.{u} Γ(T₀.left, ⊤) := gmObjEquiv canQ.{u} (op T₀) (eG β)
  have hcoord : (Additive.toMul bVal pIdx) ^ p = twoUnit ^ D := by
    have hc := congrArg (fun v => Additive.toMul (gmObjEquiv canQ.{u} (op T₀) v) pIdx) happ
    rw [gmObjEquiv_kummerPow, map_nsmul] at hc
    simpa [u₀, pIdx, toMul_nsmul] using hc
  let q : ℚ := eQ.symm (Additive.toMul bVal pIdx : Γ(T₀.left, ⊤))
  have hqp : q ^ p = (2 : ℚ) ^ D := by
    have hval := congrArg (fun u : Γ(T₀.left, ⊤)ˣ => eQ.symm (u : Γ(T₀.left, ⊤))) hcoord
    simpa [twoUnit] using hval
  exact rat_two_pow_not_prime_pow hD hp hDlt q hqp

lemma exists_finite_field_of_locallyOfFiniteType {K : Type u} [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f] [Nonempty Y] :
    ∃ (L : Type u) (hFL : Field L) (hAL : @Algebra K L _ hFL.toCommSemiring.toSemiring),
      @Module.Finite K L _ hFL.toAddCommGroup.toAddCommMonoid hAL.toModule ∧
        ∃ g : Spec (@CommRingCat.of L hFL.toCommRing) ⟶ Y,
          g ≫ f = Spec.map (CommRingCat.ofHom (@algebraMap K L _ _ hAL)) := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hft : LocallyOfFiniteType f := ‹_›
  rw [HasRingHomProperty.iff_appLE (P := @LocallyOfFiniteType)] at hft
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have htop : IsAffineOpen (⊤ : (Spec (CommRingCat.of K)).Opens) :=
    isAffineOpen_top (Spec (CommRingCat.of K))
  have hmap : RingHom.FiniteType (f.appLE ⊤ U (by simp)).hom :=
    hft ⟨⊤, htop⟩ ⟨U, hU⟩ (by simp)
  let A : Type u := Γ(Y, U)
  let gU : Spec (CommRingCat.of A) ⟶ Y := hU.fromSpec
  let φKA : K →+* A :=
    (f.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  have hφft : φKA.FiniteType :=
    hmap.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.surjective)
  have _ : Nonempty U := ⟨⟨y, hyU⟩⟩
  have _ : Nontrivial A := Scheme.component_nontrivial Y U
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal A
  let _ : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let ψ : K →+* (A ⧸ 𝔪) := (Ideal.Quotient.mk 𝔪).comp φKA
  let _ : Algebra K (A ⧸ 𝔪) := ψ.toAlgebra
  have hqft : (Ideal.Quotient.mk 𝔪).FiniteType :=
    RingHom.FiniteType.of_surjective (Ideal.Quotient.mk 𝔪) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType K (A ⧸ 𝔪) := hqft.comp hφft
  have _ : Module.Finite K (A ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ 𝔪)
  let g : Spec (CommRingCat.of (A ⧸ 𝔪)) ⟶ Y :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔪)) ≫ gU
  refine ⟨A ⧸ 𝔪, inferInstance, inferInstance, inferInstance, g, ?_⟩
  have hgUf : gU ≫ f = Spec.map (CommRingCat.ofHom φKA) := by
    have h1 : Spec.map (f.appLE ⊤ U (by simp)) ≫ htop.fromSpec = hU.fromSpec ≫ f :=
      IsAffineOpen.SpecMap_appLE_fromSpec f htop hU (by simp)
    have h2 : htop.fromSpec = Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by
      rw [IsAffineOpen.fromSpec_top]
      have h3 : (Spec (CommRingCat.of K)).isoSpec.hom =
          (Spec (CommRingCat.of K)).toSpecΓ := rfl
      have h4 := congrArg (fun m => (Spec (CommRingCat.of K)).isoSpec.inv ≫ m)
        (ΓSpec.adjunction.right_triangle_components (op (CommRingCat.of K)))
      dsimp at h4
      rw [← h3, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id] at h4
      exact h4.symm
    dsimp only [gU, φKA]
    rw [← h1, h2, ← Spec.map_comp]
    rfl
  dsimp only [g, ψ]
  rw [Category.assoc, hgUf, ← Spec.map_comp]
  rfl

lemma exists_finite_field_mem_fppf {X : Scheme.{u}} {R : Sieve X}
    (hR : R ∈ Scheme.fppfTopology X) :
    ∀ (K : Type u) [Field K] (p : Spec (CommRingCat.of K) ⟶ X),
      ∃ (L : Type u) (hFL : Field L) (hAL : @Algebra K L _ hFL.toCommSemiring.toSemiring),
        @Module.Finite K L _ hFL.toAddCommGroup.toAddCommMonoid hAL.toModule ∧
          R (Spec.map (CommRingCat.ofHom (@algebraMap K L _ _ hAL)) ≫ p) := by
  induction hR with
  | of Y S hS =>
    intro K _ p
    rcases hS with ⟨hjs, hprop⟩
    obtain ⟨pt⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstance
    obtain ⟨_, _, hmap, u, hu⟩ := hjs (p.base pt)
    cases hmap with
    | @of Z gZ hgZ =>
    have _ : LocallyOfFinitePresentation gZ := (hprop hgZ).2
    have _ : LocallyOfFiniteType gZ := inferInstance
    let P : Scheme.{u} := pullback gZ p
    have hne : Nonempty P := let ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback u pt hu; ⟨w⟩
    obtain ⟨L, hFL, hAL, hfin, g, hg⟩ :=
      @exists_finite_field_of_locallyOfFiniteType K _ P (pullback.snd gZ p) inferInstance hne
    let _ := hFL
    let _ := hAL
    refine ⟨L, hFL, hAL, hfin, ?_⟩
    have hfac : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ p =
        (g ≫ pullback.fst gZ p) ≫ gZ := by
      rw [← hg, Category.assoc, ← pullback.condition, ← Category.assoc]
    rw [hfac]
    exact ⟨Z, g ≫ pullback.fst gZ p, gZ, hgZ, rfl⟩
  | top Y =>
    intro K _ _
    exact ⟨K, inferInstance, Algebra.id K, inferInstance, trivial⟩
  | @pullback Y R₁ hR₁ Z g ih =>
    intro K _ p
    obtain ⟨L, hFL, hAL, hfin, hmem⟩ := ih K (p ≫ g)
    refine ⟨L, hFL, hAL, hfin, ?_⟩
    rw [Sieve.pullback_apply, Category.assoc]
    exact hmem
  | transitive Y R₁ R₂ _ _ ih₁ ih₂ =>
    intro K _ p
    obtain ⟨L₁, hFL₁, hAL₁, hfin₁, hmem₁⟩ := ih₁ K p
    let _ : Field L₁ := hFL₁
    let _ : Algebra K L₁ := hAL₁
    have _ : Module.Finite K L₁ := hfin₁
    obtain ⟨L₂, hFL₂, hAL₂, hfin₂, hmem₂⟩ := ih₂ hmem₁ L₁ (𝟙 (Spec (CommRingCat.of L₁)))
    let _ : Field L₂ := hFL₂
    let _ : Algebra L₁ L₂ := hAL₂
    have _ : Module.Finite L₁ L₂ := hfin₂
    let _ : Algebra K L₂ := RingHom.toAlgebra ((algebraMap L₁ L₂).comp (algebraMap K L₁))
    have _ : IsScalarTower K L₁ L₂ := IsScalarTower.of_algebraMap_eq' rfl
    have _ : Module.Finite K L₂ := Module.Finite.trans L₁ L₂
    refine ⟨L₂, hFL₂, inferInstance, inferInstance, ?_⟩
    rw [Category.comp_id, Sieve.pullback_apply, ← Category.assoc, ← Spec.map_comp] at hmem₂
    exact hmem₂

lemma exists_finite_galois_mem_fppf {R : Sieve baseSpec.{u}}
    (hR : R ∈ Scheme.fppfTopology baseSpec.{u}) :
    ∃ (M : Type u) (hFM : Field M)
      (hAM : @Algebra QField.{u} M _ hFM.toCommSemiring.toSemiring),
      @Module.Finite QField.{u} M _ hFM.toAddCommGroup.toAddCommMonoid hAM.toModule ∧
        (let _ : Field M := hFM; let _ : Algebra QField.{u} M := hAM; IsGalois QField.{u} M) ∧
        R (Spec.map (CommRingCat.ofHom (@algebraMap QField.{u} M _ _ hAM))) := by
  have _ : CharZero QField.{u} := qField_charZero.{u}
  obtain ⟨L, hFL, hAL, hfin, hmem⟩ := exists_finite_field_mem_fppf hR QField.{u} (𝟙 baseSpec.{u})
  let _ : Field L := hFL
  let _ : Algebra QField.{u} L := hAL
  have _ : Module.Finite QField.{u} L := hfin
  rw [Category.comp_id] at hmem
  let Qbar : Type u := AlgebraicClosure QField.{u}
  have _ : Algebra.IsAlgebraic QField.{u} L := Algebra.IsAlgebraic.of_finite QField.{u} L
  let embLQ : L →ₐ[QField.{u}] Qbar := IsAlgClosed.lift
  let Ksub : IntermediateField QField.{u} Qbar := embLQ.fieldRange
  have _ : FiniteDimensional QField.{u} Ksub :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField embLQ).toLinearEquiv
  let Msub : IntermediateField QField.{u} Qbar :=
    IntermediateField.normalClosure QField.{u} Ksub Qbar
  have _ : FiniteDimensional QField.{u} Msub :=
    normalClosure.is_finiteDimensional QField.{u} Ksub Qbar
  have _ : Normal QField.{u} Msub := normalClosure.normal QField.{u} Ksub Qbar
  have _ : Algebra.IsSeparable QField.{u} Msub := inferInstance
  have _ : IsGalois QField.{u} Msub := IsGalois.mk
  let ιLM : L →ₐ[QField.{u}] Msub :=
    (IntermediateField.inclusion (IntermediateField.le_normalClosure Ksub)).comp
      embLQ.rangeRestrict
  have hfac : Spec.map (CommRingCat.ofHom (algebraMap QField.{u} Msub)) =
      Spec.map (CommRingCat.ofHom ιLM.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap QField.{u} L)) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun q => (ιLM.commutes q).symm))
  refine ⟨Msub, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [hfac]
  exact R.downward_closed hmem _

noncomputable def galoisTensorEquiv (K M : Type u) [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] :
    TensorProduct K M M ≃ₐ[K] ((M ≃ₐ[K] M) → M) := by
  classical
  let G := M ≃ₐ[K] M
  let ψ : TensorProduct K M M →ₐ[K] (G → M) :=
    Algebra.TensorProduct.lift
      ((Algebra.ofId M (G → M)).restrictScalars K)
      (AlgHom.pi fun σ : G => σ.toAlgHom)
      (fun _ _ => Commute.all _ _)
  let ψL : TensorProduct K M M →ₗ[M] (G → M) :=
    { toFun := ψ
      map_add' := map_add ψ
      map_smul' := fun m x => by
        refine TensorProduct.induction_on x (by simp) (fun a b => ?_)
          (fun u v hu hv => by rw [smul_add, map_add, hu, hv, map_add, smul_add])
        funext σ
        change (m * a) * σ b = m * (a * σ b)
        exact mul_assoc m a (σ b) }
  have hsurj : Function.Surjective ψL := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_van⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
        (Module.Projective.of_basis
          (Module.Basis.ofVectorSpace M ((G → M) ⧸ LinearMap.range ψL)))
    let c : G → M := fun σ => φ (Pi.single σ 1)
    have hforall : ∀ x : M, ∑ σ : G, c σ * σ x = 0 := by
      intro x
      have hpx : ψL ((1 : M) ⊗ₜ[K] x) = ∑ σ : G, σ x • Pi.single σ (1 : M) := by
        funext τ
        simp [ψL, ψ, Pi.single_apply]
      have h0 : φ (ψL ((1 : M) ⊗ₜ[K] x)) = 0 := by
        have hmem : φ (ψL ((1 : M) ⊗ₜ[K] x)) ∈ Submodule.map φ (LinearMap.range ψL) :=
          ⟨ψL ((1 : M) ⊗ₜ[K] x), ⟨(1 : M) ⊗ₜ[K] x, rfl⟩, rfl⟩
        rwa [hφ_van, Submodule.mem_bot] at hmem
      rw [hpx, map_sum] at h0
      simpa only [map_smul, smul_eq_mul, mul_comm (c _)] using h0
    have hli : ∀ σ : G, c σ = 0 :=
      Fintype.linearIndependent_iff.1
        (LinearIndependent.comp (linearIndependent_monoidHom M M)
          (fun σ : G => σ.toRingHom.toMonoidHom)
          (fun _ _ h => AlgEquiv.ext fun x => DFunLike.congr_fun h x))
        c (funext fun x => by simpa [smul_eq_mul] using hforall x)
    apply hφ_ne
    apply LinearMap.ext
    intro v
    have hv : v = ∑ σ : G, v σ • Pi.single σ (1 : M) := by
      funext τ
      simp [Pi.single_apply]
    rw [hv, map_sum]
    simp [map_smul, c, hli]
  have hcard : Module.finrank M (TensorProduct K M M) = Module.finrank M (G → M) := by
    rw [Module.finrank_fintype_fun_eq_card]
    let b : Module.Basis (Fin (Module.finrank K M)) K M := Module.finBasis K M
    let bT : Module.Basis (Fin (Module.finrank K M)) M (TensorProduct K M M) := b.baseChange M
    rw [Module.finrank_eq_card_basis bT, Fintype.card_fin,
      ← IsGalois.card_aut_eq_finrank K M, Nat.card_eq_fintype_card]
  have hinj : Function.Injective ψL :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard).2 hsurj
  exact AlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩

lemma galois_projections_zariski_cover (M : Type u) [Field M] [Algebra QField.{u} M]
    [FiniteDimensional QField.{u} M] [IsGalois QField.{u} M] :
    ∃ ι : (M ≃ₐ[QField.{u}] M) →
        (Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of (TensorProduct QField.{u} M M))),
      (∀ τ : M ≃ₐ[QField.{u}] M,
        ι τ ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
          𝟙 (Spec (CommRingCat.of M))) ∧
      (∀ τ : M ≃ₐ[QField.{u}] M,
        ι τ ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
          (R := QField.{u}) (A := M) (B := M)).toRingHom) =
          Spec.map (CommRingCat.ofHom τ.toRingHom)) ∧
      Sieve.ofArrows (fun _ : M ≃ₐ[QField.{u}] M => Spec (CommRingCat.of M)) ι ∈
        Scheme.fppfTopology (Spec (CommRingCat.of (TensorProduct QField.{u} M M))) := by
  classical
  let G := M ≃ₐ[QField.{u}] M
  let P := Spec (CommRingCat.of (TensorProduct QField.{u} M M))
  let e := galoisTensorEquiv QField.{u} M
  let ev : G → (TensorProduct QField.{u} M M →+* M) :=
    fun τ => (Pi.evalRingHom (fun _ : G => M) τ).comp e.toRingHom
  let ι : G → (Spec (CommRingCat.of M) ⟶ P) := fun τ => Spec.map (CommRingCat.ofHom (ev τ))
  refine ⟨ι, fun τ => ?_, fun τ => ?_, ?_⟩
  · rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext m
    change m * τ 1 = m
    rw [map_one, mul_one]
  · rw [← Spec.map_comp]
    congr 1
    ext m
    change 1 * τ m = τ m
    rw [one_mul]
  · refine Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage P ?_
    have hopen : ∀ τ : G, IsOpenImmersion (ι τ) := by
      intro τ
      let _ : Algebra (TensorProduct QField.{u} M M) M := (ev τ).toAlgebra
      let fτ : TensorProduct QField.{u} M M := e.symm (Pi.single τ 1)
      have hfτ1 : ev τ fτ = 1 := by
        change e (e.symm (Pi.single τ 1)) τ = 1
        rw [e.apply_symm_apply, Pi.single_eq_same]
      have _ : IsLocalization.Away fτ M :=
        { map_units := by
            rintro ⟨_, n, rfl⟩
            change IsUnit (ev τ (fτ ^ n))
            rw [map_pow, hfτ1, one_pow]
            exact isUnit_one
          surj := fun y => ⟨⟨e.symm (Pi.single τ y), ⟨1, 0, pow_zero fτ⟩⟩, by
            change y * ev τ 1 = e (e.symm (Pi.single τ y)) τ
            rw [map_one, mul_one, e.apply_symm_apply, Pi.single_eq_same]⟩
          exists_of_eq := fun {x₁ x₂} h => ⟨⟨fτ, 1, pow_one fτ⟩, by
            apply e.injective
            rw [map_mul, map_mul, e.apply_symm_apply]
            funext σ
            by_cases hστ : σ = τ
            · subst hστ
              change (Pi.single σ (1 : M) : G → M) σ * e x₁ σ =
                (Pi.single σ (1 : M) : G → M) σ * e x₂ σ
              rw [Pi.single_eq_same, one_mul, one_mul]
              exact h
            · simp [hστ]⟩ }
      exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization fτ
    have hsurj : ∀ z : P, ∃ τ : G, z ∈ Set.range (ι τ).base := by
      intro z
      let 𝔭 : Ideal (TensorProduct QField.{u} M M) := z.asIdeal
      have h𝔭 : 𝔭.IsPrime := z.isPrime
      have hsum : ∑ τ : G, e.symm (Pi.single τ (1 : M)) = 1 := by
        apply e.injective
        rw [map_sum, map_one]
        funext σ
        simp [e.apply_symm_apply, Pi.single_apply]
      have hex : ∃ τ : G, e.symm (Pi.single τ (1 : M)) ∉ 𝔭 := by
        by_contra hall
        push Not at hall
        exact h𝔭.ne_top ((Ideal.eq_top_iff_one 𝔭).2 (hsum ▸ 𝔭.sum_mem fun τ _ => hall τ))
      obtain ⟨τ, hτ⟩ := hex
      have hker : RingHom.ker (ev τ) ≤ 𝔭 := by
        intro a ha
        have hmul : a * e.symm (Pi.single τ 1) = 0 := by
          apply e.injective
          rw [map_mul, map_zero, e.apply_symm_apply]
          funext σ
          by_cases h : σ = τ
          · subst h
            change ev σ a * (Pi.single σ (1 : M) : G → M) σ = 0
            rw [ha, zero_mul]
          · simp [h]
        exact (h𝔭.mem_or_mem (hmul ▸ 𝔭.zero_mem)).resolve_right hτ
      refine ⟨τ, ⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
      ext a
      change a ∈ RingHom.ker (ev τ) ↔ a ∈ 𝔭
      refine ⟨fun ha => hker ha, fun ha => ?_⟩
      by_contra hna
      obtain ⟨b, hb⟩ := (Ne.isUnit hna).exists_right_inv
      have h1 : ev τ (a * e.symm (Pi.single τ b)) = 1 := by
        rw [map_mul]
        have hev : ev τ (e.symm (Pi.single τ b)) = b := by
          change e (e.symm (Pi.single τ b)) τ = b
          rw [e.apply_symm_apply, Pi.single_eq_same]
        rw [hev]
        exact hb
      have hsub : 1 - a * e.symm (Pi.single τ b) ∈ RingHom.ker (ev τ) := by
        rw [RingHom.mem_ker, map_sub, map_one, h1, sub_self]
      have h1mem : (1 : TensorProduct QField.{u} M M) ∈ 𝔭 := by
        simpa using 𝔭.add_mem (hker hsub) (𝔭.mul_mem_right (e.symm (Pi.single τ b)) ha)
      exact h𝔭.ne_top ((Ideal.eq_top_iff_one 𝔭).2 h1mem)
    let 𝒰 : Scheme.OpenCover P :=
      { I₀ := ULift.{u} G
        X := fun _ => Spec (CommRingCat.of M)
        f := fun τ => ι τ.down
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          exact ⟨fun z => let ⟨τ, hz⟩ := hsurj z; ⟨ULift.up τ, hz⟩, fun τ => hopen τ.down⟩ }
    refine Scheme.zariskiTopology.superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck 𝒰.mem₀)
    rintro W _ ⟨_, h, _, ⟨τ⟩, rfl⟩
    exact ⟨Spec (CommRingCat.of M), h, ι τ.down, ⟨τ.down⟩, rfl⟩

lemma all_torsion_fppf :
    let _ := HasExt.standard (C := Sheaf fppfQ.{u} AddCommGrpCat.{u + 1})
    ∀ ξ : Sheaf.H.{u + 2} muFppfSheaf.{u} 1, ∃ D : ℕ, 0 < D ∧ D • ξ = 0 := by
  classical
  intro _ ξ
  have _ : EnoughInjectives (Sheaf fppfQ.{u} AddCommGrpCat.{u + 1}) := enoughInjectives_fppfQ.{u}
  let I : Sheaf fppfQ.{u} AddCommGrpCat.{u + 1} := Injective.under muFppfSheaf.{u}
  let ι : muFppfSheaf.{u} ⟶ I := Injective.ι muFppfSheaf.{u}
  let Q : Sheaf fppfQ.{u} AddCommGrpCat.{u + 1} := cokernel ι
  let q : I ⟶ Q := cokernel.π ι
  have hS : (ShortComplex.mk ι q (cokernel.condition ι)).ShortExact :=
    { mono_f := show Mono ι from inferInstance
      epi_g := show Epi q from inferInstance
      exact := ShortComplex.exact_cokernel ι }
  let Z := (constantSheaf fppfQ.{u} AddCommGrpCat.{u + 1}).obj
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  have hξI : Abelian.Ext.comp ξ (Abelian.Ext.mk₀ ι) (add_zero 1) = 0 :=
    Abelian.Ext.eq_zero_of_injective _
  obtain ⟨α, hα⟩ := Ext.covariant_sequence_exact₁ Z hS ξ hξI (zero_add 1)
  let T₀ : SchQ.{u} := Over.mk (𝟙 baseSpec.{u})
  let hT₀ : IsTerminal T₀ := Over.mkIdTerminal
  let eI : Ext.{u + 2} Z I 0 ≃+ I.obj.obj (op T₀) := Sheaf.H.equiv₀ I hT₀
  let eQ : Ext.{u + 2} Z Q 0 ≃+ Q.obj.obj (op T₀) := Sheaf.H.equiv₀ Q hT₀
  let x : Q.obj.obj (op T₀) := eQ α
  have _ : Presheaf.IsLocallySurjective fppfQ.{u} q.hom :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := q)).2 inferInstance
  have himg : Presheaf.imageSieve q.hom x ∈ fppfQ.{u} T₀ :=
    Presheaf.imageSieve_mem fppfQ.{u} q.hom x
  rw [GrothendieckTopology.mem_over_iff] at himg
  obtain ⟨M, hFM, hAM, hfinM, hgalM, hmemM⟩ := exists_finite_galois_mem_fppf himg
  let _ : Field M := hFM
  let _ : Algebra QField.{u} M := hAM
  have _ : Module.Finite QField.{u} M := hfinM
  have _ : IsGalois QField.{u} M := hgalM
  let fM : Spec (CommRingCat.of M) ⟶ baseSpec.{u} :=
    Spec.map (CommRingCat.ofHom (algebraMap QField.{u} M))
  let TM : SchQ.{u} := Over.mk fM
  let φM : TM ⟶ T₀ := Over.homMk fM (Category.comp_id fM)
  have hmemOver : Presheaf.imageSieve q.hom x φM := by
    let TM' : SchQ.{u} := Over.mk (fM ≫ T₀.hom)
    let φM' : TM' ⟶ T₀ := Over.homMk fM rfl
    have h1 : Presheaf.imageSieve q.hom x φM' :=
      (Sieve.overEquiv_iff (Presheaf.imageSieve q.hom x) fM).1 hmemM
    let eMM : TM ⟶ TM' := Over.homMk (𝟙 (Spec (CommRingCat.of M))) (by
      change 𝟙 _ ≫ (fM ≫ 𝟙 baseSpec.{u}) = fM
      rw [Category.id_comp, Category.comp_id])
    have hfac : φM = eMM ≫ φM' := Over.OverMorphism.ext (Category.id_comp fM).symm
    rw [hfac]
    exact (Presheaf.imageSieve q.hom x).downward_closed h1 eMM
  obtain ⟨e, he⟩ := hmemOver
  let G := M ≃ₐ[QField.{u}] M
  let D : ℕ := Fintype.card G
  have hD : 0 < D := Fintype.card_pos
  have hσcomp : ∀ σ : G, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ fM = fM := fun σ => by
    dsimp only [fM]
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => σ.commutes c))
  let αG : G → (TM ⟶ TM) := fun σ =>
    Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (hσcomp σ)
  have hαφ : ∀ σ : G, αG σ ≫ φM = φM := fun σ => Over.OverMorphism.ext (hσcomp σ)
  let s : I.obj.obj (op TM) := ∑ σ : G, I.obj.map (αG σ).op e
  have hqs : q.hom.app (op TM) s = Q.obj.map φM.op (D • x) := by
    simp only [s, map_sum]
    have hterm : ∀ σ : G, q.hom.app (op TM) (I.obj.map (αG σ).op e) = Q.obj.map φM.op x := by
      intro σ
      have hnat : q.hom.app (op TM) (I.obj.map (αG σ).op e) =
          Q.obj.map (αG σ).op (q.hom.app (op TM) e) :=
        congrArg (fun m => m e) (q.hom.naturality (αG σ).op)
      rw [hnat, he]
      have hc : Q.obj.map (φM.op ≫ (αG σ).op) x =
          Q.obj.map (αG σ).op (Q.obj.map φM.op x) :=
        congrArg (fun m => m x) (Q.obj.map_comp φM.op (αG σ).op)
      rw [← hc, ← op_comp, hαφ σ]
    rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_const, Finset.card_univ, map_nsmul]
  have hftM : Algebra.FiniteType QField.{u} M := Module.Finite.finiteType M
  have _ : Algebra.FinitePresentation QField.{u} M :=
    Algebra.FinitePresentation.of_finiteType.mp hftM
  have _ : Flat fM := HasRingHomProperty.Spec_iff.2 (by
    change (algebraMap QField.{u} M).Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance)
  have _ : LocallyOfFinitePresentation fM := HasRingHomProperty.Spec_iff.2
    (RingHom.finitePresentation_algebraMap.2 inferInstance)
  have _ : Surjective fM := ⟨fun _ => ⟨⟨⊥, Ideal.isPrime_bot⟩, Subsingleton.elim _ _⟩⟩
  have hcovM : Sieve.generate (Presieve.singleton φM) ∈ fppfQ.{u} T₀ := by
    rw [GrothendieckTopology.mem_over_iff]
    refine Scheme.fppfTopology.superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck
        (@Scheme.Hom.singleton_mem_fppfPrecoverage _ _ fM ‹_› ‹_› ‹_›))
    rintro W _ ⟨_, h, _, ⟨⟩, rfl⟩
    rw [Sieve.overEquiv_iff]
    exact ⟨TM, Over.homMk h (by dsimp [TM, T₀]; rw [Category.comp_id]),
      φM, ⟨⟩, Over.OverMorphism.ext rfl⟩
  have hIsheaf : Presieve.IsSheaf fppfQ.{u} (I.obj ⋙ forget AddCommGrpCat.{u + 1}) :=
    (isSheaf_iff_isSheaf_of_type fppfQ.{u} _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget fppfQ.{u} I.obj
        (forget AddCommGrpCat.{u + 1})).1 I.property)
  have hQsheaf : Presieve.IsSheaf fppfQ.{u} (Q.obj ⋙ forget AddCommGrpCat.{u + 1}) :=
    (isSheaf_iff_isSheaf_of_type fppfQ.{u} _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget fppfQ.{u} Q.obj
        (forget AddCommGrpCat.{u + 1})).1 Q.property)
  have hcomp : ∀ (W : SchQ.{u}) (g₁ g₂ : W ⟶ TM), g₁ ≫ φM = g₂ ≫ φM →
      I.obj.map g₁.op s = I.obj.map g₂.op s := by
    let P : Scheme.{u} := Spec (CommRingCat.of (TensorProduct QField.{u} M M))
    let p₁ : P ⟶ Spec (CommRingCat.of M) :=
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)
    let p₂ : P ⟶ Spec (CommRingCat.of M) :=
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := QField.{u})
        (A := M) (B := M)).toRingHom)
    have hp12 : p₁ ≫ fM = p₂ ≫ fM := by
      dsimp only [p₁, p₂, fM]
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext c
      change (algebraMap QField.{u} M c) ⊗ₜ[QField.{u}] (1 : M) =
        (1 : M) ⊗ₜ[QField.{u}] (algebraMap QField.{u} M c)
      rw [Algebra.algebraMap_eq_smul_one (A := M) c, TensorProduct.smul_tmul]
    let TP : SchQ.{u} := Over.mk (p₁ ≫ fM)
    let π₁ : TP ⟶ TM := Over.homMk p₁ rfl
    let π₂ : TP ⟶ TM := Over.homMk p₂ hp12.symm
    have hπ : I.obj.map π₁.op s = I.obj.map π₂.op s := by
      obtain ⟨ιG, hι₁, hι₂, hcovP⟩ := galois_projections_zariski_cover M
      let ιOver : G → (TM ⟶ TP) := fun τ =>
        Over.homMk (ιG τ) (by
          dsimp [TP, TM]
          rw [← Category.assoc, hι₁ τ, Category.id_comp])
      have hcovPOver : Sieve.ofArrows (fun _ : G => TM) ιOver ∈ fppfQ.{u} TP := by
        rw [GrothendieckTopology.mem_over_iff]
        refine Scheme.fppfTopology.superset_covering ?_ hcovP
        rintro V _ ⟨_, h, _, ⟨τ⟩, rfl⟩
        rw [Sieve.overEquiv_iff]
        exact ⟨TM, Over.homMk h (by dsimp [TP, TM]; rw [Category.assoc, ← Category.assoc (ιG τ),
          hι₁ τ, Category.id_comp]), ιOver τ, ⟨τ⟩, Over.OverMorphism.ext rfl⟩
      refine (hIsheaf _ hcovPOver).isSeparatedFor.ext fun V _ hg => ?_
      obtain ⟨_, h, _, ⟨τ⟩, rfl⟩ := hg
      show I.obj.map (h ≫ ιOver τ).op (I.obj.map π₁.op s) =
        I.obj.map (h ≫ ιOver τ).op (I.obj.map π₂.op s)
      rw [op_comp, I.obj.map_comp]
      dsimp
      congr 1
      have hm1 := congrArg (fun m => m s) (I.obj.map_comp π₁.op (ιOver τ).op)
      have hm2 := congrArg (fun m => m s) (I.obj.map_comp π₂.op (ιOver τ).op)
      dsimp at hm1 hm2
      rw [← hm1, ← hm2, ← op_comp, ← op_comp]
      have hc1 : ιOver τ ≫ π₁ = 𝟙 TM := Over.OverMorphism.ext (hι₁ τ)
      have hc2 : ιOver τ ≫ π₂ = αG τ := Over.OverMorphism.ext (hι₂ τ)
      rw [hc1, hc2, op_id, I.obj.map_id]
      change s = I.obj.map (αG τ).op s
      simp only [s, map_sum]
      have hmul : ∀ σ : G, I.obj.map (αG τ).op (I.obj.map (αG σ).op e) =
          I.obj.map (αG (τ * σ)).op e := by
        intro σ
        have hc : I.obj.map ((αG σ).op ≫ (αG τ).op) e =
            I.obj.map (αG τ).op (I.obj.map (αG σ).op e) :=
          congrArg (fun m => m e) (I.obj.map_comp (αG σ).op (αG τ).op)
        rw [← hc, ← op_comp]
        have heqα : αG τ ≫ αG σ = αG (τ * σ) := Over.OverMorphism.ext (by
          change Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
            Spec.map (CommRingCat.ofHom σ.toRingHom) =
            Spec.map (CommRingCat.ofHom (τ * σ).toRingHom)
          rw [← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl)))
        rw [heqα]
      simp_rw [hmul]
      exact (Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : G => I.obj.map (αG σ).op e)).symm
    intro W g₁ g₂ _
    let r₁ : M →+* Γ(W.left, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of M)).inv ≫ g₁.left.appTop).hom
    let r₂ : M →+* Γ(W.left, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of M)).inv ≫ g₂.left.appTop).hom
    let cW : QField.{u} →+* Γ(W.left, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of QField.{u})).inv ≫ W.hom.appTop).hom
    let _ : Algebra QField.{u} Γ(W.left, ⊤) := cW.toAlgebra
    have hr1c : ∀ c : QField.{u}, r₁ (algebraMap QField.{u} M c) = algebraMap QField.{u} _ c := by
      intro c
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap QField.{u} M))
      have h1 : r₁ (algebraMap QField.{u} M c) =
          (g₁.left ≫ fM).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of QField.{u})).inv.hom c) :=
        congrArg (fun m => (m ≫ g₁.left.appTop).hom c) hnat
      have h2 := congrArg (fun m => m.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of QField.{u})).inv.hom c)) (Over.w g₁)
      exact h1.trans h2
    have hr2c : ∀ c : QField.{u}, r₂ (algebraMap QField.{u} M c) = algebraMap QField.{u} _ c := by
      intro c
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap QField.{u} M))
      have h1 : r₂ (algebraMap QField.{u} M c) =
          (g₂.left ≫ fM).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of QField.{u})).inv.hom c) :=
        congrArg (fun m => (m ≫ g₂.left.appTop).hom c) hnat
      have h2 := congrArg (fun m => m.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of QField.{u})).inv.hom c)) (Over.w g₂)
      exact h1.trans h2
    let rP : TensorProduct QField.{u} M M →ₐ[QField.{u}] Γ(W.left, ⊤) :=
      Algebra.TensorProduct.lift ⟨r₁, hr1c⟩ ⟨r₂, hr2c⟩ (fun _ _ => Commute.all _ _)
    let hWP : W.left ⟶ P := toSpecHom W.left rP.toRingHom
    have hh1 : hWP ≫ p₁ = g₁.left := by
      dsimp only [hWP, p₁, toSpecHom]
      rw [Category.assoc, ← Spec.map_comp]
      have hc1 : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫
          CommRingCat.ofHom rP.toRingHom =
          (Scheme.ΓSpecIso (CommRingCat.of M)).inv ≫ g₁.left.appTop :=
        CommRingCat.hom_ext (RingHom.ext fun m => show rP (m ⊗ₜ[QField.{u}] 1) = r₁ m by
          change r₁ m * r₂ 1 = r₁ m; rw [map_one, mul_one])
      rw [hc1]
      exact eq_toSpecHom g₁.left
    have hh2 : hWP ≫ p₂ = g₂.left := by
      dsimp only [hWP, p₂, toSpecHom]
      rw [Category.assoc, ← Spec.map_comp]
      have hc2 : CommRingCat.ofHom (Algebra.TensorProduct.includeRight
          (R := QField.{u}) (A := M) (B := M)).toRingHom ≫
          CommRingCat.ofHom rP.toRingHom =
          (Scheme.ΓSpecIso (CommRingCat.of M)).inv ≫ g₂.left.appTop :=
        CommRingCat.hom_ext (RingHom.ext fun m => show rP (1 ⊗ₜ[QField.{u}] m) = r₂ m by
          change r₁ 1 * r₂ m = r₂ m; rw [map_one, one_mul])
      rw [hc2]
      exact eq_toSpecHom g₂.left
    let hOver : W ⟶ TP := Over.homMk hWP (by
      dsimp [TP]
      rw [← Category.assoc, hh1]
      exact Over.w g₁)
    rw [show g₁ = hOver ≫ π₁ from Over.OverMorphism.ext hh1.symm,
      show g₂ = hOver ≫ π₂ from Over.OverMorphism.ext hh2.symm,
      op_comp, op_comp, I.obj.map_comp, I.obj.map_comp]
    exact congrArg (I.obj.map hOver.op) hπ
  let fam : Presieve.FamilyOfElements (I.obj ⋙ forget AddCommGrpCat.{u + 1})
      (Presieve.singleton φM) := fun _ _ hg => by cases hg; exact s
  have hfam : fam.Compatible := by
    intro _ _ Z g₁ g₂ _ _ hf₁ hf₂ heq
    cases hf₁
    cases hf₂
    exact hcomp Z g₁ g₂ heq
  have hsf : Presieve.IsSheafFor (I.obj ⋙ forget AddCommGrpCat.{u + 1})
      (Presieve.singleton φM) :=
    (Presieve.isSheafFor_iff_generate (Presieve.singleton φM)).2 (hIsheaf _ hcovM)
  let s₀ : I.obj.obj (op T₀) := hsf.amalgamate fam hfam
  have hs₀ : I.obj.map φM.op s₀ = s := hsf.valid_glue hfam φM ⟨⟩
  have hqs₀ : q.hom.app (op T₀) s₀ = D • x := by
    refine (hQsheaf _ hcovM).isSeparatedFor.ext fun V _ hg => ?_
    obtain ⟨_, h, _, ⟨⟩, rfl⟩ := hg
    show Q.obj.map (h ≫ φM).op (q.hom.app (op T₀) s₀) = Q.obj.map (h ≫ φM).op (D • x)
    rw [op_comp, Q.obj.map_comp]
    dsimp
    congr 1
    have hnat : Q.obj.map φM.op (q.hom.app (op T₀) s₀) =
        q.hom.app (op TM) (I.obj.map φM.op s₀) :=
      (congrArg (fun m => m s₀) (q.hom.naturality φM.op)).symm
    rw [hnat, hs₀, hqs]
  refine ⟨D, hD, ?_⟩
  let β : Ext.{u + 2} Z I 0 := eI.symm s₀
  have hβα : β.comp (Ext.mk₀ q) (add_zero 0) = D • α := by
    apply eQ.injective
    have hnat := Sheaf.H.equiv₀_naturality (hT := hT₀) (f := q) β
    change eQ (Sheaf.H.map q 0 β) = eQ (D • α)
    rw [← hnat, eI.apply_symm_apply, hqs₀, map_nsmul]
  have hnsmul : (D • α).comp hS.extClass (zero_add 1) = D • α.comp hS.extClass (zero_add 1) :=
    map_nsmul (hS.extClass.postcomp Z (zero_add 1)) D α
  rw [← hα, ← hnsmul, ← hβα,
    Ext.comp_assoc β (Ext.mk₀ q) hS.extClass (zero_add 0) (zero_add 1) (zero_add 1),
    hS.comp_extClass, Ext.comp_zero]

end MainProof

end MO171491Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_171491.main) := by
  intro hmain
  obtain ⟨e⟩ := hmain MO171491Proof.QField MO171491Proof.muProdPresheaf
    MO171491Proof.muProdPresheaf_isRepresentable 1
  obtain ⟨ξ, hξ⟩ := MO171491Proof.exists_non_torsion_can
  obtain ⟨D, hD, hzero⟩ := MO171491Proof.all_torsion_fppf (e.symm ξ)
  refine hξ D hD ?_
  have h1 : e (D • e.symm ξ) = 0 := by rw [hzero, map_zero]
  rwa [map_nsmul, e.apply_symm_apply] at h1
