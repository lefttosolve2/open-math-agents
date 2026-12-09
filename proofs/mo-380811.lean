import OMAStatements.S_mo_380811
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Mo380811

open AlgebraicGeometry CategoryTheory DirectSum Opposite TopologicalSpace
open OMA.S_mo_380811
open Classical
open scoped Polynomial

/-! ### Section 1: The Veronese surface `X ⊆ ℙ^5_ℂ` and smooth conic hyperplane section `Z` -/

/-- Monomial generators `[x₀², x₁², x₂², x₀x₁, x₀x₂, x₁x₂]` of the 2nd Veronese embedding. -/
noncomputable def veroneseGen : Fin 6 → MvPolynomial (Fin 3) ℂ
  | 0 => MvPolynomial.X 0 ^ 2
  | 1 => MvPolynomial.X 1 ^ 2
  | 2 => MvPolynomial.X 2 ^ 2
  | 3 => MvPolynomial.X 0 * MvPolynomial.X 1
  | 4 => MvPolynomial.X 0 * MvPolynomial.X 2
  | 5 => MvPolynomial.X 1 * MvPolynomial.X 2

theorem veroneseGen_hom (j : Fin 6) : (veroneseGen j).IsHomogeneous 2 := by
  fin_cases j
  · simpa [veroneseGen] using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).pow 2
  · simpa [veroneseGen] using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).pow 2
  · simpa [veroneseGen] using (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow 2
  · exact (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).mul (MvPolynomial.isHomogeneous_X ℂ 1)
  · exact (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).mul (MvPolynomial.isHomogeneous_X ℂ 2)
  · exact (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).mul (MvPolynomial.isHomogeneous_X ℂ 2)

/-- The Veronese `ℂ`-algebra homomorphism `ℂ[Y₀, ..., Y₅] →ₐ[ℂ] ℂ[x₀, x₁, x₂]`. -/
noncomputable def veroneseMap : PolyRing 5 →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval veroneseGen

theorem veroneseMap_hom {d : ℕ} {p : PolyRing 5} (hp : p.IsHomogeneous d) :
    (veroneseMap p).IsHomogeneous (2 * d) := by
  rw [MvPolynomial.IsHomogeneous] at hp
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  simp only [veroneseMap, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hprod : (m.prod fun j e => veroneseGen j ^ e).IsHomogeneous
      (∑ j ∈ m.support, 2 * m j) := by
    rw [Finsupp.prod]
    exact MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ => (veroneseGen_hom j).pow (m j)
  have hdeg : (∑ j ∈ m.support, 2 * m j) = 2 * d := by
    rw [← Finset.mul_sum, ← hp (MvPolynomial.mem_support_iff.mp hm)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [← hdeg, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact hprod.C_mul (p.coeff m)

theorem loc_mk_congr {R : Type} [CommRing R] {M : Submonoid R}
    {a₁ a₂ : R} {b₁ b₂ : M} (ha : a₁ = a₂) (hb : b₁.1 = b₂.1) :
    Localization.mk a₁ b₁ = Localization.mk a₂ b₂ := by
  subst ha; cases b₁; cases b₂; simp only at hb; subst hb; rfl

theorem loc_mk_eq {R : Type} [CommRing R] {M : Submonoid R}
    {a₁ a₂ : R} {b₁ b₂ : M} (h : a₁ * b₂.1 = a₂ * b₁.1) :
    Localization.mk a₁ b₁ = Localization.mk a₂ b₂ :=
  Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr
    ⟨1, by simpa [mul_comm] using h⟩)

theorem mem_primeComplOf_of_eq {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    {x : ProjectiveSpectrum 𝒜} {a b : A} (h : a = b) (hb : b ∈ primeComplOf x) :
    a ∈ primeComplOf x := h.symm ▸ hb

theorem isTwistSec {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] {n : ℕ}
    {U : Opens (ProjectiveSpectrum.top 𝒜)} (s : twistAddSubgroup 𝒜 n U) :
    IsLocallyTwistedFraction 𝒜 n U s.1 := s.2

theorem comap_mem_basicOpen {A₁ A₂ : Type} [CommRing A₁] [Algebra ℂ A₁]
    [CommRing A₂] [Algebra ℂ A₂] {𝒜₁ : ℕ → Submodule ℂ A₁} [GradedAlgebra 𝒜₁]
    {𝒜₂ : ℕ → Submodule ℂ A₂} [GradedAlgebra 𝒜₂]
    (π : 𝒜₂ →+*ᵍ 𝒜₁)
    (hπ : HomogeneousIdeal.irrelevant 𝒜₁ ≤ (HomogeneousIdeal.irrelevant 𝒜₂).map π)
    (x : ProjectiveSpectrum 𝒜₁) (a₂ : A₂) (a₁ : A₁) (h : π a₂ = a₁) :
    ProjectiveSpectrum.comap π hπ x ∈ ProjectiveSpectrum.basicOpen 𝒜₂ a₂ ↔
      x ∈ ProjectiveSpectrum.basicOpen 𝒜₁ a₁ :=
  h ▸ (Iff.rfl :
    ProjectiveSpectrum.comap π hπ x ∈ ProjectiveSpectrum.basicOpen 𝒜₂ a₂ ↔
      x ∈ ProjectiveSpectrum.basicOpen 𝒜₁ (π a₂))

theorem map_pow_one_symm {R S : Type} [Semiring R] [Semiring S] (f : R →+* S) (r : R) :
    (f r) ^ 1 = f (r ^ 1) :=
  (f.map_pow r 1).symm

theorem stalkPullback_mk_one {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    {ℬ : ℕ → Submodule ℂ B} [GradedAlgebra ℬ]
    (g : 𝒜 →+*ᵍ ℬ)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map g (HomogeneousIdeal.irrelevant 𝒜))
    (x : ProjectiveSpectrum ℬ) (a : A) :
    stalkPullback g hg x
        (Localization.mk a ⟨1, (primeComplOf (ProjectiveSpectrum.comap g hg x)).one_mem⟩) =
      Localization.mk (g a) ⟨1, (primeComplOf x).one_mem⟩ :=
  IsLocalization.map_eq (M := primeComplOf (ProjectiveSpectrum.comap g hg x))
    (T := primeComplOf x) (fun _ hs => hs) a

theorem quotGrading_exists {J : HomogeneousIdeal (polyGrading 5)} {m : ℕ}
    (r : quotGrading J m) :
    ∃ p : PolyRing 5, p.IsHomogeneous m ∧ Ideal.Quotient.mk J.toIdeal p = r.1 :=
  Submodule.mem_map.mp r.2

theorem poly_hom_zero {p : PolyRing 5} (hp : p.IsHomogeneous 0) :
    ∃ z : ℂ, p = MvPolynomial.C z := by
  refine ⟨MvPolynomial.constantCoeff p, ?_⟩
  ext m
  by_cases hm : m = 0
  · subst hm; simp [MvPolynomial.coeff_C, MvPolynomial.constantCoeff_eq]
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
    by_contra hne
    have h0 := hp hne
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := Finsupp.ne_iff.mp hm
    have hle : m j ≤ ∑ k ∈ m.support, m k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at h0
    omega

theorem weight_fin3 {m : Fin 3 →₀ ℕ} {k : ℕ} (h : m.weight 1 = k) :
    m 0 + m 1 + m 2 = k := by
  have hs : (∑ i ∈ m.support, m i) = k := by simpa [Finsupp.weight_apply, Finsupp.sum] using h
  have hu : (∑ i ∈ m.support, m i) = ∑ i : Fin 3, m i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  simpa [Fin.sum_univ_three] using hu.symm.trans hs

theorem finsupp_prod_fin3 {M : Type} [CommMonoid M] (m : Fin 3 →₀ ℕ) (f : Fin 3 → M) :
    (m.prod fun i e => f i ^ e) = f 0 ^ m 0 * f 1 ^ m 1 * f 2 ^ m 2 := by
  rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ m.support)
    (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]), Fin.prod_univ_three,
    mul_assoc]

theorem poly_eq_sum_decompose (p : PolyRing 5) :
    p = ∑ k ∈ (decompose (polyGrading 5) p).support,
      (decompose (polyGrading 5) p k : PolyRing 5) := by
  exact (DirectSum.sum_support_decompose (polyGrading 5) p).symm

/-- The homogeneous prime ideal `I = ker(veroneseMap)` cutting out `X = ν₂(ℙ²_ℂ) ⊆ ℙ⁵_ℂ`. -/
noncomputable def veroneseIdeal : HomogeneousIdeal (polyGrading 5) where
  toSubmodule := RingHom.ker veroneseMap.toRingHom
  is_homogeneous' i p (hp : veroneseMap p = 0) := by
    change veroneseMap (decompose (polyGrading 5) p i : PolyRing 5) = 0
    have hsum : ∑ j ∈ (decompose (polyGrading 5) p).support,
        veroneseMap (decompose (polyGrading 5) p j : PolyRing 5) = 0 := by
      rw [← map_sum]
      have hrec : (∑ j ∈ (decompose (polyGrading 5) p).support,
          (decompose (polyGrading 5) p j : PolyRing 5)) = p := by
        exact (poly_eq_sum_decompose p).symm
      rw [hrec, hp]
    by_cases hi : i ∈ (decompose (polyGrading 5) p).support
    · ext m
      simp only [MvPolynomial.coeff_zero]
      by_cases hm : m.weight 1 = 2 * i
      · have hcm := congrArg (MvPolynomial.coeff m) hsum
        rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero,
          Finset.sum_eq_single i] at hcm
        · exact hcm
        · intro j _ hji
          have hjh := veroneseMap_hom (decompose (polyGrading 5) p j).2
          by_contra hne
          have hmj : m.weight 1 = 2 * j := hjh hne
          omega
        · exact fun hni => absurd hi hni
      · have hih := veroneseMap_hom (decompose (polyGrading 5) p i).2
        by_contra hne
        exact hm (hih hne)
    · have h0 : decompose (polyGrading 5) p i = 0 := DFinsupp.notMem_support_iff.mp hi
      simp [h0]

theorem veroneseIdeal_isPrime : veroneseIdeal.toIdeal.IsPrime :=
  RingHom.ker_isPrime veroneseMap.toRingHom

/-- The linear form `h = Y₃ - Y₂` cutting out the smooth conic `x₀x₁ - x₂² = 0` on `X`. -/
noncomputable def conicForm : PolyRing 5 :=
  MvPolynomial.X 3 - MvPolynomial.X 2

theorem conicForm_hom : conicForm.IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_X ℂ (3 : Fin 6)).sub (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 6))

theorem conicForm_notMem : conicForm ∉ veroneseIdeal.toIdeal := by
  intro hmem
  change veroneseMap conicForm = 0 at hmem
  have hev := congrArg (MvPolynomial.eval (![0, 0, 1] : Fin 3 → ℂ)) hmem
  simp [conicForm, veroneseMap, veroneseGen] at hev

noncomputable abbrev AX := quotGrading veroneseIdeal
noncomputable def IZ0 := thickeningIdeal veroneseIdeal conicForm conicForm_hom 0
noncomputable def IZ1 := thickeningIdeal veroneseIdeal conicForm conicForm_hom 1
noncomputable abbrev AZ := quotGrading IZ0
noncomputable abbrev AZ1 := quotGrading IZ1

theorem mem_veroneseIdeal_iff (p : PolyRing 5) :
    p ∈ veroneseIdeal.toIdeal ↔ veroneseMap p = 0 := Iff.rfl

theorem quot_mk_hom {J : HomogeneousIdeal (polyGrading 5)} {d : ℕ} {p : PolyRing 5}
    (hp : p.IsHomogeneous d) : Ideal.Quotient.mk J.toIdeal p ∈ quotGrading J d :=
  Submodule.mem_map.mpr ⟨p, hp, rfl⟩

/-! ### Section 2: Affine chart isomorphisms, `Nonempty`, `IsIntegral`, `Smooth` for `X` and `Z` -/

/-- Permutation of the 3 coordinates on `ℙ²` cycling index `c` to `0`. -/
def cyc3 (c : Fin 3) : Fin 3 ≃ Fin 3 :=
  Equiv.addLeft c

/-- Corresponding coordinate index of `Y_c` (`c ∈ {0, 1, 2}`). -/
def yDiag (c : Fin 3) : Fin 6 := ⟨c.1, by omega⟩

/-- Indices of `x_c * x_{c+1}` and `x_c * x_{c+2}` in `Fin 6`. -/
def yOff1 (c : Fin 3) : Fin 6 :=
  match c with | 0 => 3 | 1 => 5 | 2 => 4

def yOff2 (c : Fin 3) : Fin 6 :=
  match c with | 0 => 4 | 1 => 3 | 2 => 5

/-- Evaluation `ℂ[x₀, x₁, x₂] →ₐ[ℂ] ℂ[u, v]` setting `x_c = 1, x_{c+1} = u, x_{c+2} = v`. -/
noncomputable def chartVecX (c : Fin 3) : Fin 3 → MvPolynomial (Fin 2) ℂ :=
  match c with
  | 0 => ![1, MvPolynomial.X 0, MvPolynomial.X 1]
  | 1 => ![MvPolynomial.X 1, 1, MvPolynomial.X 0]
  | 2 => ![MvPolynomial.X 0, MvPolynomial.X 1, 1]

noncomputable def xChartEval (c : Fin 3) : PolyRing 5 →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.aeval (chartVecX c)).comp veroneseMap

theorem xChartEval_yDiag (c : Fin 3) : xChartEval c (MvPolynomial.X (yDiag c)) = 1 := by
  fin_cases c <;> simp [xChartEval, veroneseMap, veroneseGen, yDiag, chartVecX]

theorem xChartEval_ker (c : Fin 3) {p : PolyRing 5} (hp : p ∈ veroneseIdeal.toIdeal) :
    xChartEval c p = 0 := by
  change (MvPolynomial.aeval (chartVecX c)) (veroneseMap p) = 0
  have hp' : veroneseMap p = 0 := hp
  rw [hp', map_zero]

noncomputable def xChartQuotHom (c : Fin 3) :
    (PolyRing 5 ⧸ veroneseIdeal.toIdeal) →+* MvPolynomial (Fin 2) ℂ :=
  Ideal.Quotient.lift veroneseIdeal.toIdeal (xChartEval c).toRingHom fun _ hp => xChartEval_ker c hp

/-- Ring isomorphism `Away AX (mk (X (yDiag c))) ≃+* MvPolynomial (Fin 2) ℂ`. -/
noncomputable def awayMk {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] {y : A} (hy : y ∈ 𝒜 1)
    (d : ℕ) (a : 𝒜 d) : HomogeneousLocalization.Away 𝒜 y :=
  HomogeneousLocalization.mk
    ⟨d, a, ⟨y ^ d, by simpa using SetLike.pow_mem_graded d hy⟩, ⟨d, rfl⟩⟩

theorem awayMk_val {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] {y : A} (hy : y ∈ 𝒜 1)
    (d : ℕ) (a : 𝒜 d) :
    (awayMk 𝒜 hy d a).val = Localization.mk a.1 (⟨y ^ d, d, rfl⟩ : Submonoid.powers y) :=
  HomogeneousLocalization.val_mk _

noncomputable def xChartRingEquiv (c : Fin 3) :
    HomogeneousLocalization.Away AX (Ideal.Quotient.mk veroneseIdeal.toIdeal
      (MvPolynomial.X (yDiag c))) ≃+* MvPolynomial (Fin 2) ℂ := by
  let y0 : PolyRing 5 ⧸ veroneseIdeal.toIdeal :=
    Ideal.Quotient.mk veroneseIdeal.toIdeal (MvPolynomial.X (yDiag c))
  have hy0_mem : y0 ∈ AX 1 := quot_mk_hom (MvPolynomial.isHomogeneous_X ℂ (yDiag c))
  have hy0_one : xChartQuotHom c y0 = 1 := xChartEval_yDiag c
  let locHom : Localization.Away y0 →+* MvPolynomial (Fin 2) ℂ :=
    IsLocalization.Away.lift y0 (by rw [hy0_one]; exact isUnit_one)
  let toFun : HomogeneousLocalization.Away AX y0 →+* MvPolynomial (Fin 2) ℂ :=
    locHom.comp
      { toFun := HomogeneousLocalization.val
        map_one' := HomogeneousLocalization.val_one
        map_mul' := HomogeneousLocalization.val_mul
        map_zero' := HomogeneousLocalization.val_zero
        map_add' := HomogeneousLocalization.val_add }
  let mk1 : ∀ (g : PolyRing 5), g.IsHomogeneous 1 → HomogeneousLocalization.Away AX y0 :=
    fun g hg => awayMk AX hy0_mem 1
      ⟨Ideal.Quotient.mk veroneseIdeal.toIdeal g, quot_mk_hom hg⟩
  let uElt : HomogeneousLocalization.Away AX y0 :=
    mk1 (MvPolynomial.X (yOff1 c)) (MvPolynomial.isHomogeneous_X ℂ _)
  let vElt : HomogeneousLocalization.Away AX y0 :=
    mk1 (MvPolynomial.X (yOff2 c)) (MvPolynomial.isHomogeneous_X ℂ _)
  let cHom : ℂ →+* HomogeneousLocalization.Away AX y0 :=
    (HomogeneousLocalization.fromZeroRingHom AX _).comp
      { toFun := fun z => ⟨algebraMap ℂ _ z, quot_mk_hom (MvPolynomial.isHomogeneous_C _ z)⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  let invAlg : MvPolynomial (Fin 2) ℂ →+* HomogeneousLocalization.Away AX y0 :=
    MvPolynomial.eval₂Hom cHom ![uElt, vElt]
  have hto_inv : ∀ q : MvPolynomial (Fin 2) ℂ, toFun (invAlg q) = q := by
    suffices toFun.comp invAlg = RingHom.id _ from fun q => DFunLike.congr_fun this q
    refine MvPolynomial.ringHom_ext (fun z => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, invAlg, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
      change locHom (Localization.mk (algebraMap ℂ _ z) 1) = MvPolynomial.C z
      rw [Localization.mk_eq_mk'_apply]
      refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
      rw [OneMemClass.coe_one, map_one, one_mul]
      change xChartEval c (MvPolynomial.C z) = MvPolynomial.C z
      simp [xChartEval, veroneseMap]
    · simp only [RingHom.comp_apply, invAlg, MvPolynomial.eval₂Hom_X', RingHom.id_apply]
      fin_cases i
      · change locHom uElt.val = MvPolynomial.X 0
        rw [awayMk_val, Localization.mk_eq_mk'_apply]
        refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
        change _ = xChartQuotHom c (y0 ^ 1) * _
        rw [pow_one, hy0_one, one_mul]
        fin_cases c <;>
          simp [xChartQuotHom, xChartEval, veroneseMap, veroneseGen, yOff1, chartVecX]
      · change locHom vElt.val = MvPolynomial.X 1
        rw [awayMk_val, Localization.mk_eq_mk'_apply]
        refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
        change _ = xChartQuotHom c (y0 ^ 1) * _
        rw [pow_one, hy0_one, one_mul]
        fin_cases c <;>
          simp [xChartQuotHom, xChartEval, veroneseMap, veroneseGen, yOff2, chartVecX]
  have hgen : ∀ j : Fin 6,
      invAlg (xChartEval c (MvPolynomial.X j)) =
        mk1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X ℂ j) := by
    have hmul_mk1 : ∀ (g₁ g₂ : PolyRing 5) (h₁ : g₁.IsHomogeneous 1) (h₂ : g₂.IsHomogeneous 1)
        (g₃ : PolyRing 5) (h₃ : g₃.IsHomogeneous 1),
        g₁ * g₂ - MvPolynomial.X (yDiag c) * g₃ ∈ veroneseIdeal.toIdeal →
        mk1 g₁ h₁ * mk1 g₂ h₂ = mk1 g₃ h₃ := by
      intro g₁ g₂ h₁ h₂ g₃ h₃ hrel
      apply HomogeneousLocalization.val_injective
      simp only [mk1, HomogeneousLocalization.val_mul, awayMk_val,
        pow_one, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
      rw [← mul_assoc]
      simp only [y0, ← map_mul]
      rw [Ideal.Quotient.eq]
      convert veroneseIdeal.toIdeal.mul_mem_left (MvPolynomial.X (yDiag c)) hrel using 1
      ring
    have hone_mk1 : (1 : HomogeneousLocalization.Away AX y0) =
        mk1 (MvPolynomial.X (yDiag c)) (MvPolynomial.isHomogeneous_X ℂ _) := by
      apply HomogeneousLocalization.val_injective
      simp only [mk1, HomogeneousLocalization.val_one, awayMk_val,
        pow_one, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [y0]⟩
    intro j
    have h0 : invAlg (MvPolynomial.X 0) = uElt := MvPolynomial.eval₂Hom_X' cHom ![uElt, vElt] 0
    have h1 : invAlg (MvPolynomial.X 1) = vElt := MvPolynomial.eval₂Hom_X' cHom ![uElt, vElt] 1
    fin_cases c <;> fin_cases j <;>
      simp only [Fin.isValue, xChartEval, AlgHom.comp_apply, veroneseMap, MvPolynomial.aeval_X,
        veroneseGen, chartVecX, sq, map_mul, map_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_mul, mul_one, h0, h1]
    all_goals
      first
      | rfl
      | exact hone_mk1
      | (refine hmul_mk1 _ _ (MvPolynomial.isHomogeneous_X ℂ _)
           (MvPolynomial.isHomogeneous_X ℂ _) _ (MvPolynomial.isHomogeneous_X ℂ _) ?_;
         change veroneseMap _ = 0; simp [veroneseMap, veroneseGen, yDiag, yOff1, yOff2]; ring)
  have hhom : ∀ (d : ℕ) (p : PolyRing 5) (hp : p.IsHomogeneous d),
      invAlg (xChartEval c p) =
        awayMk AX hy0_mem d
          ⟨Ideal.Quotient.mk veroneseIdeal.toIdeal p, quot_mk_hom hp⟩ := by
    intro d p hp
    apply HomogeneousLocalization.val_injective
    have hmon : ∀ (m : Fin 6 →₀ ℕ), (m.weight 1 = d) →
        (invAlg (xChartEval c (MvPolynomial.monomial m (p.coeff m)))).val =
          Localization.mk (Ideal.Quotient.mk veroneseIdeal.toIdeal
            (MvPolynomial.monomial m (p.coeff m))) (⟨y0 ^ d, d, rfl⟩ : Submonoid.powers y0) := by
      intro m hmd
      have hmc : MvPolynomial.monomial m (p.coeff m) =
          MvPolynomial.C (p.coeff m) * (m.prod fun j e => MvPolynomial.X j ^ e) := by
        rw [MvPolynomial.monomial_eq]
      rw [hmc, map_mul, map_mul, HomogeneousLocalization.val_mul]
      have hC : (invAlg (xChartEval c (MvPolynomial.C (p.coeff m)))).val =
          Localization.mk (Ideal.Quotient.mk veroneseIdeal.toIdeal
            (MvPolynomial.C (p.coeff m))) 1 := by
        have : xChartEval c (MvPolynomial.C (p.coeff m)) = MvPolynomial.C (p.coeff m) := by
          simp [xChartEval, veroneseMap]
        rw [this]
        simp only [invAlg, MvPolynomial.eval₂Hom_C]
        rfl
      have hP : (invAlg (xChartEval c (m.prod fun j e => MvPolynomial.X j ^ e))).val =
          Localization.mk (Ideal.Quotient.mk veroneseIdeal.toIdeal
            (m.prod fun j e => MvPolynomial.X j ^ e))
            (⟨y0 ^ (∑ j ∈ m.support, m j), _, rfl⟩ : Submonoid.powers y0) := by
        simp only [Finsupp.prod, map_prod, map_pow, hgen]
        clear hmd hmc
        induction m.support using Finset.induction_on with
        | empty => simp [HomogeneousLocalization.val_one, ← Localization.mk_one]
        | @insert j s hjs ih =>
          rw [Finset.prod_insert hjs, Finset.prod_insert hjs, Finset.sum_insert hjs,
            HomogeneousLocalization.val_mul, ih, HomogeneousLocalization.val_pow,
            awayMk_val, Localization.mk_pow, Localization.mk_mul]
          simp only [pow_one]
          exact loc_mk_congr rfl (by simp [pow_add])
      have hsd : (∑ j ∈ m.support, m j) = d := by
        simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum] using hmd
      subst hsd
      rw [hC, hP, Localization.mk_mul, ← map_mul]; exact loc_mk_congr rfl (one_mul _)
    conv_lhs => rw [p.as_sum, map_sum, map_sum]
    have hval_sum : ∀ (s : Finset (Fin 6 →₀ ℕ))
        (F : (Fin 6 →₀ ℕ) → HomogeneousLocalization.Away AX y0),
        (∑ m ∈ s, F m).val = ∑ m ∈ s, (F m).val := by
      intro s F
      induction s using Finset.induction_on with
      | empty => exact HomogeneousLocalization.val_zero
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, HomogeneousLocalization.val_add, ih]
    rw [hval_sum, awayMk_val]
    have hmk_sum : ∀ (s : Finset (Fin 6 →₀ ℕ))
        (G : (Fin 6 →₀ ℕ) → PolyRing 5 ⧸ veroneseIdeal.toIdeal)
        (den : Submonoid.powers y0),
        (∑ m ∈ s, Localization.mk (G m) den) = Localization.mk (∑ m ∈ s, G m) den := by
      intro s G den
      induction s using Finset.induction_on with
      | empty => exact (Localization.mk_zero den).symm
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, ih, Localization.add_mk_self]
    calc ∑ m ∈ p.support, (invAlg (xChartEval c (MvPolynomial.monomial m (p.coeff m)))).val
        = ∑ m ∈ p.support, Localization.mk (Ideal.Quotient.mk veroneseIdeal.toIdeal
            (MvPolynomial.monomial m (p.coeff m))) (⟨y0 ^ d, d, rfl⟩ : Submonoid.powers y0) :=
          Finset.sum_congr rfl fun m hm => hmon m (hp (MvPolynomial.mem_support_iff.mp hm))
      _ = Localization.mk (Ideal.Quotient.mk veroneseIdeal.toIdeal p) (⟨y0 ^ d, d, rfl⟩ : Submonoid.powers y0) := by
          rw [hmk_sum, ← map_sum, ← p.as_sum]
  have hinv_to : ∀ w : HomogeneousLocalization.Away AX y0, invAlg (toFun w) = w := by
    intro w
    refine Quotient.inductionOn' w fun nd => ?_
    rcases nd with ⟨d, a, den, hden_mem⟩
    rcases (show ∃ k : ℕ, y0 ^ k = den.1 from hden_mem) with ⟨k, hden⟩
    obtain ⟨p, hp, hpa⟩ := Submodule.mem_map.mp a.2
    have hpa' : Ideal.Quotient.mk veroneseIdeal.toIdeal p = a.1 := hpa
    have hw_val : (HomogeneousLocalization.mk ⟨d, a, den, hden_mem⟩ :
        HomogeneousLocalization.Away AX y0).val =
        Localization.mk a.1 (⟨y0 ^ k, k, rfl⟩ : Submonoid.powers y0) := by
      rw [HomogeneousLocalization.val_mk]; exact loc_mk_congr rfl hden.symm
    have hto_w : toFun (HomogeneousLocalization.mk ⟨d, a, den, hden_mem⟩) = xChartEval c p := by
      change locHom (HomogeneousLocalization.mk ⟨d, a, den, hden_mem⟩).val = _
      rw [hw_val, Localization.mk_eq_mk'_apply]
      refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
      change _ = (xChartQuotHom c) (y0 ^ k) * _
      rw [map_pow, hy0_one, one_pow, one_mul, ← hpa']
      rfl
    rw [hto_w, hhom d p hp]
    apply HomogeneousLocalization.val_injective
    rw [hw_val, awayMk_val]
    by_cases hdk : d = k
    · subst hdk; exact loc_mk_congr hpa' rfl
    · exfalso
      have hyk_mem : y0 ^ k ∈ AX k := by
        simpa using SetLike.pow_mem_graded k hy0_mem
      have hyk_d : y0 ^ k ∈ AX d := by rw [hden]; exact den.2
      have hyk_ne : y0 ^ k ≠ 0 := fun h0 => (one_ne_zero : (1 : MvPolynomial (Fin 2) ℂ) ≠ 0) (by
        have := congrArg (xChartQuotHom c) h0
        rwa [map_pow, hy0_one, one_pow] at this)
      have h1 := DirectSum.decompose_of_mem AX hyk_mem
      have h2 := DirectSum.decompose_of_mem AX hyk_d
      have h3 := congrArg (fun z : ⨁ i, AX i => (z k : PolyRing 5 ⧸ veroneseIdeal.toIdeal))
        (h1.symm.trans h2)
      simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hdk),
        ZeroMemClass.coe_zero] at h3
      exact hyk_ne h3
  exact RingEquiv.ofRingHom toFun invAlg
    (RingHom.ext hto_inv) (RingHom.ext hinv_to)

/-! Analogous 1-variable chart isomorphism for the smooth conic `Z = Proj AZ`. -/

noncomputable def zChartVec (b : Bool) : Fin 3 → Polynomial ℂ :=
  if b then ![Polynomial.X ^ 2, 1, Polynomial.X] else ![1, Polynomial.X ^ 2, Polynomial.X]

noncomputable def zChartEval (b : Bool) : PolyRing 5 →ₐ[ℂ] Polynomial ℂ :=
  (MvPolynomial.aeval (zChartVec b)).comp veroneseMap

def zDiag (b : Bool) : Fin 6 := if b then 1 else 0
def zGen (b : Bool) : Fin 6 := if b then 5 else 4

theorem zChartEval_ker (b : Bool) {p : PolyRing 5} (hp : p ∈ IZ0.toIdeal) :
    zChartEval b p = 0 := by
  have hle : IZ0.toIdeal ≤ RingHom.ker (zChartEval b).toRingHom := by
    refine sup_le ?_ ?_
    · intro q hq
      change (MvPolynomial.aeval (zChartVec b)) (veroneseMap q) = 0
      have hq' : veroneseMap q = 0 := hq
      rw [hq', map_zero]
    · rw [Ideal.span_singleton_le_iff_mem]
      change zChartEval b (conicForm ^ 1) = 0
      cases b <;> simp [zChartEval, conicForm, veroneseMap, veroneseGen, zChartVec]
  exact hle hp

noncomputable def zChartQuotHom (b : Bool) : (PolyRing 5 ⧸ IZ0.toIdeal) →+* Polynomial ℂ :=
  Ideal.Quotient.lift IZ0.toIdeal (zChartEval b).toRingHom fun _ hp => zChartEval_ker b hp

noncomputable def zChartRingEquiv (b : Bool) :
    HomogeneousLocalization.Away AZ
      (Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X (zDiag b))) ≃+* Polynomial ℂ := by
  let y0 : PolyRing 5 ⧸ IZ0.toIdeal := Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X (zDiag b))
  have hy0_mem : y0 ∈ AZ 1 := quot_mk_hom (MvPolynomial.isHomogeneous_X ℂ (zDiag b))
  have hy0_one : zChartQuotHom b y0 = 1 := by
    cases b <;> simp [y0, zChartQuotHom, zChartEval, zDiag, veroneseMap, veroneseGen, zChartVec]
  let locHom : Localization.Away y0 →+* Polynomial ℂ :=
    IsLocalization.Away.lift y0 (by rw [hy0_one]; exact isUnit_one)
  let toFun : HomogeneousLocalization.Away AZ y0 →+* Polynomial ℂ :=
    locHom.comp
      { toFun := HomogeneousLocalization.val
        map_one' := HomogeneousLocalization.val_one
        map_mul' := HomogeneousLocalization.val_mul
        map_zero' := HomogeneousLocalization.val_zero
        map_add' := HomogeneousLocalization.val_add }
  let mk1 : ∀ (g : PolyRing 5), g.IsHomogeneous 1 → HomogeneousLocalization.Away AZ y0 :=
    fun g hg => awayMk AZ hy0_mem 1
      ⟨Ideal.Quotient.mk IZ0.toIdeal g, quot_mk_hom hg⟩
  let tElt : HomogeneousLocalization.Away AZ y0 :=
    mk1 (MvPolynomial.X (zGen b)) (MvPolynomial.isHomogeneous_X ℂ _)
  let cHom : ℂ →+* HomogeneousLocalization.Away AZ y0 :=
    (HomogeneousLocalization.fromZeroRingHom AZ _).comp
      { toFun := fun z => ⟨algebraMap ℂ _ z, quot_mk_hom (MvPolynomial.isHomogeneous_C _ z)⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  let invHom : Polynomial ℂ →+* HomogeneousLocalization.Away AZ y0 :=
    Polynomial.eval₂RingHom cHom tElt
  have hto_inv : ∀ q : Polynomial ℂ, toFun (invHom q) = q := by
    suffices toFun.comp invHom = RingHom.id (Polynomial ℂ) from
      fun q => DFunLike.congr_fun this q
    refine Polynomial.ringHom_ext' ?_ ?_
    · ext z : 1
      simp only [RingHom.comp_apply, invHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        RingHom.id_apply, toFun]
      change locHom (cHom z).val = Polynomial.C z
      rw [show (cHom z).val = Localization.mk (algebraMap ℂ _ z) 1 from rfl,
        Localization.mk_eq_mk'_apply]
      refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
      rw [OneMemClass.coe_one, map_one, one_mul]
      change zChartEval b (MvPolynomial.C z) = Polynomial.C z
      simp [zChartEval, veroneseMap]
    · simp only [RingHom.comp_apply, invHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        RingHom.id_apply]
      change locHom tElt.val = Polynomial.X
      rw [awayMk_val, Localization.mk_eq_mk'_apply]
      refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
      change _ = zChartQuotHom b (y0 ^ 1) * _
      rw [pow_one, hy0_one, one_mul]
      cases b <;>
        simp [zChartQuotHom, zChartEval, zGen, veroneseMap, veroneseGen, zChartVec]
  have hmul_mk1 : ∀ (g₁ g₂ : PolyRing 5) (h₁ : g₁.IsHomogeneous 1) (h₂ : g₂.IsHomogeneous 1)
      (g₃ : PolyRing 5) (h₃ : g₃.IsHomogeneous 1),
      g₁ * g₂ - MvPolynomial.X (zDiag b) * g₃ ∈ IZ0.toIdeal →
      mk1 g₁ h₁ * mk1 g₂ h₂ = mk1 g₃ h₃ := by
    intro g₁ g₂ h₁ h₂ g₃ h₃ hrel
    apply HomogeneousLocalization.val_injective
    simp only [mk1, HomogeneousLocalization.val_mul, awayMk_val,
      pow_one, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
    rw [← mul_assoc]
    simp only [y0, ← map_mul]
    rw [Ideal.Quotient.eq]
    convert IZ0.toIdeal.mul_mem_left (MvPolynomial.X (zDiag b)) hrel using 1
    ring
  have hV_le : ∀ q : PolyRing 5, veroneseMap q = 0 → q ∈ IZ0.toIdeal :=
    fun _ hq => Ideal.mem_sup_left hq
  have hh_mem : conicForm ∈ IZ0.toIdeal :=
    Ideal.mem_sup_right (Ideal.subset_span (by simp))
  have ht2 : tElt ^ 2 = mk1 (MvPolynomial.X 2) (MvPolynomial.isHomogeneous_X ℂ 2) := by
    rw [sq]; refine hmul_mk1 _ _ (MvPolynomial.isHomogeneous_X ℂ _) (MvPolynomial.isHomogeneous_X ℂ _) _ (MvPolynomial.isHomogeneous_X ℂ _) (hV_le _ ?_)
    cases b <;> simp [zGen, zDiag, veroneseMap, veroneseGen] <;> ring
  have h23 : mk1 (MvPolynomial.X 2) (MvPolynomial.isHomogeneous_X ℂ 2) =
      mk1 (MvPolynomial.X 3) (MvPolynomial.isHomogeneous_X ℂ 3) := by
    apply HomogeneousLocalization.val_injective
    simp only [mk1, awayMk_val, pow_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    simp only [y0, ← map_mul]
    rw [Ideal.Quotient.eq]
    have : MvPolynomial.X (zDiag b) * MvPolynomial.X 2 -
        MvPolynomial.X (zDiag b) * MvPolynomial.X 3 =
        -(MvPolynomial.X (zDiag b) * conicForm) := by simp [conicForm]; ring
    rw [this]
    exact IZ0.toIdeal.neg_mem (IZ0.toIdeal.mul_mem_left _ hh_mem)
  have ht3 : tElt ^ 3 =
      mk1 (MvPolynomial.X (if b then 4 else 5)) (MvPolynomial.isHomogeneous_X ℂ _) := by
    rw [show tElt ^ 3 = tElt * tElt ^ 2 by ring, ht2, h23]
    refine hmul_mk1 _ _ (MvPolynomial.isHomogeneous_X ℂ _) (MvPolynomial.isHomogeneous_X ℂ _) _ (MvPolynomial.isHomogeneous_X ℂ _) (hV_le _ ?_)
    cases b <;> simp [zGen, zDiag, veroneseMap, veroneseGen] <;> ring
  have ht4 : tElt ^ 4 =
      mk1 (MvPolynomial.X (if b then 0 else 1)) (MvPolynomial.isHomogeneous_X ℂ _) := by
    rw [show tElt ^ 4 = tElt ^ 2 * tElt ^ 2 by ring, ht2, h23]
    refine hmul_mk1 _ _ (MvPolynomial.isHomogeneous_X ℂ _) (MvPolynomial.isHomogeneous_X ℂ _) _ (MvPolynomial.isHomogeneous_X ℂ _) (hV_le _ ?_)
    cases b <;> simp [zDiag, veroneseMap, veroneseGen] <;> ring
  have hone_mk1 : (1 : HomogeneousLocalization.Away AZ y0) =
      mk1 (MvPolynomial.X (zDiag b)) (MvPolynomial.isHomogeneous_X ℂ _) := by
    apply HomogeneousLocalization.val_injective
    simp only [mk1, HomogeneousLocalization.val_one, awayMk_val,
      pow_one, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [y0]⟩
  have hgen : ∀ j : Fin 6,
      invHom (zChartEval b (MvPolynomial.X j)) =
        mk1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X ℂ j) := by
    intro j
    have hX : invHom Polynomial.X = tElt := Polynomial.eval₂_X cHom tElt
    have h1_mul : ∀ c : ℕ, tElt ^ c * tElt = tElt ^ (c + 1) := fun c => by
      simpa using (pow_add tElt c 1).symm
    cases b <;> fin_cases j <;>
      simp only [Fin.isValue, zChartEval, AlgHom.comp_apply, veroneseMap, MvPolynomial.aeval_X,
        veroneseGen, zChartVec, map_pow, map_mul, map_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, one_pow, one_mul, mul_one,
        Bool.false_eq_true, ↓reduceIte, hX, ← pow_mul, h1_mul]
    all_goals
      first | rfl | exact hone_mk1 | exact ht2 | exact ht2.trans h23 | exact ht3 | exact ht4
  have hhom : ∀ (d : ℕ) (p : PolyRing 5) (hp : p.IsHomogeneous d),
      invHom (zChartEval b p) =
        awayMk AZ hy0_mem d
          ⟨Ideal.Quotient.mk IZ0.toIdeal p, quot_mk_hom hp⟩ := by
    intro d p hp
    apply HomogeneousLocalization.val_injective
    have hmon : ∀ (m : Fin 6 →₀ ℕ), m.weight 1 = d →
        (invHom (zChartEval b (MvPolynomial.monomial m (p.coeff m)))).val =
          Localization.mk (Ideal.Quotient.mk IZ0.toIdeal
            (MvPolynomial.monomial m (p.coeff m))) (⟨y0 ^ d, d, rfl⟩ : Submonoid.powers y0) := by
      intro m hmd
      have hmc : MvPolynomial.monomial m (p.coeff m) =
          MvPolynomial.C (p.coeff m) * (m.prod fun j e => MvPolynomial.X j ^ e) := by
        rw [MvPolynomial.monomial_eq]
      rw [hmc, map_mul, map_mul, HomogeneousLocalization.val_mul]
      have hC : (invHom (zChartEval b (MvPolynomial.C (p.coeff m)))).val =
          Localization.mk (Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.C (p.coeff m))) 1 := by
        have : zChartEval b (MvPolynomial.C (p.coeff m)) = Polynomial.C (p.coeff m) := by
          simp [zChartEval, veroneseMap]
        rw [this]; simp [invHom, cHom]; rfl
      have hP : (invHom (zChartEval b (m.prod fun j e => MvPolynomial.X j ^ e))).val =
          Localization.mk (Ideal.Quotient.mk IZ0.toIdeal
            (m.prod fun j e => MvPolynomial.X j ^ e))
            (⟨y0 ^ (∑ j ∈ m.support, m j), _, rfl⟩ : Submonoid.powers y0) := by
        simp only [Finsupp.prod, map_prod, map_pow, hgen]
        induction m.support using Finset.induction_on with
        | empty => simp [HomogeneousLocalization.val_one, ← Localization.mk_one]
        | @insert j s hjs ih =>
          rw [Finset.prod_insert hjs, Finset.prod_insert hjs, Finset.sum_insert hjs,
            HomogeneousLocalization.val_mul, ih, HomogeneousLocalization.val_pow,
            awayMk_val, Localization.mk_pow, Localization.mk_mul]
          simp only [pow_one]
          exact loc_mk_congr rfl (by simp [pow_add])
      have hsd : (∑ j ∈ m.support, m j) = d := by
        simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum] using hmd
      subst hsd
      rw [hC, hP, Localization.mk_mul, ← map_mul]; exact loc_mk_congr rfl (one_mul _)
    have hval_sum : ∀ (s : Finset (Fin 6 →₀ ℕ))
        (F : (Fin 6 →₀ ℕ) → HomogeneousLocalization.Away AZ y0),
        (∑ m ∈ s, F m).val = ∑ m ∈ s, (F m).val := by
      intro s F
      induction s using Finset.induction_on with
      | empty => exact HomogeneousLocalization.val_zero
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, HomogeneousLocalization.val_add, ih]
    have hmk_sum : ∀ (s : Finset (Fin 6 →₀ ℕ))
        (G : (Fin 6 →₀ ℕ) → PolyRing 5 ⧸ IZ0.toIdeal) (den : Submonoid.powers y0),
        (∑ m ∈ s, Localization.mk (G m) den) = Localization.mk (∑ m ∈ s, G m) den := by
      intro s G den
      induction s using Finset.induction_on with
      | empty => exact (Localization.mk_zero den).symm
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, ih, Localization.add_mk_self]
    conv_lhs => rw [p.as_sum, map_sum, map_sum]
    rw [hval_sum, awayMk_val]
    calc ∑ m ∈ p.support, (invHom (zChartEval b (MvPolynomial.monomial m (p.coeff m)))).val
        = ∑ m ∈ p.support, Localization.mk (Ideal.Quotient.mk IZ0.toIdeal
            (MvPolynomial.monomial m (p.coeff m))) (⟨y0 ^ d, d, rfl⟩ : Submonoid.powers y0) :=
          Finset.sum_congr rfl fun m hm => hmon m (hp (MvPolynomial.mem_support_iff.mp hm))
      _ = Localization.mk (Ideal.Quotient.mk IZ0.toIdeal p) (⟨y0 ^ d, d, rfl⟩ : Submonoid.powers y0) := by
          rw [hmk_sum, ← map_sum, ← p.as_sum]
  have hinv_to : ∀ w : HomogeneousLocalization.Away AZ y0, invHom (toFun w) = w := by
    intro w
    refine Quotient.inductionOn' w fun nd => ?_
    rcases nd with ⟨d, a, den, hden_mem⟩
    rcases (show ∃ k : ℕ, y0 ^ k = den.1 from hden_mem) with ⟨k, hden⟩
    obtain ⟨p, hp, hpa⟩ := Submodule.mem_map.mp a.2
    have hpa' : Ideal.Quotient.mk IZ0.toIdeal p = a.1 := hpa
    have hw_val : (HomogeneousLocalization.mk ⟨d, a, den, hden_mem⟩ :
        HomogeneousLocalization.Away AZ y0).val =
        Localization.mk a.1 (⟨y0 ^ k, k, rfl⟩ : Submonoid.powers y0) := by
      rw [HomogeneousLocalization.val_mk]; exact loc_mk_congr rfl hden.symm
    have hto_w : toFun (HomogeneousLocalization.mk ⟨d, a, den, hden_mem⟩) = zChartEval b p := by
      change locHom (HomogeneousLocalization.mk ⟨d, a, den, hden_mem⟩).val = _
      rw [hw_val, Localization.mk_eq_mk'_apply]
      refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
      change _ = (zChartQuotHom b) (y0 ^ k) * _
      rw [map_pow, hy0_one, one_pow, one_mul, ← hpa']
      rfl
    rw [hto_w, hhom d p hp]
    apply HomogeneousLocalization.val_injective
    rw [hw_val, awayMk_val]
    by_cases hdk : d = k
    · subst hdk; exact loc_mk_congr hpa' rfl
    · exfalso
      have hyk_mem : y0 ^ k ∈ AZ k := by
        simpa using SetLike.pow_mem_graded k hy0_mem
      have hyk_d : y0 ^ k ∈ AZ d := by rw [hden]; exact den.2
      have hyk_ne : y0 ^ k ≠ 0 := by
        intro h0
        have := congrArg (zChartQuotHom b) h0
        rw [map_pow, hy0_one, one_pow] at this
        exact one_ne_zero this
      have h1 := DirectSum.decompose_of_mem AZ hyk_mem
      have h2 := DirectSum.decompose_of_mem AZ hyk_d
      have h3 := congrArg (fun z : ⨁ i, AZ i => (z k : PolyRing 5 ⧸ IZ0.toIdeal))
        (h1.symm.trans h2)
      simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hdk),
        ZeroMemClass.coe_zero] at h3
      exact hyk_ne h3
  exact RingEquiv.ofRingHom toFun invHom (RingHom.ext hto_inv) (RingHom.ext hinv_to)

/-- General helper: if `Proj (quotGrading J)` (with `1 ∉ J`) is covered by basic opens
`D_+(mk (X (idx i)))` whose degree-0 localizations are smooth integral polynomial algebras over `ℂ`
and which share a common point, then `Proj (quotGrading J)` is `Nonempty`, `IsIntegral`, and
`Smooth` over `Spec (quotGrading J 0)`. -/
theorem proj_isReduced_of_cover {X : Scheme} {ι : Type} (U : ι → X.Opens)
    (hcov : ∀ x : X, ∃ i : ι, x ∈ U i) (hU : ∀ i : ι, IsIntegral (U i : Scheme)) :
    IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    obtain ⟨i, hxi⟩ := hcov x
    have : IsIntegral (U i : Scheme) := hU i
    have : IsReduced (U i : Scheme) := inferInstance
    have hred : _root_.IsReduced ((U i : Scheme).presheaf.stalk ⟨x, hxi⟩) :=
      AlgebraicGeometry.isReduced_stalk_of_isReduced (X := (U i : Scheme)) ⟨x, hxi⟩
    let f := (U i).ι.stalkMap ⟨x, hxi⟩
    have : IsIso f :=
      (IsOpenImmersion.iff_isIso_stalkMap (f := (U i).ι)).mp inferInstance |>.2 ⟨x, hxi⟩
    let e := asIso f
    refine ⟨fun r ⟨m, hm⟩ => ?_⟩
    have hpow : e.hom.hom r ^ m = 0 :=
      (RingHom.map_pow e.hom.hom r m).symm.trans
        ((congrArg e.hom.hom hm).trans (RingHom.map_zero e.hom.hom))
    have h0 : e.hom.hom r = 0 := hred.1 (e.hom.hom r) ⟨m, hpow⟩
    have h1 : (e.hom ≫ e.inv).hom r = 0 :=
      (congrArg e.inv.hom h0).trans (RingHom.map_zero e.inv.hom)
    rw [e.hom_inv_id] at h1
    exact h1
  exact isReduced_of_isReduced_stalk (X := X)

theorem proj_nonempty_integral_smooth {J : HomogeneousIdeal (polyGrading 5)}
    (h1 : (1 : PolyRing 5) ∉ J.toIdeal)
    {ι : Type} [Nonempty ι] (idx : ι → Fin 6)
    (hcov : ∀ x : ProjectiveSpectrum (quotGrading J),
      ∃ i : ι, x ∈ ProjectiveSpectrum.basicOpen (quotGrading J)
        (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X (idx i))))
    (pt : ProjectiveSpectrum (quotGrading J))
    (hpt : ∀ i : ι, pt ∈ ProjectiveSpectrum.basicOpen (quotGrading J)
      (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X (idx i))))
    {σ : Type} [Finite σ]
    (eqv : ∀ i : ι, HomogeneousLocalization.Away (quotGrading J)
      (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X (idx i))) ≃+* MvPolynomial σ ℂ)
    (heqv_alg : ∀ (i : ι) (z : ℂ),
      eqv i (HomogeneousLocalization.fromZeroRingHom (quotGrading J) _
        ⟨algebraMap ℂ _ z, quot_mk_hom (MvPolynomial.isHomogeneous_C _ z)⟩) =
        MvPolynomial.C z) :
    Nonempty (Proj (quotGrading J)) ∧
      IsIntegral (Proj (quotGrading J)) ∧
      Smooth (Proj.toSpecZero (quotGrading J)) := by
  let 𝒜 := quotGrading J
  let U : ι → (Proj 𝒜).Opens := fun i =>
    Proj.basicOpen 𝒜 (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X (idx i)))
  have hdeg : ∀ i : ι, Ideal.Quotient.mk J.toIdeal (MvPolynomial.X (idx i)) ∈ 𝒜 1 :=
    fun i => quot_mk_hom (MvPolynomial.isHomogeneous_X ℂ (idx i))
  let hchartIso : ∀ i : ι, (U i : Scheme) ≅ Spec (.of (MvPolynomial σ ℂ)) := fun i =>
    Proj.basicOpenIsoSpec 𝒜 (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X (idx i)))
      (hdeg i) Nat.one_pos ≪≫
      Scheme.Spec.mapIso ((eqv i).toCommRingCatIso).symm.op
  have hU_int : ∀ i : ι, IsIntegral (U i : Scheme) := fun i => by
    have : IsDomain (CommRingCat.of (MvPolynomial σ ℂ)) :=
      inferInstanceAs (IsDomain (MvPolynomial σ ℂ))
    have : IsIntegral (Spec (.of (MvPolynomial σ ℂ))) :=
      (affine_isIntegral_iff (.of (MvPolynomial σ ℂ))).mpr this
    have : Nonempty (U i : Scheme) := ⟨⟨pt, hpt i⟩⟩
    exact isIntegral_of_isOpenImmersion (hchartIso i).hom
  have hne : Nonempty (Proj 𝒜) := ⟨pt⟩
  have hU_pre : ∀ i : ι, IsPreirreducible (U i : Set (Proj 𝒜)) := fun i => by
    have : IsIntegral (U i : Scheme) := hU_int i
    have hrange : Set.range (U i).ι.base = (U i : Set (Proj 𝒜)) :=
      congrArg Opens.carrier (U i).opensRange_ι
    rw [← hrange, ← Set.image_univ]
    exact PreirreducibleSpace.isPreirreducible_univ.image (U i).ι.base
      (U i).ι.continuous.continuousOn
  have : IrreducibleSpace (Proj 𝒜) :=
    { isPreirreducible_univ := fun G₁ G₂ hG₁ hG₂ ⟨x₁, _, hx₁⟩ ⟨x₂, _, hx₂⟩ => by
        obtain ⟨i₁, hxi₁⟩ := hcov x₁
        obtain ⟨i₂, hxi₂⟩ := hcov x₂
        obtain ⟨y, _, hyG₁, hyi₂⟩ :=
          hU_pre i₁ G₁ (U i₂) hG₁ (U i₂).2 ⟨x₁, hxi₁, hx₁⟩ ⟨pt, hpt i₁, hpt i₂⟩
        obtain ⟨z, _, hzG₁, hzG₂⟩ :=
          hU_pre i₂ G₁ G₂ hG₁ hG₂ ⟨y, hyi₂, hyG₁⟩ ⟨x₂, hxi₂, hx₂⟩
        exact ⟨z, Set.mem_univ z, hzG₁, hzG₂⟩
      toNonempty := hne }
  -- Smoothness of Proj.toSpecZero 𝒜
  let g0 : ℂ →+* (PolyRing 5 ⧸ J.toIdeal) :=
    (Ideal.Quotient.mk J.toIdeal).comp MvPolynomial.C
  let f0 : ℂ →+* 𝒜 0 :=
    { toFun := fun z => ⟨g0 z, quot_mk_hom (MvPolynomial.isHomogeneous_C _ z)⟩
      map_one' := Subtype.ext (g0.map_one)
      map_mul' := fun z₁ z₂ => Subtype.ext (g0.map_mul z₁ z₂)
      map_zero' := Subtype.ext (g0.map_zero)
      map_add' := fun z₁ z₂ => Subtype.ext (g0.map_add z₁ z₂) }
  have hf0_bij : Function.Bijective f0 := by
    refine ⟨?_, ?_⟩
    · intro z₁ z₂ hz
      have hsub : MvPolynomial.C (z₁ - z₂) ∈ J.toIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hz)
      by_contra hne'
      have hunit : IsUnit (MvPolynomial.C (z₁ - z₂) : PolyRing 5) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne')).map MvPolynomial.C
      exact h1 (J.toIdeal.eq_top_of_isUnit_mem hsub hunit ▸ Submodule.mem_top)
    · rintro ⟨_, hp⟩
      obtain ⟨p, hp0, rfl⟩ := Submodule.mem_map.mp hp
      refine ⟨MvPolynomial.constantCoeff p,
        Subtype.ext (congrArg (Ideal.Quotient.mk J.toIdeal) ?_)⟩
      ext m
      by_cases hm : m = 0
      · subst hm; simp [MvPolynomial.coeff_C, MvPolynomial.constantCoeff_eq]
      · change (MvPolynomial.C (MvPolynomial.constantCoeff p)).coeff m = p.coeff m
        rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
        symm; by_contra hne'
        have h0 := hp0 hne'
        obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := Finsupp.ne_iff.mp hm
        have hle : m j ≤ ∑ k ∈ m.support, m k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
        simp only [Finsupp.weight_apply, Finsupp.sum,
          Pi.one_apply, smul_eq_mul, mul_one] at h0
        omega
  let hzeroEquiv : ℂ ≃+* 𝒜 0 := RingEquiv.ofBijective f0 hf0_bij
  have hsmooth : Smooth (Proj.toSpecZero 𝒜) := by
    have : IsZariskiLocalAtSource (P := @AlgebraicGeometry.Smooth.{0}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @AlgebraicGeometry.Smooth.{0})
        (Q := RingHom.Smooth.{0})
    refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @AlgebraicGeometry.Smooth.{0}) U
      (Opens.ext (Set.eq_univ_iff_forall.mpr fun x =>
        Opens.mem_iSup.mpr (hcov x))) fun i => ?_
    let f_alg : CommRingCat.of ℂ ⟶ CommRingCat.of (MvPolynomial σ ℂ) :=
      CommRingCat.ofHom (algebraMap ℂ (MvPolynomial σ ℂ))
    have hcomp : (U i).ι ≫ Proj.toSpecZero 𝒜 =
        (hchartIso i).hom ≫ Spec.map f_alg ≫
          Spec.map (CommRingCat.ofHom hzeroEquiv.symm.toRingHom) := by
      dsimp only [hchartIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom]
      rw [Category.assoc]
      change _ = _ ≫ Spec.map _ ≫ Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp_assoc, ← Spec.map_comp]
      have hbase : (U i).ι ≫ Proj.toSpecZero 𝒜 =
          (Proj.basicOpenIsoSpec 𝒜 (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X (idx i)))
            (hdeg i) Nat.one_pos).hom ≫
            Spec.map (CommRingCat.ofHom
              (HomogeneousLocalization.fromZeroRingHom 𝒜 _)) := by
        rw [← Iso.inv_comp_eq]
        exact Proj.awayι_toSpecZero 𝒜 _ (hdeg i) Nat.one_pos
      rw [hbase]
      congr 2
      ext ⟨_, hz⟩
      obtain ⟨z, hz_eq⟩ := hzeroEquiv.surjective ⟨_, hz⟩
      rw [← hz_eq]
      congr 1
      apply (eqv i).injective
      have hr : ((CommRingCat.ofHom hzeroEquiv.symm.toRingHom ≫ f_alg ≫
          (eqv i).toCommRingCatIso.symm.op.hom.unop).hom (hzeroEquiv z)) =
          (eqv i).symm (MvPolynomial.C z) := by
        change (eqv i).symm (MvPolynomial.C (hzeroEquiv.symm (hzeroEquiv z))) = _
        rw [RingEquiv.symm_apply_apply]
      have hfz : hzeroEquiv z =
          ⟨algebraMap ℂ _ z, quot_mk_hom (MvPolynomial.isHomogeneous_C _ z)⟩ :=
        Subtype.ext (by rw [RingEquiv.ofBijective_apply]; rfl)
      change (eqv i) ((HomogeneousLocalization.fromZeroRingHom 𝒜 _) (hzeroEquiv z)) = _
      rw [hr, RingEquiv.apply_symm_apply, hfz]
      exact heqv_alg i z

    rw [hcomp]
    have hsm_alg : Algebra.Smooth ℂ (MvPolynomial σ ℂ) := ⟨inferInstance, inferInstance⟩
    have : Smooth (Spec.map f_alg) :=
      HasRingHomProperty.Spec_iff (P := @Smooth).mpr
        (RingHom.smooth_algebraMap.mpr hsm_alg)
    have : IsIso (Spec.map (CommRingCat.ofHom hzeroEquiv.symm.toRingHom)) :=
      inferInstanceAs (IsIso (Spec.map (hzeroEquiv.symm.toCommRingCatIso).hom))
    exact MorphismProperty.comp_mem @Smooth _ _ inferInstance
      (MorphismProperty.comp_mem @Smooth _ _ ‹Smooth (Spec.map f_alg)› inferInstance)
  have : IsReduced (Proj 𝒜) := proj_isReduced_of_cover U hcov hU_int
  exact ⟨hne, isIntegral_of_irreducibleSpace_of_isReduced (Proj 𝒜), hsmooth⟩

/-- Homogeneous evaluation homomorphism `ℂ[Y₀,...,Y₅] →+* Polynomial ℂ` along the line `ℂ · v`,
sending `p` to `(veroneseMap p)(T v₀, T v₁, T v₂)`. -/
noncomputable def rayEval (v : Fin 3 → ℂ) : PolyRing 5 →+* Polynomial ℂ :=
  ((MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (v i) * Polynomial.X)).comp
    veroneseMap).toRingHom

theorem rayEval_hom (v : Fin 3 → ℂ) {d : ℕ} {p : PolyRing 5} (hp : p.IsHomogeneous d) :
    rayEval v p = Polynomial.monomial (2 * d) (MvPolynomial.eval v (veroneseMap p)) := by
  have hvp := veroneseMap_hom hp
  change (MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (v i) * Polynomial.X))
    (veroneseMap p) = _
  set q := veroneseMap p
  rw [← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.eval_eq', map_sum, Finset.sum_mul]
  conv_lhs => rw [q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd : (∑ i : Fin 3, m i) = 2 * d := by rw [Fin.sum_univ_three]; exact weight_fin3 (hvp (MvPolynomial.mem_support_iff.mp hm))
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Algebra.smul_def, Polynomial.algebraMap_eq, map_mul, mul_assoc]
  congr 1
  rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ m.support)
    (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])]
  rw [Finset.prod_congr rfl fun i _ => mul_pow _ _ _, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hmd]
  congr 1
  simp [← map_pow, ← map_prod]

/-- Closed point `[v₀ : v₁ : v₂] ∈ Proj (quotGrading J)` when `J ≤ ker (rayEval v)`. -/
noncomputable def rayPoint {J : HomogeneousIdeal (polyGrading 5)} (v : Fin 3 → ℂ)
    (hker : J.toIdeal ≤ RingHom.ker (rayEval v))
    {j₀ : Fin 6} (hj₀ : MvPolynomial.eval v (veroneseGen j₀) ≠ 0) :
    ProjectiveSpectrum (quotGrading J) :=
  let φ : (PolyRing 5 ⧸ J.toIdeal) →+* Polynomial ℂ :=
    Ideal.Quotient.lift J.toIdeal (rayEval v) hker
  { asHomogeneousIdeal :=
      { toSubmodule := RingHom.ker φ
        is_homogeneous' := fun i q (hq : φ q = 0) => by
          refine Quotient.inductionOn' q (fun p (hp : rayEval v p = 0) => ?_) hq
          change rayEval v (decompose (polyGrading 5) p i : PolyRing 5) = 0
          rw [rayEval_hom v (decompose (polyGrading 5) p i).2]
          suffices MvPolynomial.eval v (veroneseMap (decompose (polyGrading 5) p i : PolyRing 5)) =
              0 by simp [this]
          have hsum : rayEval v p = ∑ k ∈ (decompose (polyGrading 5) p).support,
              Polynomial.monomial (2 * k)
                (MvPolynomial.eval v (veroneseMap (decompose (polyGrading 5) p k : PolyRing 5))) := by
            conv_lhs => rw [poly_eq_sum_decompose p]
            rw [map_sum]
            exact Finset.sum_congr rfl fun k _ => rayEval_hom v (decompose (polyGrading 5) p k).2
          rw [hp] at hsum
          have hc := congrArg (fun f : Polynomial ℂ => f.coeff (2 * i)) hsum.symm
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
            Polynomial.coeff_zero] at hc
          by_cases hi : i ∈ (decompose (polyGrading 5) p).support
          · rw [Finset.sum_eq_single i (fun k _ hki => if_neg (by omega))
              (fun hni => absurd hi hni), if_pos rfl] at hc
            exact hc
          · have h0 : decompose (polyGrading 5) p i = 0 := DFinsupp.notMem_support_iff.mp hi
            simp [h0] }
    isPrime := RingHom.ker_isPrime φ
    not_irrelevant_le := fun hle => by
      have hmem : Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j₀) ∈
          HomogeneousIdeal.irrelevant (quotGrading J) := by
        rw [HomogeneousIdeal.mem_irrelevant_iff]
        have h1 : Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j₀) ∈ quotGrading J 1 :=
          quot_mk_hom (MvPolynomial.isHomogeneous_X ℂ j₀)
        exact congrArg Subtype.val
          ((congrArg (fun d => d 0) (DirectSum.decompose_of_mem (quotGrading J) h1)).trans
            (DirectSum.of_eq_of_ne _ _ _ (by omega)))
      have h0 : rayEval v (MvPolynomial.X j₀) = 0 := hle hmem
      rw [rayEval_hom v (MvPolynomial.isHomogeneous_X ℂ j₀)] at h0
      exact hj₀ (by simpa [veroneseMap] using congrArg (fun f => f.coeff 2) h0) }

theorem mem_basicOpen_rayPoint {J : HomogeneousIdeal (polyGrading 5)} (v : Fin 3 → ℂ)
    (hker : J.toIdeal ≤ RingHom.ker (rayEval v))
    {j₀ : Fin 6} (hj₀ : MvPolynomial.eval v (veroneseGen j₀) ≠ 0)
    {p : PolyRing 5} {d : ℕ} (hp : p.IsHomogeneous d) :
    rayPoint v hker hj₀ ∈
      ProjectiveSpectrum.basicOpen (quotGrading J) (Ideal.Quotient.mk J.toIdeal p) ↔
      MvPolynomial.eval v (veroneseMap p) ≠ 0 := by
  change ¬ (rayEval v p = 0) ↔ _
  rw [rayEval_hom v hp, Polynomial.monomial_eq_zero_iff]

theorem not_irrelevant_of_all_vars {J : HomogeneousIdeal (polyGrading 5)}
    (x : ProjectiveSpectrum (quotGrading J))
    (hall : ∀ j : Fin 6, Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j) ∈ x.asHomogeneousIdeal) :
    False := by
  refine x.not_irrelevant_le fun q hq => ?_
  refine Quotient.inductionOn' q (fun p hp => ?_) hq
  have hp0 : Ideal.Quotient.mk J.toIdeal (decompose (polyGrading 5) p 0 : PolyRing 5) = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff (quotGrading J) _).mp hp
  change Ideal.Quotient.mk J.toIdeal p ∈ x.asHomogeneousIdeal.toIdeal
  rw [poly_eq_sum_decompose p, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k = 0
  · subst hk; rw [hp0]; exact Submodule.zero_mem _
  · set r := (decompose (polyGrading 5) p k : PolyRing 5)
    have hr : r.IsHomogeneous k := (decompose (polyGrading 5) p k).2
    rw [r.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmk : (∑ j ∈ m.support, m j) = k := by
      simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum] using
        hr (MvPolynomial.mem_support_iff.mp hm)
    obtain ⟨j, _, hmj⟩ : ∃ j ∈ m.support, 0 < m j := by
      by_contra h; push Not at h
      have : ∑ j ∈ m.support, m j = 0 :=
        Finset.sum_eq_zero fun j hj => Nat.eq_zero_of_le_zero (h j hj)
      omega
    have hle_m : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr hmj
    have hm_eq : m = Finsupp.single j 1 + (m - Finsupp.single j 1) :=
      (add_tsub_cancel_of_le hle_m).symm
    let m' := m - Finsupp.single j 1
    rw [hm_eq]
    rw [show MvPolynomial.monomial (Finsupp.single j 1 + m') (r.coeff (Finsupp.single j 1 + m')) =
      MvPolynomial.X j * MvPolynomial.monomial m' (r.coeff (Finsupp.single j 1 + m')) by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul], map_mul]
    exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ (hall j)

theorem veronese_cover (x : ProjectiveSpectrum AX) :
    ∃ c : Fin 3, x ∈ ProjectiveSpectrum.basicOpen AX
      (Ideal.Quotient.mk veroneseIdeal.toIdeal (MvPolynomial.X (yDiag c))) := by
  by_contra hno; push Not at hno
  have hd : ∀ c : Fin 3, Ideal.Quotient.mk veroneseIdeal.toIdeal (MvPolynomial.X (yDiag c)) ∈
      x.asHomogeneousIdeal := fun c => Set.notMem_compl_iff.mp (hno c)
  have hsq : ∀ (j : Fin 6) (c₁ c₂ : Fin 3),
      MvPolynomial.X j ^ 2 - MvPolynomial.X (yDiag c₁) * MvPolynomial.X (yDiag c₂) ∈
        veroneseIdeal.toIdeal →
      Ideal.Quotient.mk veroneseIdeal.toIdeal (MvPolynomial.X j) ∈ x.asHomogeneousIdeal := by
    intro j c₁ c₂ hrel
    apply x.isPrime.mem_of_pow_mem 2
    have heq : Ideal.Quotient.mk veroneseIdeal.toIdeal (MvPolynomial.X j) ^ 2 =
        Ideal.Quotient.mk veroneseIdeal.toIdeal (MvPolynomial.X (yDiag c₁)) *
          Ideal.Quotient.mk veroneseIdeal.toIdeal (MvPolynomial.X (yDiag c₂)) := by
      rw [← map_pow, ← map_mul, Ideal.Quotient.eq]; exact hrel
    rw [heq]; exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ (hd c₁)
  refine not_irrelevant_of_all_vars x fun j => ?_
  fin_cases j
  · exact hd 0
  · exact hd 1
  · exact hd 2
  · exact hsq 3 0 1 (by change veroneseMap _ = 0; simp [veroneseMap, veroneseGen, yDiag]; ring)
  · exact hsq 4 0 2 (by change veroneseMap _ = 0; simp [veroneseMap, veroneseGen, yDiag]; ring)
  · exact hsq 5 1 2 (by change veroneseMap _ = 0; simp [veroneseMap, veroneseGen, yDiag]; ring)

theorem conic_cover (x : ProjectiveSpectrum AZ) :
    ∃ b : Bool, x ∈ ProjectiveSpectrum.basicOpen AZ
      (Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X (zDiag b))) := by
  by_contra hno; push Not at hno
  have h0 : Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X 0) ∈ x.asHomogeneousIdeal :=
    Set.notMem_compl_iff.mp (hno false)
  have h1 : Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X 1) ∈ x.asHomogeneousIdeal :=
    Set.notMem_compl_iff.mp (hno true)
  have hsq : ∀ (j a b : Fin 6),
      Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X a) ∈ x.asHomogeneousIdeal →
      veroneseMap (MvPolynomial.X j ^ 2 - MvPolynomial.X a * MvPolynomial.X b) = 0 →
      Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X j) ∈ x.asHomogeneousIdeal := by
    intro j a b ha hrel
    apply x.isPrime.mem_of_pow_mem 2
    have : Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X j) ^ 2 =
        Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X a) *
          Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X b) := by
      rw [← map_pow, ← map_mul, Ideal.Quotient.eq]; exact Ideal.mem_sup_left hrel
    rw [this]; exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ ha
  have h3 := hsq 3 0 1 h0 (by simp [veroneseMap, veroneseGen]; ring)
  have h2 : Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X 2) ∈ x.asHomogeneousIdeal := by
    have : Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X 3) =
        Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X 2) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_sup_right (Ideal.subset_span (by simp [conicForm])))
    exact this ▸ h3
  have h4 := hsq 4 0 2 h0 (by simp [veroneseMap, veroneseGen]; ring)
  have h5 := hsq 5 1 2 h1 (by simp [veroneseMap, veroneseGen]; ring)
  exact not_irrelevant_of_all_vars x fun j => by fin_cases j <;> assumption

theorem rayEval_ker_IZ0 (t : ℂ) : IZ0.toIdeal ≤ RingHom.ker (rayEval ![1, t ^ 2, t]) := by
  refine sup_le (fun p hp => ?_) ?_
  · change (MvPolynomial.aeval _) (veroneseMap p) = 0
    have hp' : veroneseMap p = 0 := hp; rw [hp', map_zero]
  · rw [Ideal.span_singleton_le_iff_mem]
    change rayEval ![1, t ^ 2, t] (conicForm ^ 1) = 0
    rw [pow_one, rayEval_hom _ conicForm_hom]
    simp [conicForm, veroneseMap, veroneseGen]

theorem veronese_geom :
    Nonempty (Proj AX) ∧ IsIntegral (Proj AX) ∧ Smooth (Proj.toSpecZero AX) := by
  have h1 : (1 : PolyRing 5) ∉ veroneseIdeal.toIdeal := fun hm =>
    veroneseIdeal_isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm isUnit_one)
  have hker1 : veroneseIdeal.toIdeal ≤ RingHom.ker (rayEval ![1, 1, 1]) := fun p hp => by
    change (MvPolynomial.aeval _) (veroneseMap p) = 0
    have hp' : veroneseMap p = 0 := hp; rw [hp', map_zero]
  have hj0 : MvPolynomial.eval (![1, 1, 1] : Fin 3 → ℂ) (veroneseGen 0) ≠ 0 := by
    simp [veroneseGen]
  refine proj_nonempty_integral_smooth h1 yDiag veronese_cover (rayPoint ![1, 1, 1] hker1 hj0)
    (fun c => by
      rw [mem_basicOpen_rayPoint _ _ _ (MvPolynomial.isHomogeneous_X ℂ _)]
      fin_cases c <;> simp [veroneseMap, veroneseGen, yDiag])
    xChartRingEquiv (fun c z => ?_)
  let y0 := Ideal.Quotient.mk veroneseIdeal.toIdeal (MvPolynomial.X (yDiag c))
  have hy0 : IsUnit (xChartQuotHom c y0) := by
    change IsUnit (xChartEval c (MvPolynomial.X (yDiag c))); rw [xChartEval_yDiag c]; exact isUnit_one
  change IsLocalization.Away.lift (g := xChartQuotHom c) y0 hy0
    (Localization.mk (algebraMap ℂ _ z) 1) = MvPolynomial.C z
  rw [Localization.mk_eq_mk'_apply]
  refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
  rw [OneMemClass.coe_one, map_one, one_mul]
  change xChartEval c (MvPolynomial.C z) = MvPolynomial.C z
  simp [xChartEval, veroneseMap]

theorem conic_geom :
    Nonempty (Proj AZ) ∧ IsIntegral (Proj AZ) ∧ Smooth (Proj.toSpecZero AZ) := by
  have h1 : (1 : PolyRing 5) ∉ IZ0.toIdeal := fun hmem =>
    one_ne_zero (show (1 : Polynomial ℂ) = 0 by simpa using zChartEval_ker false hmem)
  have hker1 : IZ0.toIdeal ≤ RingHom.ker (rayEval ![1, 1, 1]) := by
    simpa using rayEval_ker_IZ0 1
  have hj0 : MvPolynomial.eval (![1, 1, 1] : Fin 3 → ℂ) (veroneseGen 0) ≠ 0 := by
    simp [veroneseGen]
  let polyToMv : Polynomial ℂ ≃+* MvPolynomial (Fin 1) ℂ :=
    RingEquiv.ofRingHom
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
      (MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X))
      (MvPolynomial.ringHom_ext (fun _ => by simp) (fun i => by fin_cases i; simp))
      (Polynomial.ringHom_ext' (by ext; simp) (by simp))
  refine proj_nonempty_integral_smooth h1 zDiag conic_cover (rayPoint ![1, 1, 1] hker1 hj0)
    (fun b => by
      rw [mem_basicOpen_rayPoint _ _ _ (MvPolynomial.isHomogeneous_X ℂ _)]
      cases b <;> simp [veroneseMap, veroneseGen, zDiag])
    (fun b => (zChartRingEquiv b).trans polyToMv) (fun b z => ?_)
  have hz : zChartRingEquiv b (HomogeneousLocalization.fromZeroRingHom AZ _
      ⟨algebraMap ℂ _ z, quot_mk_hom (MvPolynomial.isHomogeneous_C _ z)⟩) = Polynomial.C z := by
    let y0 := Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X (zDiag b))
    have hy0 : IsUnit (zChartQuotHom b y0) := by
      have : zChartQuotHom b y0 = 1 := by
        cases b <;> simp [y0, zChartQuotHom, zChartEval, zDiag, veroneseMap, veroneseGen, zChartVec]
      rw [this]; exact isUnit_one
    change IsLocalization.Away.lift (g := zChartQuotHom b) y0 hy0
      (Localization.mk (algebraMap ℂ _ z) 1) = Polynomial.C z
    rw [Localization.mk_eq_mk'_apply]
    refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
    rw [OneMemClass.coe_one, map_one, one_mul]
    change zChartEval b (MvPolynomial.C z) = Polynomial.C z
    simp [zChartEval, veroneseMap]
  simp [hz, polyToMv]

/-! ### Section 3: Generic stalk on `Z`, no-poles lemma, and classification of `i(𝒪_Z(n))` -/

abbrev K := FractionRing (Polynomial ℂ)
abbrev KS := FractionRing (Polynomial (Polynomial ℂ))

/-- Bigraded evaluation `ℂ[Y₀,...,Y₅] →+* (ℂ[T])[S]` sending `p` to `(veroneseMap p)(S, ST², ST)`. -/
noncomputable def zBigraded : PolyRing 5 →+* Polynomial (Polynomial ℂ) :=
  ((MvPolynomial.aeval
    (![Polynomial.X, Polynomial.C (Polynomial.X ^ 2) * Polynomial.X,
       Polynomial.C Polynomial.X * Polynomial.X] : Fin 3 → Polynomial (Polynomial ℂ))).comp
    veroneseMap).toRingHom

theorem zBigraded_hom {d : ℕ} {p : PolyRing 5} (hp : p.IsHomogeneous d) :
    zBigraded p = Polynomial.monomial (2 * d) (zChartEval false p) := by
  have hvp := veroneseMap_hom hp
  change (MvPolynomial.aeval _) (veroneseMap p) =
    Polynomial.monomial (2 * d) ((MvPolynomial.aeval (zChartVec false)) (veroneseMap p))
  set q := veroneseMap p
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  conv_lhs => rw [q.as_sum, map_sum]
  conv_rhs => rw [q.as_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd : (∑ i : Fin 3, m i) = 2 * d := by rw [Fin.sum_univ_three]; exact weight_fin3 (hvp (MvPolynomial.mem_support_iff.mp hm))
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
    Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_eq, map_mul, mul_assoc]
  congr 1
  rw [finsupp_prod_fin3, finsupp_prod_fin3]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zChartVec,
    Bool.false_eq_true, ↓reduceIte, one_pow, one_mul, map_mul, map_pow, mul_pow]
  have h3 : m 0 + m 1 + m 2 = 2 * d := by simpa [Fin.sum_univ_three] using hmd
  rw [← h3]; ring

theorem zBigraded_ker_IZ0 : IZ0.toIdeal ≤ RingHom.ker zBigraded := by
  refine sup_le (fun p hp => ?_) ?_
  · change (MvPolynomial.aeval _) (veroneseMap p) = 0
    have hp' : veroneseMap p = 0 := hp; rw [hp', map_zero]
  · rw [Ideal.span_singleton_le_iff_mem]
    change zBigraded (conicForm ^ 1) = 0
    rw [pow_one, zBigraded_hom conicForm_hom, zChartEval_ker false
      (Ideal.mem_sup_right (Ideal.subset_span (by simp))), Polynomial.monomial_zero_right]

noncomputable def zBigradedQuot : (PolyRing 5 ⧸ IZ0.toIdeal) →+* Polynomial (Polynomial ℂ) :=
  Ideal.Quotient.lift IZ0.toIdeal zBigraded zBigraded_ker_IZ0

/-- Generic point `η_Z ∈ Proj AZ` of the conic `Z`. -/
noncomputable def etaZ : ProjectiveSpectrum AZ where
  asHomogeneousIdeal :=
    { toSubmodule := RingHom.ker zBigradedQuot
      is_homogeneous' := fun i q (hq : zBigradedQuot q = 0) => by
        refine Quotient.inductionOn' q (fun p (hp : zBigraded p = 0) => ?_) hq
        change zBigraded (decompose (polyGrading 5) p i : PolyRing 5) = 0
        rw [zBigraded_hom (decompose (polyGrading 5) p i).2]
        have hsum : zBigraded p = ∑ k ∈ (decompose (polyGrading 5) p).support,
            Polynomial.monomial (2 * k)
              (zChartEval false (decompose (polyGrading 5) p k : PolyRing 5)) := by
          conv_lhs => rw [poly_eq_sum_decompose p]
          rw [map_sum]
          exact Finset.sum_congr rfl fun k _ => zBigraded_hom (decompose (polyGrading 5) p k).2
        rw [hp] at hsum
        have hc := congrArg (fun F => F.coeff (2 * i)) hsum.symm
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
          Polynomial.coeff_zero] at hc
        by_cases hi : i ∈ (decompose (polyGrading 5) p).support
        · rw [Finset.sum_eq_single i (fun k _ hki => if_neg (by omega))
            (fun hni => absurd hi hni), if_pos rfl] at hc
          simp [hc]
        · have h0 : decompose (polyGrading 5) p i = 0 := DFinsupp.notMem_support_iff.mp hi
          simp [h0] }
  isPrime := RingHom.ker_isPrime zBigradedQuot
  not_irrelevant_le := fun hle => by
    have hmem : Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X 0) ∈
        HomogeneousIdeal.irrelevant AZ := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      exact congrArg Subtype.val
        ((congrArg (fun d => d 0) (DirectSum.decompose_of_mem AZ
          (quot_mk_hom (MvPolynomial.isHomogeneous_X ℂ 0)))).trans
          (DirectSum.of_eq_of_ne _ _ _ (by omega)))
    have h0 : zBigraded (MvPolynomial.X 0) = 0 := hle hmem
    rw [zBigraded_hom (MvPolynomial.isHomogeneous_X ℂ 0)] at h0
    have h10 : (1 : Polynomial ℂ) = 0 := by
      simpa [zChartEval, veroneseMap, veroneseGen, zChartVec] using
        congrArg (fun F : Polynomial (Polynomial ℂ) => F.coeff 2) h0
    exact one_ne_zero h10

theorem zChartEval_natDegree_le {d : ℕ} {p : PolyRing 5} (hp : p.IsHomogeneous d) :
    (zChartEval false p).natDegree ≤ 4 * d := by
  have hvp := veroneseMap_hom hp
  change ((MvPolynomial.aeval (zChartVec false)) (veroneseMap p)).natDegree ≤ 4 * d
  set r := veroneseMap p
  rw [r.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hmd : m 0 + m 1 + m 2 = 2 * d := weight_fin3 (hvp (MvPolynomial.mem_support_iff.mp hm))
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Algebra.smul_def, Polynomial.algebraMap_eq, finsupp_prod_fin3]
  simp only [Fin.isValue, zChartVec, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, one_pow, one_mul, ← pow_mul, ← pow_add]
  exact le_trans (Polynomial.natDegree_C_mul_le _ _)
    (le_trans (Polynomial.natDegree_X_pow_le _) (by omega))

theorem zChartEval_coeff_top {d : ℕ} {p : PolyRing 5} (hp : p.IsHomogeneous d) :
    (zChartEval false p).coeff (4 * d) = MvPolynomial.eval ![0, 1, 0] (veroneseMap p) := by
  have hvp := veroneseMap_hom hp
  change ((MvPolynomial.aeval (zChartVec false)) (veroneseMap p)).coeff (4 * d) = _
  set r := veroneseMap p
  rw [r.as_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd : m 0 + m 1 + m 2 = 2 * d := weight_fin3 (hvp (MvPolynomial.mem_support_iff.mp hm))
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Algebra.smul_def, Polynomial.algebraMap_eq, finsupp_prod_fin3, finsupp_prod_fin3]
  simp only [Fin.isValue, zChartVec, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, one_pow, one_mul, ← pow_mul, ← pow_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hm1 : m 1 = 2 * d
  · have hm0 : m 0 = 0 := by omega
    have hm2 : m 2 = 0 := by omega
    simp [hm0, hm1, hm2, show 2 * (2 * d) = 4 * d by omega]
  · have hne : 4 * d ≠ 2 * m 1 + m 2 := by omega
    rcases (show m 0 ≠ 0 ∨ m 2 ≠ 0 by omega) with h0 | h2
    · simp [hne, zero_pow h0]
    · simp [hne, zero_pow h2]

theorem zChartEval_natDegree_eq_of_inf {d : ℕ} {p : PolyRing 5} (hp : p.IsHomogeneous d)
    (hinf : MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ) (veroneseMap p) ≠ 0) :
    (zChartEval false p).natDegree = 4 * d :=
  le_antisymm (zChartEval_natDegree_le hp)
    (Polynomial.le_natDegree_of_ne_zero (by rwa [zChartEval_coeff_top hp]))

theorem mem_open_of_le {x y : ProjectiveSpectrum AZ}
    (hle : x.asHomogeneousIdeal.toIdeal ≤ y.asHomogeneousIdeal.toIdeal)
    {W : Opens (ProjectiveSpectrum.top AZ)} (hy : y ∈ W) : x ∈ W := by
  obtain ⟨S, hS⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus AZ W.1ᶜ).mp W.2.isClosed_compl
  by_contra hx
  have hxS : S ⊆ x.asHomogeneousIdeal := by
    have : x ∈ ProjectiveSpectrum.zeroLocus AZ S := hS ▸ (show x ∉ W.1 from hx)
    exact this
  have hyS : y ∈ ProjectiveSpectrum.zeroLocus AZ S := Set.Subset.trans hxS hle
  have hyc : y ∈ W.1ᶜ := hS.symm ▸ hyS
  exact hyc hy

theorem etaZ_mem_of_rayPoint_mem (t : ℂ) {W : Opens (ProjectiveSpectrum.top AZ)}
    (hj0 : MvPolynomial.eval (![1, t ^ 2, t] : Fin 3 → ℂ) (veroneseGen 0) ≠ 0)
    (ht : rayPoint ![1, t ^ 2, t] (rayEval_ker_IZ0 t) hj0 ∈ W) : etaZ ∈ W := by
  refine mem_open_of_le (x := etaZ) (fun q hq => ?_) ht
  have hq' : zBigradedQuot q = 0 := hq
  revert hq'
  refine Quotient.inductionOn' q fun p (hp : zBigraded p = 0) => ?_
  change rayEval ![1, t ^ 2, t] p = 0
  have h3 : (Polynomial.mapRingHom (Polynomial.evalRingHom t)).comp
      (MvPolynomial.aeval
        (![Polynomial.X, Polynomial.C (Polynomial.X ^ 2) * Polynomial.X,
           Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 3 → Polynomial (Polynomial ℂ))).toRingHom =
      (MvPolynomial.aeval (R := ℂ) (fun i : Fin 3 =>
        Polynomial.C ((![1, t ^ 2, t] : Fin 3 → ℂ) i) * Polynomial.X)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun z => by simp [Polynomial.algebraMap_eq]) fun k => ?_
    fin_cases k <;> simp
  have hmap : Polynomial.map (Polynomial.evalRingHom t) (zBigraded p) =
      rayEval ![1, t ^ 2, t] p := DFunLike.congr_fun h3 (veroneseMap p)
  rw [← hmap, hp]; exact Polynomial.map_zero _

theorem rayEval_ker_IZ0_inf : IZ0.toIdeal ≤ RingHom.ker (rayEval ![0, 1, 0]) := by
  refine sup_le (fun p hp => ?_) ?_
  · change (MvPolynomial.aeval _) (veroneseMap p) = 0
    have hp' : veroneseMap p = 0 := hp; rw [hp', map_zero]
  · rw [Ideal.span_singleton_le_iff_mem]
    change rayEval ![0, 1, 0] (conicForm ^ 1) = 0
    rw [pow_one, rayEval_hom _ conicForm_hom]
    simp [conicForm, veroneseMap, veroneseGen]

theorem etaZ_mem_of_infPoint_mem {W : Opens (ProjectiveSpectrum.top AZ)}
    (hj1 : MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ) (veroneseGen 1) ≠ 0)
    (hinf : rayPoint ![0, 1, 0] rayEval_ker_IZ0_inf hj1 ∈ W) : etaZ ∈ W := by
  refine mem_open_of_le (fun q hq => ?_) hinf
  rw [etaZ.asHomogeneousIdeal.isHomogeneous.mem_iff] at hq
  rw [(rayPoint ![0, 1, 0] rayEval_ker_IZ0_inf hj1).asHomogeneousIdeal.isHomogeneous.mem_iff]
  intro d
  obtain ⟨p, hp, hpa⟩ := Submodule.mem_map.mp (decompose AZ q d).2
  have hpa' : Ideal.Quotient.mk IZ0.toIdeal p = (decompose AZ q d : PolyRing 5 ⧸ IZ0.toIdeal) :=
    hpa
  rw [← hpa']
  have hqd : zBigraded p = 0 := show zBigradedQuot (Ideal.Quotient.mk IZ0.toIdeal p) = 0 from hpa' ▸ hq d
  rw [zBigraded_hom hp, Polynomial.monomial_eq_zero_iff] at hqd
  change rayEval ![0, 1, 0] p = 0
  rw [rayEval_hom _ hp, Polynomial.monomial_eq_zero_iff, ← zChartEval_coeff_top hp, hqd,
    Polynomial.coeff_zero]

noncomputable def zStalkHom : StalkLoc etaZ →+* KS :=
  IsLocalization.lift (M := primeComplOf etaZ)
    (g := (algebraMap (Polynomial (Polynomial ℂ)) KS).comp zBigradedQuot)
    (fun s => IsLocalization.map_units KS
      ⟨zBigradedQuot s.1, mem_nonZeroDivisors_of_ne_zero s.2⟩)

noncomputable def kToKS : K →+* KS :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial ℂ))
    (g := (algebraMap (Polynomial (Polynomial ℂ)) KS).comp Polynomial.C)
    (fun s => IsLocalization.map_units KS
      ⟨Polynomial.C s.1, mem_nonZeroDivisors_of_ne_zero
        (Polynomial.C_ne_zero.mpr (nonZeroDivisors.ne_zero s.2))⟩)

theorem kToKS_injective : Function.Injective kToKS := kToKS.injective

noncomputable def sVar : KS := algebraMap (Polynomial (Polynomial ℂ)) KS Polynomial.X

theorem sVar_ne_zero : sVar ≠ 0 := fun h =>
  Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial (Polynomial ℂ)) KS (h.trans (map_zero _).symm))

theorem zStalkHom_mk_hom {d n : ℕ} {r s : PolyRing 5}
    (hr : r.IsHomogeneous (d + n)) (hs : s.IsHomogeneous d)
    (hsn : Ideal.Quotient.mk IZ0.toIdeal s ∈ primeComplOf etaZ) :
    zStalkHom (Localization.mk (Ideal.Quotient.mk IZ0.toIdeal r) ⟨_, hsn⟩) =
      sVar ^ (2 * n) *
        kToKS (algebraMap (Polynomial ℂ) K (zChartEval false r) /
          algebraMap (Polynomial ℂ) K (zChartEval false s)) := by
  have hs_ne : zChartEval false s ≠ 0 := fun h0 => hsn (by
    change zBigraded s = 0; rw [zBigraded_hom hs, h0, Polynomial.monomial_zero_right])
  have hsK : algebraMap (Polynomial ℂ) K (zChartEval false s) ≠ 0 := fun h0 =>
    hs_ne (IsFractionRing.injective (Polynomial ℂ) K (h0.trans (map_zero _).symm))
  have hsKS : kToKS (algebraMap (Polynomial ℂ) K (zChartEval false s)) ≠ 0 := fun h0 =>
    hsK (kToKS_injective (h0.trans (map_zero _).symm))
  have hmon : ∀ (m : ℕ) (f : Polynomial ℂ),
      algebraMap (Polynomial (Polynomial ℂ)) KS (Polynomial.monomial m f) =
        kToKS (algebraMap (Polynomial ℂ) K f) * sVar ^ m := fun m f => by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    congr 1
    exact (IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial ℂ)) (S := K)
      (g := (algebraMap (Polynomial (Polynomial ℂ)) KS).comp Polynomial.C) _ f).symm
  rw [Localization.mk_eq_mk'_apply]
  refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
  change algebraMap (Polynomial (Polynomial ℂ)) KS (zBigraded r) =
    algebraMap (Polynomial (Polynomial ℂ)) KS (zBigraded s) * (sVar ^ (2 * n) * kToKS _)
  rw [zBigraded_hom hr, zBigraded_hom hs, hmon, hmon, map_div₀,
    show 2 * (d + n) = 2 * d + 2 * n by omega, pow_add]
  field_simp

theorem poly_of_no_finite_poles (f : K)
    (hfin : ∀ t : ℂ, ∃ a b : Polynomial ℂ, b.eval t ≠ 0 ∧
      f = algebraMap (Polynomial ℂ) K a / algebraMap (Polynomial ℂ) K b) :
    ∃ p : Polynomial ℂ, f = algebraMap (Polynomial ℂ) K p := by
  rcases IsLocalization.surj (nonZeroDivisors (Polynomial ℂ)) f with ⟨⟨num, ⟨den, hden_mem⟩⟩, hf⟩
  dsimp only at hf
  have hden_ne : den ≠ 0 := nonZeroDivisors.ne_zero hden_mem
  let g := EuclideanDomain.gcd num den
  obtain ⟨P, hP⟩ := EuclideanDomain.gcd_dvd_left num den
  obtain ⟨Q, hQ⟩ := EuclideanDomain.gcd_dvd_right num den
  have hg_ne : g ≠ 0 := fun h0 => hden_ne (by rw [hQ]; change g * Q = 0; rw [h0, zero_mul])
  have hQ_ne : Q ≠ 0 := fun h0 => hden_ne (by rw [hQ, h0, mul_zero])
  have hcop : IsCoprime P Q := ⟨EuclideanDomain.gcdA num den, EuclideanDomain.gcdB num den,
    mul_left_cancel₀ hg_ne (by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab num den
      calc g * (EuclideanDomain.gcdA num den * P + EuclideanDomain.gcdB num den * Q)
          = (g * P) * EuclideanDomain.gcdA num den + (g * Q) * EuclideanDomain.gcdB num den := by
            ring
        _ = g * 1 := by rw [← hP, ← hQ, ← hbez, mul_one])⟩
  have hfPQ : f * algebraMap (Polynomial ℂ) K Q = algebraMap (Polynomial ℂ) K P := by
    apply mul_left_cancel₀ (show algebraMap (Polynomial ℂ) K g ≠ 0 from fun h0 =>
      hg_ne (IsFractionRing.injective (Polynomial ℂ) K (h0.trans (map_zero _).symm)))
    calc algebraMap (Polynomial ℂ) K g * (f * algebraMap (Polynomial ℂ) K Q)
        = f * algebraMap (Polynomial ℂ) K (g * Q) := by rw [map_mul]; ring
      _ = algebraMap (Polynomial ℂ) K (g * P) := by rw [← hQ, hf, ← hP]
      _ = algebraMap (Polynomial ℂ) K g * algebraMap (Polynomial ℂ) K P := map_mul _ _ _
  have hQ_deg : Q.natDegree = 0 := by
    by_contra hpos
    obtain ⟨t, ht⟩ := Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hpos))
    have hQt : Q.eval t = 0 := ht
    obtain ⟨u, v, huv⟩ := hcop
    have hPt : P.eval t ≠ 0 := fun h0 => by
      have := congrArg (Polynomial.eval t) huv; simp [h0, hQt] at this
    obtain ⟨a, b, hbt, hfab⟩ := hfin t
    have hb_ne : b ≠ 0 := fun h0 => hbt (by simp [h0])
    have hbK : algebraMap (Polynomial ℂ) K b ≠ 0 := fun h0 =>
      hb_ne (IsFractionRing.injective (Polynomial ℂ) K (h0.trans (map_zero _).symm))
    have heq := IsFractionRing.injective (Polynomial ℂ) K
      (show algebraMap (Polynomial ℂ) K (P * b) = algebraMap (Polynomial ℂ) K (a * Q) by
        rw [map_mul, map_mul, ← hfPQ, hfab]; field_simp)
    have hevt := congrArg (Polynomial.eval t) heq
    simp only [Polynomial.eval_mul, hQt, mul_zero] at hevt
    exact hbt ((mul_eq_zero.mp hevt).resolve_left hPt)
  rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg] at hQ_ne hfPQ
  have hc_ne : Q.coeff 0 ≠ 0 := fun h0 => hQ_ne (by simp [h0])
  refine ⟨Polynomial.C (Q.coeff 0)⁻¹ * P, ?_⟩
  have hQK : algebraMap (Polynomial ℂ) K (Polynomial.C (Q.coeff 0)) ≠ 0 := fun h0 =>
    hQ_ne (IsFractionRing.injective (Polynomial ℂ) K (h0.trans (map_zero _).symm))
  apply mul_right_cancel₀ hQK
  rw [hfPQ, map_mul, mul_right_comm, ← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne,
    Polynomial.C_1, map_one, one_mul]

noncomputable abbrev V0Z : Opens (ProjectiveSpectrum.top AZ) :=
  ProjectiveSpectrum.basicOpen AZ (Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X 0))

noncomputable abbrev V1Z : Opens (ProjectiveSpectrum.top AZ) :=
  ProjectiveSpectrum.basicOpen AZ (Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X 1))

theorem etaZ_mem_V0 : etaZ ∈ V0Z := by
  change zBigraded (MvPolynomial.X 0) ≠ 0
  rw [zBigraded_hom (MvPolynomial.isHomogeneous_X ℂ 0), ne_eq, Polynomial.monomial_eq_zero_iff]
  simp [zChartEval, veroneseMap, veroneseGen, zChartVec]

theorem etaZ_mem_V1 : etaZ ∈ V1Z := by
  change zBigraded (MvPolynomial.X 1) ≠ 0
  rw [zBigraded_hom (MvPolynomial.isHomogeneous_X ℂ 1), ne_eq, Polynomial.monomial_eq_zero_iff]
  simp [zChartEval, veroneseMap, veroneseGen, zChartVec, Polynomial.X_ne_zero]

theorem zChartEval_false_eval (t : ℂ) (p : PolyRing 5) :
    (zChartEval false p).eval t = MvPolynomial.eval ![1, t ^ 2, t] (veroneseMap p) :=
  DFunLike.congr_fun
    (MvPolynomial.ringHom_ext (fun z => by simp [Polynomial.algebraMap_eq])
      (fun k => by fin_cases k <;> simp [zChartVec]) :
      (Polynomial.evalRingHom t).comp (MvPolynomial.aeval (R := ℂ) (zChartVec false)).toRingHom =
        MvPolynomial.eval ![1, t ^ 2, t])
    (veroneseMap p)

theorem veroneseGen0_ray_ne (t : ℂ) :
    MvPolynomial.eval (![1, t ^ 2, t] : Fin 3 → ℂ) (veroneseGen 0) ≠ 0 := by
  simp [veroneseGen]

noncomputable def ptRayZ (t : ℂ) : ProjectiveSpectrum AZ :=
  rayPoint ![1, t ^ 2, t] (rayEval_ker_IZ0 t) (veroneseGen0_ray_ne t)

theorem ptRayZ_mem_V0Z (t : ℂ) : ptRayZ t ∈ V0Z :=
  (mem_basicOpen_rayPoint (J := IZ0) _ _ (veroneseGen0_ray_ne t)
    (MvPolynomial.isHomogeneous_X ℂ 0)).mpr (by simp [veroneseMap, veroneseGen])

theorem ptRayZ_etaZ_mem (t : ℂ) {W : Opens (ProjectiveSpectrum.top AZ)} (h : ptRayZ t ∈ W) :
    etaZ ∈ W :=
  etaZ_mem_of_rayPoint_mem t (veroneseGen0_ray_ne t) h

theorem ptRayZ_eval_ne {t : ℂ} {d : ℕ} {pq : PolyRing 5} (hpq : pq.IsHomogeneous d)
    {q : PolyRing 5 ⧸ IZ0.toIdeal} (hpq_eq : Ideal.Quotient.mk IZ0.toIdeal pq = q)
    (hq : q ∈ primeComplOf (ptRayZ t)) : (zChartEval false pq).eval t ≠ 0 := by
  rw [zChartEval_false_eval]
  have hm : Ideal.Quotient.mk IZ0.toIdeal pq ∈ primeComplOf (ptRayZ t) := hpq_eq.symm ▸ hq
  exact (mem_basicOpen_rayPoint (J := IZ0) _ _ (veroneseGen0_ray_ne t) hpq).mp hm

theorem veroneseGen1_inf_ne :
    MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ) (veroneseGen 1) ≠ 0 := by
  simp [veroneseGen]

noncomputable def ptInfZ : ProjectiveSpectrum AZ :=
  rayPoint ![0, 1, 0] rayEval_ker_IZ0_inf veroneseGen1_inf_ne

theorem ptInfZ_mem_V1Z : ptInfZ ∈ V1Z :=
  (mem_basicOpen_rayPoint (J := IZ0) _ _ veroneseGen1_inf_ne
    (MvPolynomial.isHomogeneous_X ℂ 1)).mpr (by simp [veroneseMap, veroneseGen])

theorem ptInfZ_etaZ_mem {W : Opens (ProjectiveSpectrum.top AZ)} (h : ptInfZ ∈ W) :
    etaZ ∈ W :=
  etaZ_mem_of_infPoint_mem veroneseGen1_inf_ne h

theorem ptInfZ_deg_eq {d : ℕ} {pq : PolyRing 5} (hpq : pq.IsHomogeneous d)
    {q : PolyRing 5 ⧸ IZ0.toIdeal} (hpq_eq : Ideal.Quotient.mk IZ0.toIdeal pq = q)
    (hq : q ∈ primeComplOf ptInfZ) : (zChartEval false pq).natDegree = 4 * d := by
  have hm : Ideal.Quotient.mk IZ0.toIdeal pq ∈ primeComplOf ptInfZ := hpq_eq.symm ▸ hq
  exact zChartEval_natDegree_eq_of_inf hpq
    ((mem_basicOpen_rayPoint (J := IZ0) _ _ veroneseGen1_inf_ne hpq).mp hm)

theorem zStalkHom_rep {d n : ℕ}
    (r : AZ (d + n)) (q : AZ d) (hqx : q.1 ∈ primeComplOf etaZ)
    {pr pq : PolyRing 5} (hpr : pr.IsHomogeneous (d + n)) (hpq : pq.IsHomogeneous d)
    (hpr_eq : Ideal.Quotient.mk IZ0.toIdeal pr = r.1)
    (hpq_eq : Ideal.Quotient.mk IZ0.toIdeal pq = q.1) :
    zStalkHom (Localization.mk r.1 ⟨q.1, hqx⟩) =
      sVar ^ (2 * n) * kToKS (algebraMap (Polynomial ℂ) K (zChartEval false pr) /
        algebraMap (Polynomial ℂ) K (zChartEval false pq)) := by
  have hq' : Ideal.Quotient.mk IZ0.toIdeal pq ∈ primeComplOf etaZ :=
    mem_primeComplOf_of_eq hpq_eq hqx
  have hmk : (Localization.mk r.1 ⟨q.1, hqx⟩ : StalkLoc etaZ) =
      Localization.mk (Ideal.Quotient.mk IZ0.toIdeal pr) ⟨_, hq'⟩ :=
    loc_mk_congr hpr_eq.symm hpq_eq.symm
  exact (congrArg zStalkHom hmk).trans (zStalkHom_mk_hom hpr hpq hq')

theorem twistSec_zStalk_at {n : ℕ} {U : Opens (ProjectiveSpectrum.top AZ)}
    (s : twistAddSubgroup AZ n U) (hηU : etaZ ∈ U) (x : U) :
    ∃ (d : ℕ) (pr pq : PolyRing 5) (_ : pr.IsHomogeneous (d + n)) (_ : pq.IsHomogeneous d)
      (W : Opens (ProjectiveSpectrum.top AZ)) (_ : x.1 ∈ W)
      (q : AZ d) (_ : Ideal.Quotient.mk IZ0.toIdeal pq = q.1)
      (_ : q.1 ∈ primeComplOf x.1),
      (etaZ ∈ W → zStalkHom (s.1 ⟨etaZ, hηU⟩) =
        sVar ^ (2 * n) * kToKS (algebraMap (Polynomial ℂ) K (zChartEval false pr) /
          algebraMap (Polynomial ℂ) K (zChartEval false pq))) := by
  obtain ⟨W, hxW, _, d, r, q, hq, heq⟩ := isTwistSec s x
  obtain ⟨pr, hpr, hpr_eq⟩ := quotGrading_exists r
  obtain ⟨pq, hpq, hpq_eq⟩ := quotGrading_exists q
  exact ⟨d, pr, pq, hpr, hpq, W, hxW, q, hpq_eq, hq ⟨x.1, hxW⟩, fun hηW =>
    (congrArg zStalkHom (heq ⟨etaZ, hηW⟩)).trans
      (zStalkHom_rep r q (hq ⟨etaZ, hηW⟩) hpr hpq hpr_eq hpq_eq)⟩

theorem section_V0Z_poly_aux (n : ℕ) (s : twistAddSubgroup AZ n V0Z) :
    ∃ p : Polynomial ℂ,
      zStalkHom (s.1 ⟨etaZ, etaZ_mem_V0⟩) =
        sVar ^ (2 * n) * kToKS (algebraMap (Polynomial ℂ) K p) := by
  obtain ⟨_, pr₀, pq₀, _, _, _, hηW₀, _, _, _, hrep₀⟩ :=
    twistSec_zStalk_at s etaZ_mem_V0 ⟨etaZ, etaZ_mem_V0⟩
  let f : K := algebraMap (Polynomial ℂ) K (zChartEval false pr₀) /
    algebraMap (Polynomial ℂ) K (zChartEval false pq₀)
  have hf_eq : zStalkHom (s.1 ⟨etaZ, etaZ_mem_V0⟩) = sVar ^ (2 * n) * kToKS f := hrep₀ hηW₀
  have hfin : ∀ t : ℂ, ∃ a b : Polynomial ℂ, b.eval t ≠ 0 ∧
      f = algebraMap (Polynomial ℂ) K a / algebraMap (Polynomial ℂ) K b := fun t => by
    obtain ⟨_, pr, pq, _, hpq, W, hptW, _, hpq_eq, hqx, hrep⟩ :=
      twistSec_zStalk_at s etaZ_mem_V0 ⟨ptRayZ t, ptRayZ_mem_V0Z t⟩
    exact ⟨zChartEval false pr, zChartEval false pq, ptRayZ_eval_ne hpq hpq_eq hqx,
      kToKS_injective (mul_left_cancel₀ (pow_ne_zero (2 * n) sVar_ne_zero)
        (hf_eq.symm.trans (hrep (ptRayZ_etaZ_mem t hptW))))⟩
  obtain ⟨p, hp⟩ := poly_of_no_finite_poles f hfin
  exact ⟨p, hf_eq.trans (congrArg (fun u => sVar ^ (2 * n) * kToKS u) hp)⟩

theorem section_V0Z_poly_unique (n : ℕ) {w : KS} {p₁ p₂ : Polynomial ℂ}
    (h₁ : w = sVar ^ (2 * n) * kToKS (algebraMap (Polynomial ℂ) K p₁))
    (h₂ : w = sVar ^ (2 * n) * kToKS (algebraMap (Polynomial ℂ) K p₂)) : p₁ = p₂ :=
  IsFractionRing.injective (Polynomial ℂ) K (kToKS_injective
    (mul_left_cancel₀ (pow_ne_zero (2 * n) sVar_ne_zero) (h₁.symm.trans h₂)))

theorem section_V0Z_poly (n : ℕ) (s : twistAddSubgroup AZ n V0Z) :
    ∃! p : Polynomial ℂ,
      zStalkHom (s.1 ⟨etaZ, etaZ_mem_V0⟩) =
        sVar ^ (2 * n) * kToKS (algebraMap (Polynomial ℂ) K p) := by
  obtain ⟨p, hp⟩ := section_V0Z_poly_aux n s
  exact ⟨p, hp, fun _ hp' => section_V0Z_poly_unique n hp' hp⟩

noncomputable def twistSmul {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] {n : ℕ} {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (c : (Proj 𝒜).ringCatSheaf.obj.obj (op U)) (f : twistAddSubgroup 𝒜 n U) :
    twistAddSubgroup 𝒜 n U :=
  letI : Module ((Proj 𝒜).ringCatSheaf.obj.obj (op U)) (twistAddSubgroup 𝒜 n U) :=
    twistSectionModuleInst 𝒜 n (op U)
  c • f

noncomputable def twistPiSmul {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] {r : ℕ} {d : Fin r → ℕ} {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (c : (Proj 𝒜).ringCatSheaf.obj.obj (op U)) (s : ∀ k : Fin r, twistAddSubgroup 𝒜 (d k) U) :
    ∀ k : Fin r, twistAddSubgroup 𝒜 (d k) U :=
  fun k => twistSmul c (s k)

theorem twistSmul_val {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] {n : ℕ} {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (c : (Proj 𝒜).ringCatSheaf.obj.obj (op U)) (f : twistAddSubgroup 𝒜 n U) (x : U) :
    (twistSmul c f).1 x = (c.1 x).val * f.1 x := rfl

theorem twistHomApply_smul {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] {E F : TwistBundleSpec}
    (φ : twistSum 𝒜 E.1 E.2 ⟶ twistSum 𝒜 F.1 F.2) (U : Opens (ProjectiveSpectrum.top 𝒜))
    (c : (Proj 𝒜).ringCatSheaf.obj.obj (op U))
    (s : ∀ k : Fin E.1, twistAddSubgroup 𝒜 (E.2 k) U) :
    twistHomApply φ U (twistPiSmul c s) = twistPiSmul c (twistHomApply φ U s) :=
  (φ.val.app (op U)).hom.map_smul c s

noncomputable abbrev basicOpenVar (J : HomogeneousIdeal (polyGrading 5)) (j : Fin 6) :
    Opens (ProjectiveSpectrum.top (quotGrading J)) :=
  ProjectiveSpectrum.basicOpen (quotGrading J) (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))

noncomputable def basisTwistSec {J : HomogeneousIdeal (polyGrading 5)} (j : Fin 6) (n : ℕ) :
    twistAddSubgroup (quotGrading J) n (basicOpenVar J j) :=
  ⟨fun x => Localization.mk (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j ^ n))
      ⟨1, (primeComplOf x.1).one_mem⟩,
    fun x => ⟨_, x.2, le_rfl, 0,
      ⟨Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j ^ n),
        by simpa using quot_mk_hom ((MvPolynomial.isHomogeneous_X ℂ j).pow n)⟩,
      ⟨1, SetLike.GradedOne.one_mem⟩,
      fun y => (primeComplOf y.1).one_mem, fun _ => rfl⟩⟩

noncomputable def ratioRegSec (J : HomogeneousIdeal (polyGrading 5)) (n : ℕ) :
    (Proj (quotGrading J)).ringCatSheaf.obj.obj
      (op (ProjectiveSpectrum.basicOpen (quotGrading J)
        (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)))) :=
  ⟨fun x => HomogeneousLocalization.mk
      ⟨n, ⟨Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1 ^ n),
          by simpa using quot_mk_hom ((MvPolynomial.isHomogeneous_X ℂ 1).pow n)⟩,
        ⟨Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0 ^ n),
          by simpa using quot_mk_hom ((MvPolynomial.isHomogeneous_X ℂ 0).pow n)⟩,
        by
          have hx : (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)) ^ n ∈ primeComplOf x.1 :=
            (primeComplOf x.1).pow_mem x.2 n
          rwa [← map_pow] at hx⟩,
    fun x => ⟨_, x.2, 𝟙 _, n,
      ⟨Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1 ^ n),
        by simpa using quot_mk_hom ((MvPolynomial.isHomogeneous_X ℂ 1).pow n)⟩,
      ⟨Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0 ^ n),
        by simpa using quot_mk_hom ((MvPolynomial.isHomogeneous_X ℂ 0).pow n)⟩,
      fun y => by
        have hy : (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)) ^ n ∈ primeComplOf y.1 :=
          (primeComplOf y.1).pow_mem y.2 n
        rwa [← map_pow] at hy, fun _ => rfl⟩⟩

theorem ratioRegSec_val (J : HomogeneousIdeal (polyGrading 5)) (n : ℕ)
    (x : basicOpenVar J 0) :
    ((ratioRegSec J n).1 x).val =
      Localization.mk (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1 ^ n))
        ⟨Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0 ^ n), by
          have hx := (primeComplOf x.1).pow_mem x.2 n
          rwa [← map_pow] at hx⟩ := rfl

theorem loc_mk_mul_inv {R : Type} [CommRing R] {S : Submonoid R}
    {a b : R} (ha : a ∈ S) (hb : b ∈ S) :
    Localization.mk a (⟨b, hb⟩ : S) * Localization.mk b (⟨a, ha⟩ : S) = 1 := by
  rw [Localization.mk_mul, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul,
    one_mul, Submonoid.coe_mul, mul_comm]

theorem loc_mk_inv_mul_one {R : Type} [CommRing R] {S : Submonoid R}
    {a b : R} (ha : a ∈ S) :
    Localization.mk b (⟨a, ha⟩ : S) * Localization.mk a (⟨1, S.one_mem⟩ : S) =
      Localization.mk b (⟨1, S.one_mem⟩ : S) := by
  rw [Localization.mk_mul]
  exact loc_mk_eq (by simp [mul_comm])

theorem ratioRegSec_cancel (J : HomogeneousIdeal (polyGrading 5)) (n : ℕ)
    (x : ProjectiveSpectrum (quotGrading J))
    (hx0 : x ∈ basicOpenVar J 0)
    (h1m : Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1 ^ n) ∈ primeComplOf x) :
    Localization.mk (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0 ^ n)) ⟨_, h1m⟩ *
      ((ratioRegSec J n).1 ⟨x, hx0⟩).val = 1 := by
  exact loc_mk_mul_inv _ h1m

theorem ratioRegSec_mul_X0 (J : HomogeneousIdeal (polyGrading 5)) (n : ℕ)
    (x : basicOpenVar J 0) :
    ((ratioRegSec J n).1 x).val *
        Localization.mk (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0 ^ n))
          ⟨1, (primeComplOf x.1).one_mem⟩ =
      Localization.mk (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1 ^ n))
        ⟨1, (primeComplOf x.1).one_mem⟩ := by
  exact loc_mk_inv_mul_one _

theorem twistHomApply_res {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] {E F : TwistBundleSpec}
    (φ : twistSum 𝒜 E.1 E.2 ⟶ twistSum 𝒜 F.1 F.2)
    {U V : Opens (ProjectiveSpectrum.top 𝒜)} (hVU : V ≤ U)
    (s : ∀ k : Fin E.1, twistAddSubgroup 𝒜 (E.2 k) U) (l : Fin F.1) (x : V) :
    (twistHomApply φ V (fun k => restrictTwistSection 𝒜 (E.2 k) hVU (s k)) l).1 x =
      (twistHomApply φ U s l).1 ⟨x.1, hVU x.2⟩ :=
  congrArg (fun g => (g.hom s l).1 x) (φ.val.naturality (homOfLE hVU).op)

noncomputable def entryPolyZ {E F : TwistBundleSpec}
    (φ : twistSum AZ E.1 E.2 ⟶ twistSum AZ F.1 F.2) (k : Fin E.1) (l : Fin F.1) :
    Polynomial ℂ :=
  (section_V0Z_poly (F.2 l)
    (twistHomApply φ V0Z (fun k' => if h : k' = k then h ▸ basisTwistSec 0 (E.2 k) else 0) l)).choose

theorem entryPolyZ_spec {E F : TwistBundleSpec}
    (φ : twistSum AZ E.1 E.2 ⟶ twistSum AZ F.1 F.2) (k : Fin E.1) (l : Fin F.1) :
    zStalkHom ((twistHomApply φ V0Z
      (fun k' => if h : k' = k then h ▸ basisTwistSec 0 (E.2 k) else 0) l).1
      ⟨etaZ, etaZ_mem_V0⟩) =
    sVar ^ (2 * F.2 l) * kToKS (algebraMap (Polynomial ℂ) K (entryPolyZ φ k l)) :=
  (section_V0Z_poly (F.2 l) _).choose_spec.1

theorem ratioRegSec_zStalkHom (n : ℕ) :
    zStalkHom (((ratioRegSec IZ0 n).1 ⟨etaZ, etaZ_mem_V0⟩).val) =
      kToKS (algebraMap (Polynomial ℂ) K (Polynomial.X ^ (4 * n))) := by
  have h1h : (MvPolynomial.X 1 ^ n : PolyRing 5).IsHomogeneous (n + 0) := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 6)).pow n
  have h0h : (MvPolynomial.X 0 ^ n : PolyRing 5).IsHomogeneous n := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 6)).pow n
  have h0m : Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X 0 ^ n) ∈ primeComplOf etaZ := by
    have hx := (primeComplOf etaZ).pow_mem etaZ_mem_V0 n
    rwa [← map_pow] at hx
  exact (zStalkHom_mk_hom (d := n) (n := 0) h1h h0h h0m).trans (by
    simp only [Nat.mul_zero, pow_zero, one_mul, zChartEval, AlgHom.comp_apply, map_pow,
      veroneseMap, MvPolynomial.aeval_X, veroneseGen, zChartVec, Bool.false_eq_true, ↓reduceIte,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, ← pow_mul, map_one, div_one])

theorem poly_deg_from_stalk {a b d : ℕ} {P pr pq : Polynomial ℂ}
    (hq_deg : pq.natDegree = 4 * d) (hr_deg : pr.natDegree ≤ 4 * (d + b)) (hq_ne : pq ≠ 0)
    (hstalk : sVar ^ (2 * b) * kToKS (algebraMap (Polynomial ℂ) K pr /
        algebraMap (Polynomial ℂ) K pq) =
      kToKS (algebraMap (Polynomial ℂ) K (Polynomial.X ^ (4 * a))) *
        (sVar ^ (2 * b) * kToKS (algebraMap (Polynomial ℂ) K P))) :
    (b < a → P = 0) ∧ (a ≤ b → P.natDegree ≤ 4 * (b - a)) := by
  have hK : algebraMap (Polynomial ℂ) K pr / algebraMap (Polynomial ℂ) K pq =
      algebraMap (Polynomial ℂ) K (Polynomial.X ^ (4 * a) * P) :=
    kToKS_injective (mul_left_cancel₀ (pow_ne_zero (2 * b) sVar_ne_zero)
      (by rw [map_mul, map_mul]; linear_combination hstalk))
  have hqK : algebraMap (Polynomial ℂ) K pq ≠ 0 := fun h0 =>
    hq_ne (IsFractionRing.injective (Polynomial ℂ) K (h0.trans (map_zero _).symm))
  have hpoly : pr = Polynomial.X ^ (4 * a) * P * pq :=
    IsFractionRing.injective (Polynomial ℂ) K (by rw [map_mul, ← hK, div_mul_cancel₀ _ hqK])
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · by_contra hP
    have hd := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hP) hq_ne,
      Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hP,
      Polynomial.natDegree_X_pow, hq_deg] at hd
    omega
  · by_cases hP : P = 0
    · simp [hP]
    · have hd := congrArg Polynomial.natDegree hpoly
      rw [Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hP) hq_ne,
        Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hP,
        Polynomial.natDegree_X_pow, hq_deg] at hd
      omega

theorem singleTwist_eq {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] {E : TwistBundleSpec}
    {U₀ U₁ : Opens (ProjectiveSpectrum.top 𝒜)}
    (c : (Proj 𝒜).ringCatSheaf.obj.obj (op U₀))
    (k : Fin E.1) (b₀ : twistAddSubgroup 𝒜 (E.2 k) U₀) (b₁ : twistAddSubgroup 𝒜 (E.2 k) U₁)
    (hb : ∀ x : (U₀ ⊓ U₁ : Opens (ProjectiveSpectrum.top 𝒜)),
      b₁.1 ⟨x.1, x.2.2⟩ = (c.1 ⟨x.1, x.2.1⟩).val * b₀.1 ⟨x.1, x.2.1⟩)
    (k' : Fin E.1) (x : (U₀ ⊓ U₁ : Opens (ProjectiveSpectrum.top 𝒜))) :
    ((if h : k' = k then h ▸ b₁ else 0 : twistAddSubgroup 𝒜 (E.2 k') U₁)).1 ⟨x.1, x.2.2⟩ =
      (c.1 ⟨x.1, x.2.1⟩).val *
        ((if h : k' = k then h ▸ b₀ else 0 : twistAddSubgroup 𝒜 (E.2 k') U₀)).1 ⟨x.1, x.2.1⟩ := by
  by_cases hk : k' = k
  · subst hk; rw [dif_pos rfl, dif_pos rfl]; exact hb x
  · rw [dif_neg hk, dif_neg hk]; exact (mul_zero _).symm

theorem twistHomApply_transition {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] {E F : TwistBundleSpec}
    (φ : twistSum 𝒜 E.1 E.2 ⟶ twistSum 𝒜 F.1 F.2)
    {U₀ U₁ : Opens (ProjectiveSpectrum.top 𝒜)}
    (c : (Proj 𝒜).ringCatSheaf.obj.obj (op U₀))
    (e₀ : ∀ k : Fin E.1, twistAddSubgroup 𝒜 (E.2 k) U₀)
    (e₁ : ∀ k : Fin E.1, twistAddSubgroup 𝒜 (E.2 k) U₁)
    (he : ∀ (k : Fin E.1) (x : (U₀ ⊓ U₁ : Opens (ProjectiveSpectrum.top 𝒜))),
      (e₁ k).1 ⟨x.1, x.2.2⟩ = (c.1 ⟨x.1, x.2.1⟩).val * (e₀ k).1 ⟨x.1, x.2.1⟩)
    (l : Fin F.1) {η : ProjectiveSpectrum 𝒜} (hη₀ : η ∈ U₀) (hη₁ : η ∈ U₁) :
    (twistHomApply φ U₁ e₁ l).1 ⟨η, hη₁⟩ =
      (c.1 ⟨η, hη₀⟩).val * (twistHomApply φ U₀ e₀ l).1 ⟨η, hη₀⟩ := by
  let U₀₁ : Opens (ProjectiveSpectrum.top 𝒜) := U₀ ⊓ U₁
  let c₀₁ : (Proj 𝒜).ringCatSheaf.obj.obj (op U₀₁) :=
    ((Proj 𝒜).ringCatSheaf.obj.map (homOfLE (inf_le_left : U₀₁ ≤ U₀)).op).hom c
  have hη : η ∈ U₀₁ := ⟨hη₀, hη₁⟩
  have he' : (fun k => restrictTwistSection 𝒜 (E.2 k) (inf_le_right : U₀₁ ≤ U₁) (e₁ k)) =
      twistPiSmul c₀₁
        (fun k => restrictTwistSection 𝒜 (E.2 k) (inf_le_left : U₀₁ ≤ U₀) (e₀ k)) :=
    funext fun k => Subtype.ext (funext fun x => he k x)
  have h1 := (twistHomApply_res φ (inf_le_right : U₀₁ ≤ U₁) e₁ l ⟨η, hη⟩).symm
  have h2 : twistHomApply φ U₀₁
      (fun k => restrictTwistSection 𝒜 (E.2 k) (inf_le_right : U₀₁ ≤ U₁) (e₁ k)) =
    twistPiSmul c₀₁ (twistHomApply φ U₀₁
      (fun k => restrictTwistSection 𝒜 (E.2 k) (inf_le_left : U₀₁ ≤ U₀) (e₀ k))) := by
    rw [he']; exact twistHomApply_smul φ U₀₁ c₀₁ _
  have h3 := twistHomApply_res φ (inf_le_left : U₀₁ ≤ U₀) e₀ l ⟨η, hη⟩
  exact h1.trans ((congrArg (fun u => (u l).1 ⟨η, hη⟩) h2).trans
    (congrArg ((c.1 ⟨η, hη₀⟩).val * ·) h3))

theorem z_inf_deg_bound {a b : ℕ} {P : Polynomial ℂ} (t₁ : twistAddSubgroup AZ b V1Z)
    {w₀ : StalkLoc etaZ}
    (hlin : t₁.1 ⟨etaZ, etaZ_mem_V1⟩ = ((ratioRegSec IZ0 a).1 ⟨etaZ, etaZ_mem_V0⟩).val * w₀)
    (hw₀ : zStalkHom w₀ = sVar ^ (2 * b) * kToKS (algebraMap (Polynomial ℂ) K P)) :
    (b < a → P = 0) ∧ (a ≤ b → P.natDegree ≤ 4 * (b - a)) := by
  obtain ⟨d, pr, pq, hpr, hpq, W, hinfW, _, hpq_eq, hqx, hrep⟩ :=
    twistSec_zStalk_at t₁ etaZ_mem_V1 ⟨ptInfZ, ptInfZ_mem_V1Z⟩
  have hq_ne : zChartEval false pq ≠ 0 := fun h0 => by
    have hm : Ideal.Quotient.mk IZ0.toIdeal pq ∈ primeComplOf ptInfZ := hpq_eq.symm ▸ hqx
    have hne := (mem_basicOpen_rayPoint (J := IZ0) _ _ veroneseGen1_inf_ne hpq).mp hm
    rw [← zChartEval_coeff_top hpq, h0, Polynomial.coeff_zero] at hne
    exact hne rfl
  have hstalk : sVar ^ (2 * b) * kToKS (algebraMap (Polynomial ℂ) K (zChartEval false pr) /
        algebraMap (Polynomial ℂ) K (zChartEval false pq)) =
      kToKS (algebraMap (Polynomial ℂ) K (Polynomial.X ^ (4 * a))) *
        (sVar ^ (2 * b) * kToKS (algebraMap (Polynomial ℂ) K P)) :=
    (hrep (ptInfZ_etaZ_mem hinfW)).symm.trans ((congrArg zStalkHom hlin).trans
      ((RingHom.map_mul zStalkHom _ _).trans
        (congrArg₂ (· * ·) (ratioRegSec_zStalkHom a) hw₀)))
  exact poly_deg_from_stalk (ptInfZ_deg_eq hpq hpq_eq hqx) (zChartEval_natDegree_le hpr)
    hq_ne hstalk

theorem entryPolyZ_deg {E F : TwistBundleSpec}
    (φ : twistSum AZ E.1 E.2 ⟶ twistSum AZ F.1 F.2) (k : Fin E.1) (l : Fin F.1) :
    (F.2 l < E.2 k → entryPolyZ φ k l = 0) ∧
    (E.2 k ≤ F.2 l → (entryPolyZ φ k l).natDegree ≤ 4 * (F.2 l - E.2 k)) :=
  let e0 : ∀ k' : Fin E.1, twistAddSubgroup AZ (E.2 k') V0Z :=
    fun k' => if h : k' = k then h ▸ basisTwistSec (J := IZ0) 0 (E.2 k) else 0
  let e1 : ∀ k' : Fin E.1, twistAddSubgroup AZ (E.2 k') V1Z :=
    fun k' => if h : k' = k then h ▸ basisTwistSec (J := IZ0) 1 (E.2 k) else 0
  z_inf_deg_bound (twistHomApply φ V1Z e1 l)
    (@twistHomApply_transition (PolyRing 5 ⧸ IZ0.toIdeal) _ _ AZ _ E F φ V0Z V1Z
      (ratioRegSec IZ0 (E.2 k)) e0 e1
      (@singleTwist_eq (PolyRing 5 ⧸ IZ0.toIdeal) _ _ AZ _ E V0Z V1Z
        (ratioRegSec IZ0 (E.2 k)) k (basisTwistSec (J := IZ0) 0 (E.2 k))
        (basisTwistSec (J := IZ0) 1 (E.2 k))
        fun x => (ratioRegSec_mul_X0 IZ0 (E.2 k) ⟨x.1, x.2.1⟩).symm)
      l etaZ etaZ_mem_V0 etaZ_mem_V1)
    (entryPolyZ_spec φ k l)

theorem entryPolyZ_id (E : TwistBundleSpec) (k l : Fin E.1) :
    entryPolyZ (𝟙 (twistSum AZ E.1 E.2)) k l = if l = k then 1 else 0 := by
  apply section_V0Z_poly_unique (E.2 l) (entryPolyZ_spec _ k l)
  by_cases hlk : l = k
  · subst hlk; simp only [↓reduceIte, map_one, mul_one]
    have hid : (twistHomApply (𝟙 (twistSum AZ E.1 E.2)) V0Z
        (fun k' => if h : k' = l then h ▸ basisTwistSec 0 (E.2 l) else 0) l).1 ⟨etaZ, etaZ_mem_V0⟩ =
        Localization.mk (Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X 0 ^ E.2 l))
          ⟨Ideal.Quotient.mk IZ0.toIdeal 1, (primeComplOf etaZ).one_mem⟩ := by
      change ((if h : l = l then h ▸ basisTwistSec 0 (E.2 l) else 0 :
        twistAddSubgroup AZ (E.2 l) V0Z)).1 ⟨etaZ, etaZ_mem_V0⟩ = _
      rw [dif_pos rfl]; rfl
    rw [hid]
    have h0h : (MvPolynomial.X 0 ^ E.2 l : PolyRing 5).IsHomogeneous (0 + E.2 l) := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 6)).pow (E.2 l)
    rw [zStalkHom_mk_hom (d := 0) (n := E.2 l) h0h (MvPolynomial.isHomogeneous_one (Fin 6) ℂ)
      (primeComplOf etaZ).one_mem]
    simp [zChartEval, veroneseMap, veroneseGen, zChartVec]
  · simp only [if_neg hlk, map_zero, mul_zero]
    have h0 : (twistHomApply (𝟙 (twistSum AZ E.1 E.2)) V0Z
        (fun k' => if h : k' = k then h ▸ basisTwistSec 0 (E.2 k) else 0) l).1
        ⟨etaZ, etaZ_mem_V0⟩ = 0 := by
      change ((if h : l = k then h ▸ basisTwistSec 0 (E.2 k) else 0 :
        twistAddSubgroup AZ (E.2 l) V0Z)).1 ⟨etaZ, etaZ_mem_V0⟩ = 0
      rw [dif_neg hlk]; rfl
    rw [h0, map_zero]

theorem twistDivByLinear {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] (y0 : A) (hy0_1 : y0 ∈ 𝒜 1)
    (n : ℕ) (t : twistAddSubgroup 𝒜 n (ProjectiveSpectrum.basicOpen 𝒜 y0)) :
    ∃ c : (Proj 𝒜).ringCatSheaf.obj.obj (op (ProjectiveSpectrum.basicOpen 𝒜 y0)),
      ∀ x : ProjectiveSpectrum.basicOpen 𝒜 y0,
        t.1 x = (c.1 x).val * Localization.mk (y0 ^ n) ⟨1, (primeComplOf x.1).one_mem⟩ := by
  let U0 : Opens (ProjectiveSpectrum.top 𝒜) := ProjectiveSpectrum.basicOpen 𝒜 y0
  have hy0 : ∀ m : ℕ, y0 ^ m ∈ 𝒜 m := fun m => by
    simpa using SetLike.pow_mem_graded m hy0_1
  have hloc : ∀ x : U0,
      ∃ cx : HomogeneousLocalization 𝒜 (primeComplOf x.1),
        cx.val * Localization.mk (y0 ^ n) ⟨1, (primeComplOf x.1).one_mem⟩ = t.1 x := fun x => by
    obtain ⟨V, hxV, _, d, r, q, hq, heq⟩ := isTwistSec t x
    refine ⟨HomogeneousLocalization.mk ⟨d + n, r,
      ⟨q.1 * y0 ^ n, SetLike.GradedMul.mul_mem q.2 (hy0 n)⟩,
      (primeComplOf x.1).mul_mem (hq ⟨x.1, hxV⟩) ((primeComplOf x.1).pow_mem x.2 n)⟩, ?_⟩
    rw [heq ⟨x.1, hxV⟩, HomogeneousLocalization.val_mk, Localization.mk_mul]
    exact loc_mk_eq (by simp; ring)
  let cFun : ∀ x : U0, HomogeneousLocalization 𝒜 (primeComplOf x.1) := fun x => (hloc x).choose
  have hc_uniq : ∀ (x : U0) (a b : HomogeneousLocalization 𝒜 (primeComplOf x.1)),
      a.val * Localization.mk (y0 ^ n) ⟨1, (primeComplOf x.1).one_mem⟩ =
        b.val * Localization.mk (y0 ^ n) ⟨1, (primeComplOf x.1).one_mem⟩ → a = b := by
    intro x a b hab
    apply HomogeneousLocalization.val_injective
    have hunit : IsUnit (Localization.mk (y0 ^ n) ⟨1, (primeComplOf x.1).one_mem⟩ :
        StalkLoc x.1) := isUnit_iff_exists_inv.mpr
      ⟨Localization.mk 1 ⟨y0 ^ n, (primeComplOf x.1).pow_mem x.2 n⟩, by
        rw [Localization.mk_mul, ← Localization.mk_one]
        exact loc_mk_eq (by simp)⟩
    exact hunit.mul_right_cancel hab
  refine ⟨⟨cFun, fun x => ?_⟩, fun x => ((hloc x).choose_spec).symm⟩
  obtain ⟨V, hxV, _, d, r, q, hq, heq⟩ := isTwistSec t x
  refine ⟨V ⊓ U0, ⟨hxV, x.2⟩, homOfLE inf_le_right, d + n, r,
    ⟨q.1 * y0 ^ n, SetLike.GradedMul.mul_mem q.2 (hy0 n)⟩,
    fun y => (primeComplOf y.1).mul_mem (hq ⟨y.1, y.2.1⟩) ((primeComplOf y.1).pow_mem y.2.2 n),
    fun y => hc_uniq ⟨y.1, y.2.2⟩ _ _ ?_⟩
  rw [(hloc ⟨y.1, y.2.2⟩).choose_spec, heq ⟨y.1, y.2.1⟩, HomogeneousLocalization.val_mk,
    Localization.mk_mul]
  exact loc_mk_eq (by simp; ring)

theorem twistSum_decompose_V0 {J : HomogeneousIdeal (polyGrading 5)} (E : TwistBundleSpec)
    (s : ∀ k : Fin E.1, twistAddSubgroup (quotGrading J) (E.2 k) (basicOpenVar J 0)) :
    ∃ c : Fin E.1 → (Proj (quotGrading J)).ringCatSheaf.obj.obj (op (basicOpenVar J 0)),
      s = ∑ k : Fin E.1, twistPiSmul (c k) (fun k' : Fin E.1 =>
        (if h : k' = k then h ▸ basisTwistSec (J := J) 0 (E.2 k) else 0 :
          twistAddSubgroup (quotGrading J) (E.2 k') (basicOpenVar J 0))) := by
  have hy0_1 : Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0) ∈ quotGrading J 1 :=
    quot_mk_hom (MvPolynomial.isHomogeneous_X ℂ 0)
  have hdiv : ∀ (n : ℕ) (t : twistAddSubgroup (quotGrading J) n (basicOpenVar J 0)),
      ∃ c : (Proj (quotGrading J)).ringCatSheaf.obj.obj (op (basicOpenVar J 0)),
        t = twistSmul c (basisTwistSec (J := J) 0 n) := fun n t => by
    obtain ⟨c, hc⟩ := twistDivByLinear (𝒜 := quotGrading J)
      (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)) hy0_1 n t
    have hpow : (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)) ^ n =
        Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0 ^ n) :=
      (RingHom.map_pow (Ideal.Quotient.mk J.toIdeal) (MvPolynomial.X 0) n).symm
    refine ⟨c, Subtype.ext (funext fun x => (hc x).trans ?_)⟩
    exact congrArg ((c.1 x).val * ·) (loc_mk_congr hpow rfl)
  refine ⟨fun k => (hdiv (E.2 k) (s k)).choose, funext fun k' => ?_⟩
  rw [Finset.sum_apply, Finset.sum_eq_single k'
    (fun k _ hne => by
      simp only [twistPiSmul, dif_neg (Ne.symm hne)]
      exact Subtype.ext (funext fun x => mul_zero _))
    (fun h => absurd (Finset.mem_univ k') h)]
  simp only [twistPiSmul, ↓reduceDIte]
  exact (hdiv (E.2 k') (s k')).choose_spec

theorem zStalkHom_X0_pow (m : ℕ) :
    zStalkHom (Localization.mk (Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X 0 ^ m))
      ⟨1, (primeComplOf etaZ).one_mem⟩) = sVar ^ (2 * m) := by
  have h0h : (MvPolynomial.X 0 ^ m : PolyRing 5).IsHomogeneous (0 + m) := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 6)).pow m
  exact (zStalkHom_mk_hom h0h (MvPolynomial.isHomogeneous_one (Fin 6) ℂ)
    (primeComplOf etaZ).one_mem).trans (by
      simp [zChartEval, veroneseMap, veroneseGen, zChartVec])

theorem zStalkHom_mul_X0_cancel {m : ℕ} {u : StalkLoc etaZ} {v : KS}
    (h : zStalkHom (u * Localization.mk (Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X 0 ^ m))
      ⟨1, (primeComplOf etaZ).one_mem⟩) = sVar ^ (2 * m) * v) :
    zStalkHom u = v := by
  rw [RingHom.map_mul, zStalkHom_X0_pow, mul_comm] at h
  exact mul_left_cancel₀ (pow_ne_zero (2 * m) sVar_ne_zero) h

theorem twistHomApply_sum_eval {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] {F G : TwistBundleSpec}
    (ψ : twistSum 𝒜 F.1 F.2 ⟶ twistSum 𝒜 G.1 G.2)
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (c : Fin F.1 → (Proj 𝒜).ringCatSheaf.obj.obj (op U))
    (b : ∀ l : Fin F.1, twistAddSubgroup 𝒜 (F.2 l) U)
    (s : ∀ l : Fin F.1, twistAddSubgroup 𝒜 (F.2 l) U)
    (hc : s = ∑ l : Fin F.1, twistPiSmul (c l)
      (fun l' : Fin F.1 => if h : l' = l then h ▸ b l else 0))
    (m : Fin G.1) (x : U) :
    (twistHomApply ψ U s m).1 x = ∑ l : Fin F.1, ((c l).1 x).val *
      (twistHomApply ψ U (fun l' : Fin F.1 => if h : l' = l then h ▸ b l else 0) m).1 x := by
  let B : Fin F.1 → ∀ l' : Fin F.1, twistAddSubgroup 𝒜 (F.2 l') U :=
    fun l l' => if h : l' = l then h ▸ b l else 0
  have h1 : ∀ S : Finset (Fin F.1),
      (twistHomApply ψ U (∑ l ∈ S, twistPiSmul (c l) (B l)) m).1 x =
        ∑ l ∈ S, ((c l).1 x).val * (twistHomApply ψ U (B l) m).1 x := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact congrArg (fun u => (u m).1 x) (map_zero (ψ.val.app (op U)).hom)
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd : twistHomApply ψ U (twistPiSmul (c a) (B a) + ∑ l ∈ S, twistPiSmul (c l) (B l)) =
          twistPiSmul (c a) (twistHomApply ψ U (B a)) +
            twistHomApply ψ U (∑ l ∈ S, twistPiSmul (c l) (B l)) :=
        (map_add (ψ.val.app (op U)).hom _ _).trans
          (congrArg (· + _) (twistHomApply_smul ψ U (c a) (B a)))
      exact (congrArg (fun u => (u m).1 x) hadd).trans (congrArg (_ + ·) ih)
  rw [hc]; exact h1 Finset.univ

theorem twistDecomp_single {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] {F : TwistBundleSpec}
    {U : Opens (ProjectiveSpectrum.top 𝒜)}
    {c : Fin F.1 → (Proj 𝒜).ringCatSheaf.obj.obj (op U)}
    {b : ∀ l : Fin F.1, twistAddSubgroup 𝒜 (F.2 l) U}
    {s : ∀ l : Fin F.1, twistAddSubgroup 𝒜 (F.2 l) U}
    (hc : s = ∑ l : Fin F.1, twistPiSmul (c l)
      (fun l' : Fin F.1 => if h : l' = l then h ▸ b l else 0))
    (l : Fin F.1) (x : U) :
    (s l).1 x = ((c l).1 x).val * (b l).1 x := by
  have h1 : ∀ S : Finset (Fin F.1),
      ((∑ l' ∈ S, twistPiSmul (c l')
        (fun i : Fin F.1 => if h : i = l' then h ▸ b l' else 0)) l).1 x =
      if l ∈ S then ((c l).1 x).val * (b l).1 x else 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      change ((c a).1 x).val * ((if h : l = a then h ▸ b a else 0 :
          twistAddSubgroup 𝒜 (F.2 l) U).1 x) + _ = _
      rw [ih]
      by_cases hla : l = a
      · subst hla; simp [ha]
      · simp [hla]
  rw [hc, h1 Finset.univ, if_pos (Finset.mem_univ l)]

theorem zStalkHom_sum_entry {ι : Type} [Fintype ι] {n : ℕ}
    (u v : ι → StalkLoc etaZ) (a b : ι → Polynomial ℂ)
    (hu : ∀ i, zStalkHom (u i) = kToKS (algebraMap (Polynomial ℂ) K (a i)))
    (hv : ∀ i, zStalkHom (v i) = sVar ^ n * kToKS (algebraMap (Polynomial ℂ) K (b i))) :
    zStalkHom (∑ i : ι, u i * v i) =
      sVar ^ n * kToKS (algebraMap (Polynomial ℂ) K (∑ i : ι, a i * b i)) := by
  rw [map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.map_mul, hu i, hv i, map_mul, map_mul]
  ring

theorem entryPolyZ_comp {E F G : TwistBundleSpec}
    (φ : twistSum AZ E.1 E.2 ⟶ twistSum AZ F.1 F.2)
    (ψ : twistSum AZ F.1 F.2 ⟶ twistSum AZ G.1 G.2)
    (k : Fin E.1) (m : Fin G.1) :
    entryPolyZ (φ ≫ ψ) k m = ∑ l : Fin F.1, entryPolyZ φ k l * entryPolyZ ψ l m := by
  let ek : ∀ k' : Fin E.1, twistAddSubgroup AZ (E.2 k') V0Z :=
    fun k' => if h : k' = k then h ▸ basisTwistSec 0 (E.2 k) else 0
  let s := twistHomApply φ V0Z ek
  obtain ⟨c, hc⟩ := twistSum_decompose_V0 (J := IZ0) F s
  have hc_val : ∀ l : Fin F.1,
      zStalkHom ((c l).1 ⟨etaZ, etaZ_mem_V0⟩).val =
        kToKS (algebraMap (Polynomial ℂ) K (entryPolyZ φ k l)) := fun l => by
    have hst := entryPolyZ_spec φ k l
    have hsl' : (s l).1 ⟨etaZ, etaZ_mem_V0⟩ =
        ((c l).1 ⟨etaZ, etaZ_mem_V0⟩).val *
          Localization.mk (Ideal.Quotient.mk IZ0.toIdeal (MvPolynomial.X 0 ^ F.2 l))
            ⟨1, (primeComplOf etaZ).one_mem⟩ :=
      twistDecomp_single hc l ⟨etaZ, etaZ_mem_V0⟩
    change zStalkHom ((s l).1 ⟨etaZ, etaZ_mem_V0⟩) = _ at hst
    rw [hsl'] at hst
    exact zStalkHom_mul_X0_cancel hst
  apply section_V0Z_poly_unique (G.2 m) (entryPolyZ_spec (φ ≫ ψ) k m)
  have hcomp : (twistHomApply (φ ≫ ψ) V0Z ek m).1 ⟨etaZ, etaZ_mem_V0⟩ =
      (twistHomApply ψ V0Z s m).1 ⟨etaZ, etaZ_mem_V0⟩ := rfl
  have hsum := congrArg zStalkHom (hcomp.trans
    (twistHomApply_sum_eval ψ V0Z c (fun l => basisTwistSec (J := IZ0) 0 (F.2 l))
      s hc m ⟨etaZ, etaZ_mem_V0⟩))
  exact hsum.trans (zStalkHom_sum_entry
    (fun l => ((c l).1 ⟨etaZ, etaZ_mem_V0⟩).val)
    (fun l => (twistHomApply ψ V0Z
      (fun l' => if h : l' = l then h ▸ basisTwistSec (J := IZ0) 0 (F.2 l) else 0) m).1
      ⟨etaZ, etaZ_mem_V0⟩)
    (fun l => entryPolyZ φ k l) (fun l => entryPolyZ ψ l m)
    hc_val (fun l => entryPolyZ_spec ψ l m))

abbrev lineSpec (n : ℕ) : TwistBundleSpec := ⟨1, fun _ => n⟩

theorem eq_lineSpec_of_iso {E : TwistBundleSpec} {n : ℕ}
    (e : twistSum AZ E.1 E.2 ≅ twistSum AZ (lineSpec n).1 (lineSpec n).2) :
    E = lineSpec n := by
  rcases E with ⟨r, d⟩
  have hdiag : ∀ k : Fin r, entryPolyZ e.hom k 0 * entryPolyZ e.inv 0 k = 1 := fun k => by
    have h := entryPolyZ_comp e.hom e.inv k k
    rw [e.hom_inv_id, entryPolyZ_id, if_pos rfl] at h; simp only [Fin.sum_univ_one] at h; exact h.symm
  have hd_eq : ∀ k : Fin r, d k = n := fun k => by
    have hne := hdiag k; by_contra hkn
    rcases lt_or_gt_of_ne hkn with hlt | hgt
    · rw [(entryPolyZ_deg e.inv 0 k).1 hlt, mul_zero] at hne; exact zero_ne_one hne
    · rw [(entryPolyZ_deg e.hom k 0).1 hgt, zero_mul] at hne; exact zero_ne_one hne
  have hr_pos : 0 < r := by
    by_contra hr0
    obtain rfl : r = 0 := Nat.eq_zero_of_not_pos hr0
    have h := entryPolyZ_comp e.inv e.hom 0 0
    rw [e.inv_hom_id, entryPolyZ_id, if_pos rfl] at h; simp at h
  have hr_le : r ≤ 1 := by
    by_contra hgt
    let k0 : Fin r := ⟨0, by omega⟩
    let k1 : Fin r := ⟨1, by omega⟩
    have hoff := entryPolyZ_comp e.hom e.inv k0 k1
    rw [e.hom_inv_id, entryPolyZ_id, if_neg (show k1 ≠ k0 by simp [k0, k1]),
      Fin.sum_univ_one] at hoff
    rcases mul_eq_zero.mp hoff.symm with h0 | h0
    · have := hdiag k0; rw [h0, zero_mul] at this; exact zero_ne_one this
    · have := hdiag k1; rw [h0, mul_zero] at this; exact zero_ne_one this
  obtain rfl : r = 1 := le_antisymm hr_le hr_pos
  obtain rfl : d = fun _ => n := funext hd_eq
  rfl

theorem end_lineSpec_scalar (n : ℕ)
    (e : twistSum AZ (lineSpec n).1 (lineSpec n).2 ≅ twistSum AZ (lineSpec n).1 (lineSpec n).2) :
    ∃ α : ℂ, α ≠ 0 ∧ entryPolyZ e.hom 0 0 = Polynomial.C α := by
  have hdeg : (entryPolyZ e.hom 0 0).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by simpa [lineSpec] using (entryPolyZ_deg e.hom 0 0).2 le_rfl)
  refine ⟨(entryPolyZ e.hom 0 0).coeff 0, fun h0 => ?_,
    Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
  have hp0 : entryPolyZ e.hom 0 0 = 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
  have h := entryPolyZ_comp e.hom e.inv 0 0
  rw [e.hom_inv_id, entryPolyZ_id, if_pos rfl, Fin.sum_univ_one, hp0, zero_mul] at h
  exact one_ne_zero h

/-! ### Section 4: Dual-number generic stalk on the first-order thickening `Z₁` -/

noncomputable def z1Vec : Fin 3 → DualNumber (Polynomial ℂ) :=
  ![1, TrivSqZeroExt.inl (Polynomial.X ^ 2) + DualNumber.eps, TrivSqZeroExt.inl Polynomial.X]

noncomputable def z1Eval : PolyRing 5 →ₐ[ℂ] DualNumber (Polynomial ℂ) :=
  (MvPolynomial.aeval z1Vec).comp veroneseMap

theorem z1Eval_fst (p : PolyRing 5) : (z1Eval p).fst = zChartEval false p := by
  have : (TrivSqZeroExt.fstHom (Polynomial ℂ) (Polynomial ℂ) (Polynomial ℂ)).toRingHom.comp
      (MvPolynomial.aeval (R := ℂ) z1Vec).toRingHom =
      (MvPolynomial.aeval (R := ℂ) (zChartVec false)).toRingHom :=
    MvPolynomial.ringHom_ext
      (fun z => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
        rfl)
      (fun k => by
        fin_cases k <;>
          simp [z1Vec, zChartVec, DualNumber.fst_eps])
  exact DFunLike.congr_fun this (veroneseMap p)

theorem z1Eval_ker_IZ1 : IZ1.toIdeal ≤ RingHom.ker z1Eval.toRingHom := by
  refine sup_le (fun p hp => ?_) ?_
  · change (MvPolynomial.aeval z1Vec) (veroneseMap p) = 0
    have hp' : veroneseMap p = 0 := hp; rw [hp', map_zero]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change z1Eval (conicForm ^ (1 + 1)) = 0
    rw [map_pow]
    have hc : z1Eval conicForm = DualNumber.eps := by
      simp only [conicForm, z1Eval, AlgHom.comp_apply, veroneseMap, map_sub,
        MvPolynomial.aeval_X, veroneseGen, map_mul, map_pow, z1Vec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_mul]
      ext <;> simp [DualNumber.fst_eps, DualNumber.snd_eps, sq]
    rw [hc, sq, DualNumber.eps_mul_eps]

/-- For `p` homogeneous of degree `m`, writing `z1Eval p = (A, B)`, the polynomial
`X² · B - X · A' + 2m · A` is either `0` or has `natDegree + 2 ≤ 4m`. -/
theorem z1Eval_diff_deg {m : ℕ} {p : PolyRing 5} (hp : p.IsHomogeneous m) :
    Polynomial.X ^ 2 * (z1Eval p).snd -
      Polynomial.X * Polynomial.derivative (z1Eval p).fst +
      Polynomial.C (2 * (m : ℂ)) * (z1Eval p).fst = 0 ∨
    (Polynomial.X ^ 2 * (z1Eval p).snd -
      Polynomial.X * Polynomial.derivative (z1Eval p).fst +
      Polynomial.C (2 * (m : ℂ)) * (z1Eval p).fst).natDegree + 2 ≤ 4 * m := by
  have hmon_pow : ∀ b : ℕ,
      (z1Vec 1) ^ b = TrivSqZeroExt.inl (Polynomial.X ^ (2 * b)) +
        TrivSqZeroExt.inr (Polynomial.C (b : ℂ) * Polynomial.X ^ (2 * b - 2)) := fun b => by
    induction b with
    | zero => ext <;> simp
    | succ b ih =>
      rw [pow_succ, ih]
      ext
      · have hz1 : z1Vec 1 = TrivSqZeroExt.inl (Polynomial.X ^ 2) + TrivSqZeroExt.inr 1 := rfl
        rw [hz1]
        simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, Nat.mul_succ, pow_add]
      · have hz1 : z1Vec 1 = TrivSqZeroExt.inl (Polynomial.X ^ 2) + TrivSqZeroExt.inr 1 := rfl
        rw [hz1]
        rw [DualNumber.snd_mul]
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
          TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
          mul_one, Nat.cast_succ]
        cases b with
        | zero => simp
        | succ b =>
          have h1 : 2 * (b + 1) - 2 + 2 = 2 * (b + 1) := by omega
          have h2 : 2 * (b + 1 + 1) - 2 = 2 * (b + 1) := by omega
          rw [mul_assoc, ← pow_add, h1, h2, Polynomial.C_add, Polynomial.C_1]; ring
  set r := veroneseMap p
  have hr : r.IsHomogeneous (2 * m) := veroneseMap_hom hp
  let Δ : MvPolynomial (Fin 3) ℂ → Polynomial ℂ := fun q =>
    Polynomial.X ^ 2 * ((MvPolynomial.aeval z1Vec) q).snd -
      Polynomial.X * Polynomial.derivative ((MvPolynomial.aeval z1Vec) q).fst +
      Polynomial.C (2 * (m : ℂ)) * ((MvPolynomial.aeval z1Vec) q).fst
  change Δ r = 0 ∨ (Δ r).natDegree + 2 ≤ 4 * m
  have hΔ_mon : ∀ (e : Fin 3 →₀ ℕ) (α : ℂ), e 0 + e 1 + e 2 = 2 * m →
      Δ (MvPolynomial.monomial e α) =
        Polynomial.C (α * (e 0 : ℂ)) * Polynomial.X ^ (2 * e 1 + e 2) := fun e α he => by
    have hev : (MvPolynomial.aeval z1Vec) (MvPolynomial.monomial e α) =
        TrivSqZeroExt.inl (Polynomial.C α * Polynomial.X ^ (2 * e 1 + e 2)) +
          TrivSqZeroExt.inr
            (Polynomial.C (α * (e 1 : ℂ)) * Polynomial.X ^ (2 * e 1 - 2 + e 2)) := by
      rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [finsupp_prod_fin3]
      have hx0 : z1Vec 0 ^ e 0 = 1 := by simp [z1Vec]
      have hx2 : z1Vec 2 ^ e 2 = TrivSqZeroExt.inl (Polynomial.X ^ e 2) := by
        simp [z1Vec, ← TrivSqZeroExt.inl_pow]
      rw [hx0, one_mul, hmon_pow, hx2]
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_mul]
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          add_zero, ← pow_add]
        rw [Algebra.smul_def, Polynomial.algebraMap_eq]
      · rw [TrivSqZeroExt.snd_smul, DualNumber.snd_mul]
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          add_zero, zero_add, mul_zero, Polynomial.C_mul]
        rw [mul_assoc (Polynomial.C (e 1 : ℂ)), ← pow_add,
          Algebra.smul_def, Polynomial.algebraMap_eq, mul_assoc]
    simp only [Δ, hev, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add]
    have hxb : Polynomial.X ^ 2 *
        (Polynomial.C (α * (e 1 : ℂ)) * Polynomial.X ^ (2 * e 1 - 2 + e 2)) =
        Polynomial.C (α * (e 1 : ℂ)) * Polynomial.X ^ (2 * e 1 + e 2) := by
      cases e 1 with
      | zero => simp
      | succ b =>
        rw [mul_left_comm, ← pow_add,
          show 2 + (2 * (b + 1) - 2 + e 2) = 2 * (b + 1) + e 2 by omega]
    have hxd : Polynomial.X *
        Polynomial.derivative (Polynomial.C α * Polynomial.X ^ (2 * e 1 + e 2)) =
        Polynomial.C (α * ((2 * e 1 + e 2 : ℕ) : ℂ)) * Polynomial.X ^ (2 * e 1 + e 2) := by
      rw [Polynomial.derivative_C_mul]
      cases 2 * e 1 + e 2 with
      | zero => simp
      | succ k =>
        rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel, Polynomial.C_mul, pow_succ]
        ring
    rw [hxb, hxd, ← mul_assoc, ← sub_mul, ← add_mul, ← Polynomial.C_mul, ← Polynomial.C_sub,
      ← Polynomial.C_add]
    congr 2
    have hcast : (2 * (m : ℂ)) = (e 0 : ℂ) + (e 1 : ℂ) + (e 2 : ℂ) := by exact_mod_cast he.symm
    push_cast; rw [hcast]; ring
  have hsum : Δ r = ∑ e ∈ r.support,
      Polynomial.C (r.coeff e * (e 0 : ℂ)) * Polynomial.X ^ (2 * e 1 + e 2) := by
    have hlin : ∀ (S : Finset (Fin 3 →₀ ℕ)) (F : (Fin 3 →₀ ℕ) → MvPolynomial (Fin 3) ℂ),
        Δ (∑ e ∈ S, F e) = ∑ e ∈ S, Δ (F e) := fun S F => by
      induction S using Finset.induction_on with
      | empty => simp [Δ]
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        simp only [Δ, map_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add]; ring
    conv_lhs => rw [r.as_sum]
    rw [hlin]
    refine Finset.sum_congr rfl fun e he => hΔ_mon e (r.coeff e) ?_
    exact weight_fin3 (hr (MvPolynomial.mem_support_iff.mp he))
  by_cases hzero : Δ r = 0
  · exact Or.inl hzero
  · right
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm0
      refine hzero (hsum.trans (Finset.sum_eq_zero fun e he => ?_))
      have h3 : e 0 + e 1 + e 2 = 0 := weight_fin3 (hr (MvPolynomial.mem_support_iff.mp he))
      have he0 : e 0 = 0 := by omega
      simp [he0]
    suffices (Δ r).natDegree ≤ 4 * m - 2 by omega
    rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
    by_cases he0 : e 0 = 0
    · simp [he0]
    · have h3 : e 0 + e 1 + e 2 = 2 * m := weight_fin3 (hr (MvPolynomial.mem_support_iff.mp he))
      exact le_trans (Polynomial.natDegree_C_mul_le _ _)
        (le_trans (Polynomial.natDegree_X_pow_le _) (by omega))

noncomputable abbrev tr01 :=
  thickeningTransition veroneseIdeal conicForm conicForm_hom (Nat.zero_le 1)
noncomputable abbrev etaZ1 : ProjectiveSpectrum AZ1 :=
  ProjectiveSpectrum.comap tr01.1 tr01.2.down etaZ

noncomputable def polyDualToKS : DualNumber (Polynomial ℂ) →+* DualNumber KS where
  toFun w := TrivSqZeroExt.inl (kToKS (algebraMap _ K w.fst)) +
    TrivSqZeroExt.inr (kToKS (algebraMap _ K w.snd))
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [TrivSqZeroExt.snd_mul]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

noncomputable def z1ToDualKS : PolyRing 5 →+* DualNumber KS :=
  let sD : DualNumber KS := TrivSqZeroExt.inl sVar
  ((MvPolynomial.aeval
    (![sD, sD * polyDualToKS (z1Vec 1), sD * polyDualToKS (z1Vec 2)] :
      Fin 3 → DualNumber KS)).comp veroneseMap).toRingHom

theorem z1ToDualKS_hom {d : ℕ} {p : PolyRing 5} (hp : p.IsHomogeneous d) :
    z1ToDualKS p =
      TrivSqZeroExt.inl (sVar ^ (2 * d) * kToKS (algebraMap _ K (z1Eval p).fst)) +
      TrivSqZeroExt.inr (sVar ^ (2 * d) * kToKS (algebraMap _ K (z1Eval p).snd)) := by
  let sD : DualNumber KS := TrivSqZeroExt.inl sVar
  suffices z1ToDualKS p = sD ^ (2 * d) * polyDualToKS (z1Eval p) by
    rw [this, show sD ^ (2 * d) = TrivSqZeroExt.inl (sVar ^ (2 * d)) by
      simp [sD, ← TrivSqZeroExt.inl_pow]]
    ext <;> simp [polyDualToKS, TrivSqZeroExt.snd_mul]
  change (MvPolynomial.aeval _) (veroneseMap p) =
    sD ^ (2 * d) * polyDualToKS ((MvPolynomial.aeval z1Vec) (veroneseMap p))
  have hvp := veroneseMap_hom hp
  set r := veroneseMap p
  rw [r.as_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he3 : e 0 + e 1 + e 2 = 2 * d := weight_fin3 (hvp (MvPolynomial.mem_support_iff.mp he))
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
    Algebra.smul_def, Algebra.smul_def, map_mul, mul_left_comm]
  have hC : (algebraMap ℂ (DualNumber KS)) (r.coeff e) =
      polyDualToKS ((algebraMap ℂ (DualNumber (Polynomial ℂ))) (r.coeff e)) := by
    have hck : (algebraMap ℂ KS) (r.coeff e) =
        kToKS ((algebraMap ℂ K) (r.coeff e)) := by
      rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) K, Polynomial.algebraMap_eq]
      unfold kToKS
      rw [IsLocalization.lift_eq, RingHom.comp_apply,
        IsScalarTower.algebraMap_apply ℂ (Polynomial (Polynomial ℂ)) KS]
      congr 1
    ext
    · simpa [polyDualToKS, Algebra.algebraMap_eq_smul_one] using hck
    · simp [polyDualToKS, Algebra.algebraMap_eq_smul_one]
  rw [hC]; congr 1
  rw [finsupp_prod_fin3, finsupp_prod_fin3]
  have hz0 : z1Vec 0 = 1 := rfl
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hz0, mul_pow, map_mul, map_pow, one_pow, one_mul, sD]
  rw [← he3, pow_add, pow_add]; ring

theorem z1ToDualKS_fst (p : PolyRing 5) :
    (z1ToDualKS p).fst = algebraMap (Polynomial (Polynomial ℂ)) KS (zBigraded p) := by
  have hC : ∀ f : Polynomial ℂ,
      kToKS (algebraMap (Polynomial ℂ) K f) =
        algebraMap (Polynomial (Polynomial ℂ)) KS (Polynomial.C f) :=
    fun f => IsLocalization.lift_eq _ f
  let fstR : DualNumber KS →+* KS := (TrivSqZeroExt.fstHom KS KS KS).toRingHom
  have h3 : fstR.comp (MvPolynomial.aeval (R := ℂ)
      (![TrivSqZeroExt.inl sVar, TrivSqZeroExt.inl sVar * polyDualToKS (z1Vec 1),
         TrivSqZeroExt.inl sVar * polyDualToKS (z1Vec 2)] : Fin 3 → DualNumber KS)).toRingHom =
      (algebraMap (Polynomial (Polynomial ℂ)) KS).comp (MvPolynomial.aeval
        (![Polynomial.X, Polynomial.C (Polynomial.X ^ 2) * Polynomial.X,
           Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 3 → Polynomial (Polynomial ℂ))).toRingHom := by
    refine MvPolynomial.ringHom_ext
      (fun z => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.aeval_C]
        simp [fstR, Algebra.algebraMap_eq_smul_one])
      (fun k => by
        fin_cases k
        · simp [fstR, sVar]
        · simp [fstR, polyDualToKS, z1Vec, DualNumber.fst_eps, sVar, hC]
          exact mul_comm _ _
        · have hv2 : (polyDualToKS (z1Vec 2)).fst =
              algebraMap (Polynomial (Polynomial ℂ)) KS (Polynomial.C Polynomial.X) := by
            simp [polyDualToKS, z1Vec, hC]
          simp [Fin.isValue, fstR, hv2, sVar]
          exact mul_comm _ _)
  exact DFunLike.congr_fun h3 (veroneseMap p)

theorem z1ToDualKS_ker : IZ1.toIdeal ≤ RingHom.ker z1ToDualKS := by
  refine sup_le (fun p hp => ?_) ?_
  · change (MvPolynomial.aeval _) (veroneseMap p) = 0
    have hp' : veroneseMap p = 0 := hp; rw [hp', map_zero]
  · rw [Ideal.span_singleton_le_iff_mem]
    change z1ToDualKS (conicForm ^ 2) = 0
    rw [z1ToDualKS_hom (by simpa using conicForm_hom.pow 2)]
    have h0 : z1Eval (conicForm ^ 2) = 0 :=
      z1Eval_ker_IZ1 (Ideal.mem_sup_right (Ideal.subset_span rfl))
    simp [h0]

noncomputable def z1QuotToDualKS : (PolyRing 5 ⧸ IZ1.toIdeal) →+* DualNumber KS :=
  Ideal.Quotient.lift IZ1.toIdeal z1ToDualKS z1ToDualKS_ker

noncomputable def z1StalkHom : StalkLoc etaZ1 →+* DualNumber KS :=
  IsLocalization.lift (M := primeComplOf etaZ1) (g := z1QuotToDualKS) fun s => by
    have hne : (z1QuotToDualKS s.1).fst ≠ 0 :=
      Quotient.inductionOn' s.1 (fun p (hp : zBigraded p ≠ 0) => by
        change (z1ToDualKS p).fst ≠ 0; rw [z1ToDualKS_fst]
        exact fun h0 => hp (IsFractionRing.injective (Polynomial (Polynomial ℂ)) KS (h0.trans (map_zero _).symm))) s.2
    let a := (z1QuotToDualKS s.1).fst
    let b := (z1QuotToDualKS s.1).snd
    refine isUnit_iff_exists_inv.mpr ⟨TrivSqZeroExt.inl a⁻¹ + TrivSqZeroExt.inr (-(a⁻¹ * a⁻¹ * b)), ?_⟩
    ext
    · simpa [a] using mul_inv_cancel₀ hne
    · rw [DualNumber.snd_mul]
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        add_zero, zero_add, TrivSqZeroExt.snd_one]
      change a * -(a⁻¹ * a⁻¹ * b) + b * a⁻¹ = 0
      field_simp; ring

theorem z1StalkHom_fst (w : StalkLoc etaZ1) :
    (z1StalkHom w).fst = zStalkHom (stalkPullback tr01.1 tr01.2.down etaZ w) := by
  let fstR : DualNumber KS →+* KS := (TrivSqZeroExt.fstHom KS KS KS).toRingHom
  suffices fstR.comp z1StalkHom = zStalkHom.comp (stalkPullback tr01.1 tr01.2.down etaZ) from
    DFunLike.congr_fun this w
  apply IsLocalization.ringHom_ext (primeComplOf etaZ1)
  refine RingHom.ext fun q => Quotient.inductionOn' q fun p => ?_
  have hl : ((fstR.comp z1StalkHom).comp (algebraMap (PolyRing 5 ⧸ IZ1.toIdeal) (StalkLoc etaZ1)))
      (Ideal.Quotient.mk IZ1.toIdeal p) = (z1ToDualKS p).fst :=
    congrArg fstR (IsLocalization.lift_eq (M := primeComplOf etaZ1) _
      (Ideal.Quotient.mk IZ1.toIdeal p))
  have hm : stalkPullback tr01.1 tr01.2.down etaZ
      (algebraMap (PolyRing 5 ⧸ IZ1.toIdeal) (StalkLoc etaZ1) (Ideal.Quotient.mk IZ1.toIdeal p)) =
      algebraMap (PolyRing 5 ⧸ IZ0.toIdeal) (StalkLoc etaZ) (Ideal.Quotient.mk IZ0.toIdeal p) :=
    stalkPullback_mk_one tr01.1 tr01.2.down etaZ (Ideal.Quotient.mk IZ1.toIdeal p)
  have hr : zStalkHom (algebraMap (PolyRing 5 ⧸ IZ0.toIdeal) (StalkLoc etaZ)
      (Ideal.Quotient.mk IZ0.toIdeal p)) =
      algebraMap (Polynomial (Polynomial ℂ)) KS (zBigraded p) :=
    IsLocalization.lift_eq (M := primeComplOf etaZ) _ (Ideal.Quotient.mk IZ0.toIdeal p)
  exact hl.trans ((z1ToDualKS_fst p).trans (hr.symm.trans (congrArg zStalkHom hm.symm)))

theorem z1StalkHom_mk_hom {d n : ℕ} {r s : PolyRing 5}
    (hr : r.IsHomogeneous (d + n)) (hs : s.IsHomogeneous d)
    (hsn : Ideal.Quotient.mk IZ1.toIdeal s ∈ primeComplOf etaZ1) :
    z1StalkHom (Localization.mk (Ideal.Quotient.mk IZ1.toIdeal r) ⟨_, hsn⟩) =
      let Ar := algebraMap (Polynomial ℂ) K (z1Eval r).fst
      let Br := algebraMap (Polynomial ℂ) K (z1Eval r).snd
      let As := algebraMap (Polynomial ℂ) K (z1Eval s).fst
      let Bs := algebraMap (Polynomial ℂ) K (z1Eval s).snd
      TrivSqZeroExt.inl (sVar ^ (2 * n) * kToKS (Ar / As)) +
        TrivSqZeroExt.inr (sVar ^ (2 * n) * kToKS ((Br * As - Ar * Bs) / (As * As))) := by
  have hs_ne : (z1Eval s).fst ≠ 0 := by
    rw [z1Eval_fst]; exact fun h0 => hsn (by
      change zBigraded s = 0; rw [zBigraded_hom hs, h0, Polynomial.monomial_zero_right])
  have hAs : algebraMap (Polynomial ℂ) K (z1Eval s).fst ≠ 0 := fun h0 =>
    hs_ne (IsFractionRing.injective (Polynomial ℂ) K (h0.trans (map_zero _).symm))
  have hkAs : kToKS (algebraMap (Polynomial ℂ) K (z1Eval s).fst) ≠ 0 := fun h0 =>
    hAs (kToKS_injective (h0.trans (map_zero _).symm))
  rw [Localization.mk_eq_mk'_apply]
  refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
  change z1ToDualKS r = z1ToDualKS s * _
  rw [z1ToDualKS_hom hr, z1ToDualKS_hom hs]
  have hexp : 2 * (d + n) = 2 * n + 2 * d := by omega
  ext
  · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, hexp, pow_add, map_div₀]
    change sVar ^ (2 * n) * sVar ^ (2 * d) * kToKS (algebraMap (Polynomial ℂ) K (z1Eval r).fst) =
      sVar ^ (2 * d) * kToKS (algebraMap (Polynomial ℂ) K (z1Eval s).fst) *
        (sVar ^ (2 * n) * (kToKS (algebraMap (Polynomial ℂ) K (z1Eval r).fst) /
          kToKS (algebraMap (Polynomial ℂ) K (z1Eval s).fst)))
    field_simp
  · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add,
      hexp, pow_add, map_div₀, map_sub, map_mul]
    change sVar ^ (2 * n) * sVar ^ (2 * d) * kToKS (algebraMap (Polynomial ℂ) K (z1Eval r).snd) =
      sVar ^ (2 * d) * kToKS (algebraMap (Polynomial ℂ) K (z1Eval s).fst) * _ +
      sVar ^ (2 * d) * kToKS (algebraMap (Polynomial ℂ) K (z1Eval s).snd) * _
    field_simp; ring

noncomputable abbrev W0Z1 : Opens (ProjectiveSpectrum.top AZ1) :=
  ProjectiveSpectrum.basicOpen AZ1 (Ideal.Quotient.mk IZ1.toIdeal (MvPolynomial.X 0))
noncomputable abbrev W1Z1 : Opens (ProjectiveSpectrum.top AZ1) :=
  ProjectiveSpectrum.basicOpen AZ1 (Ideal.Quotient.mk IZ1.toIdeal (MvPolynomial.X 1))

theorem etaZ1_mem_W0 : etaZ1 ∈ W0Z1 := by
  change zBigraded (MvPolynomial.X 0) ≠ 0
  rw [zBigraded_hom (MvPolynomial.isHomogeneous_X ℂ 0), ne_eq, Polynomial.monomial_eq_zero_iff]
  simp [zChartEval, veroneseMap, veroneseGen, zChartVec]

theorem etaZ1_mem_W1 : etaZ1 ∈ W1Z1 := by
  change zBigraded (MvPolynomial.X 1) ≠ 0
  rw [zBigraded_hom (MvPolynomial.isHomogeneous_X ℂ 1), ne_eq, Polynomial.monomial_eq_zero_iff]
  simp [zChartEval, veroneseMap, veroneseGen, zChartVec, Polynomial.X_ne_zero]

theorem z1StalkHom_rep {d n : ℕ}
    (r : AZ1 (d + n)) (q : AZ1 d) (hqx : q.1 ∈ primeComplOf etaZ1)
    {pr pq : PolyRing 5} (hpr : pr.IsHomogeneous (d + n)) (hpq : pq.IsHomogeneous d)
    (hpr_eq : Ideal.Quotient.mk IZ1.toIdeal pr = r.1)
    (hpq_eq : Ideal.Quotient.mk IZ1.toIdeal pq = q.1) :
    z1StalkHom (Localization.mk r.1 ⟨q.1, hqx⟩) =
      let Ar := algebraMap (Polynomial ℂ) K (z1Eval pr).fst
      let Br := algebraMap (Polynomial ℂ) K (z1Eval pr).snd
      let As := algebraMap (Polynomial ℂ) K (z1Eval pq).fst
      let Bs := algebraMap (Polynomial ℂ) K (z1Eval pq).snd
      TrivSqZeroExt.inl (sVar ^ (2 * n) * kToKS (Ar / As)) +
        TrivSqZeroExt.inr (sVar ^ (2 * n) * kToKS ((Br * As - Ar * Bs) / (As * As))) := by
  have hq' : Ideal.Quotient.mk IZ1.toIdeal pq ∈ primeComplOf etaZ1 := hpq_eq.symm ▸ hqx
  have hmk : (Localization.mk r.1 ⟨q.1, hqx⟩ : StalkLoc etaZ1) =
      Localization.mk (Ideal.Quotient.mk IZ1.toIdeal pr) ⟨_, hq'⟩ :=
    loc_mk_congr hpr_eq.symm hpq_eq.symm
  exact (congrArg z1StalkHom hmk).trans (z1StalkHom_mk_hom hpr hpq hq')

theorem ptRayZ1_eval_ne {t : ℂ} {d : ℕ} {pq : PolyRing 5} (hpq : pq.IsHomogeneous d)
    {q : PolyRing 5 ⧸ IZ1.toIdeal} (hpq_eq : Ideal.Quotient.mk IZ1.toIdeal pq = q)
    (hq : q ∈ primeComplOf (ProjectiveSpectrum.comap tr01.1 tr01.2.down (ptRayZ t))) :
    (z1Eval pq).fst.eval t ≠ 0 := by
  rw [z1Eval_fst, zChartEval_false_eval]
  have hq2 : Ideal.Quotient.mk IZ1.toIdeal pq ∈
      primeComplOf (ProjectiveSpectrum.comap tr01.1 tr01.2.down (ptRayZ t)) := hpq_eq.symm ▸ hq
  have hre : rayEval ![1, t ^ 2, t] pq ≠ 0 := hq2
  rw [rayEval_hom _ hpq, ne_eq, Polynomial.monomial_eq_zero_iff] at hre
  exact hre

theorem twistSec_z1Stalk_at {n : ℕ} {U : Opens (ProjectiveSpectrum.top AZ1)}
    (s : twistAddSubgroup AZ1 n U) (hηU : etaZ1 ∈ U) (x : U) :
    ∃ (d : ℕ) (pr pq : PolyRing 5) (_ : pr.IsHomogeneous (d + n)) (_ : pq.IsHomogeneous d)
      (W : Opens (ProjectiveSpectrum.top AZ1)) (_ : x.1 ∈ W)
      (q : AZ1 d) (_ : Ideal.Quotient.mk IZ1.toIdeal pq = q.1)
      (_ : q.1 ∈ primeComplOf x.1),
      (etaZ1 ∈ W → z1StalkHom (s.1 ⟨etaZ1, hηU⟩) =
        let Ar := algebraMap (Polynomial ℂ) K (z1Eval pr).fst
        let Br := algebraMap (Polynomial ℂ) K (z1Eval pr).snd
        let As := algebraMap (Polynomial ℂ) K (z1Eval pq).fst
        let Bs := algebraMap (Polynomial ℂ) K (z1Eval pq).snd
        TrivSqZeroExt.inl (sVar ^ (2 * n) * kToKS (Ar / As)) +
          TrivSqZeroExt.inr (sVar ^ (2 * n) * kToKS ((Br * As - Ar * Bs) / (As * As)))) := by
  obtain ⟨W, hxW, _, d, r, q, hq, heq⟩ := isTwistSec s x
  obtain ⟨pr, hpr, hpr_eq⟩ := quotGrading_exists r
  obtain ⟨pq, hpq, hpq_eq⟩ := quotGrading_exists q
  exact ⟨d, pr, pq, hpr, hpq, W, hxW, q, hpq_eq, hq ⟨x.1, hxW⟩, fun hηW =>
    (congrArg z1StalkHom (heq ⟨etaZ1, hηW⟩)).trans
      (z1StalkHom_rep r q (hq ⟨etaZ1, hηW⟩) hpr hpq hpr_eq hpq_eq)⟩

theorem dualKS_eq_extract {m : ℕ} {a₁ b₁ a₂ b₂ : K}
    (h : TrivSqZeroExt.inl (sVar ^ m * kToKS a₁) + TrivSqZeroExt.inr (sVar ^ m * kToKS b₁) =
      TrivSqZeroExt.inl (sVar ^ m * kToKS a₂) + TrivSqZeroExt.inr (sVar ^ m * kToKS b₂)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : sVar ^ m * kToKS a₁ = sVar ^ m * kToKS a₂ := by
    simpa only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      using congrArg TrivSqZeroExt.fst h
  have h2 : sVar ^ m * kToKS b₁ = sVar ^ m * kToKS b₂ := by
    simpa only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      using congrArg TrivSqZeroExt.snd h
  exact ⟨kToKS_injective (mul_left_cancel₀ (pow_ne_zero m sVar_ne_zero) h1),
    kToKS_injective (mul_left_cancel₀ (pow_ne_zero m sVar_ne_zero) h2)⟩

theorem poly_pair_of_no_poles (f₀ f₁ : K)
    (hall : ∀ t : ℂ, ∃ pr pq br bq : Polynomial ℂ, pq.eval t ≠ 0 ∧
      f₀ = algebraMap (Polynomial ℂ) K pr / algebraMap (Polynomial ℂ) K pq ∧
      f₁ = (algebraMap (Polynomial ℂ) K br * algebraMap (Polynomial ℂ) K pq -
          algebraMap (Polynomial ℂ) K pr * algebraMap (Polynomial ℂ) K bq) /
        (algebraMap (Polynomial ℂ) K pq * algebraMap (Polynomial ℂ) K pq)) :
    ∃ p : Polynomial ℂ × Polynomial ℂ,
      f₀ = algebraMap (Polynomial ℂ) K p.1 ∧ f₁ = algebraMap (Polynomial ℂ) K p.2 := by
  obtain ⟨p₀, hp₀⟩ := poly_of_no_finite_poles f₀ fun t =>
    let ⟨pr, pq, _, _, hqt, h0, _⟩ := hall t; ⟨pr, pq, hqt, h0⟩
  obtain ⟨p₁, hp₁⟩ := poly_of_no_finite_poles f₁ fun t => by
    obtain ⟨pr, pq, br, bq, hqt, _, h1⟩ := hall t
    refine ⟨br * pq - pr * bq, pq * pq, ?_, ?_⟩
    · rw [Polynomial.eval_mul]; exact mul_ne_zero hqt hqt
    · simpa only [map_sub, map_mul] using h1
  exact ⟨(p₀, p₁), hp₀, hp₁⟩

theorem thickening_le_01 {N : ℕ} (I : HomogeneousIdeal (polyGrading N))
    (h : PolyRing N) (hh : h.IsHomogeneous 1) :
    thickeningIdeal I h hh 1 ≤ thickeningIdeal I h hh 0 :=
  sup_le le_sup_left (le_trans
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow h (Nat.succ_le_succ (Nat.zero_le 1))))
    le_sup_right)

theorem thickening_tr01_mk {N : ℕ} (I : HomogeneousIdeal (polyGrading N))
    (h : PolyRing N) (hh : h.IsHomogeneous 1) (p : PolyRing N) :
    (thickeningTransition I h hh (Nat.zero_le 1)).1
      (Ideal.Quotient.mk (thickeningIdeal I h hh 1).toIdeal p) =
    Ideal.Quotient.mk (thickeningIdeal I h hh 0).toIdeal p :=
  Ideal.Quotient.factor_mk (thickening_le_01 I h hh) p

theorem comap_tr01_mem {x : ProjectiveSpectrum AZ} (p : PolyRing 5) :
    ProjectiveSpectrum.comap tr01.1 tr01.2.down x ∈
      ProjectiveSpectrum.basicOpen AZ1 (Ideal.Quotient.mk IZ1.toIdeal p) ↔
    x ∈ ProjectiveSpectrum.basicOpen AZ (Ideal.Quotient.mk IZ0.toIdeal p) :=
  @comap_mem_basicOpen (PolyRing 5 ⧸ IZ0.toIdeal) (PolyRing 5 ⧸ IZ1.toIdeal) _ _ _ _
    AZ _ AZ1 _ tr01.1 tr01.2.down x
    (Ideal.Quotient.mk IZ1.toIdeal p) (Ideal.Quotient.mk IZ0.toIdeal p)
    (thickening_tr01_mk veroneseIdeal conicForm conicForm_hom p)

theorem ptRayZ1_mem_W0 (t : ℂ) :
    ProjectiveSpectrum.comap tr01.1 tr01.2.down (ptRayZ t) ∈ W0Z1 :=
  (comap_tr01_mem (MvPolynomial.X 0)).mpr (ptRayZ_mem_V0Z t)

theorem isTwist_pullback_rep {A₁ A₂ : Type} [CommRing A₁] [Algebra ℂ A₁]
    [CommRing A₂] [Algebra ℂ A₂] {𝒜₁ : ℕ → Submodule ℂ A₁} [GradedAlgebra 𝒜₁]
    {𝒜₂ : ℕ → Submodule ℂ A₂} [GradedAlgebra 𝒜₂]
    (π : 𝒜₂ →+*ᵍ 𝒜₁)
    (hπ : HomogeneousIdeal.irrelevant 𝒜₁ ≤ (HomogeneousIdeal.irrelevant 𝒜₂).map π)
    {n : ℕ} {U : Opens (ProjectiveSpectrum.top 𝒜₂)} (t : twistAddSubgroup 𝒜₂ n U)
    {p η : ProjectiveSpectrum 𝒜₁} (hp : ProjectiveSpectrum.comap π hπ p ∈ U)
    (hη : ProjectiveSpectrum.comap π hπ η ∈ U)
    (hgen : ∀ V : Opens (ProjectiveSpectrum.top 𝒜₁), p ∈ V → η ∈ V) :
    ∃ (d : ℕ) (r : 𝒜₂ (d + n)) (q : 𝒜₂ d)
      (_ : p ∈ ProjectiveSpectrum.basicOpen 𝒜₁ (π q.1))
      (hqη : q.1 ∈ primeComplOf (ProjectiveSpectrum.comap π hπ η)),
      t.1 ⟨ProjectiveSpectrum.comap π hπ η, hη⟩ = Localization.mk r.1 ⟨q.1, hqη⟩ := by
  obtain ⟨W, hpW, _, d, r, q, hq, heq⟩ := isTwistSec t ⟨ProjectiveSpectrum.comap π hπ p, hp⟩
  have hηW : ProjectiveSpectrum.comap π hπ η ∈ W :=
    hgen ((Opens.map (projComapHom π hπ)).obj W) hpW
  exact ⟨d, r, q, hq ⟨ProjectiveSpectrum.comap π hπ p, hpW⟩,
    hq ⟨ProjectiveSpectrum.comap π hπ η, hηW⟩, heq ⟨ProjectiveSpectrum.comap π hπ η, hηW⟩⟩

theorem section_W0Z1_poly (n : ℕ) (s0 : twistAddSubgroup AZ1 n W0Z1) :
    ∃ p : Polynomial ℂ × Polynomial ℂ,
      z1StalkHom (s0.1 ⟨etaZ1, etaZ1_mem_W0⟩) =
        TrivSqZeroExt.inl (sVar ^ (2 * n) * kToKS (algebraMap (Polynomial ℂ) K p.1)) +
          TrivSqZeroExt.inr (sVar ^ (2 * n) * kToKS (algebraMap (Polynomial ℂ) K p.2)) := by
  obtain ⟨_, pr₀, pq₀, _, _, _, hηU₀, _, _, _, hrep₀⟩ :=
    twistSec_z1Stalk_at s0 etaZ1_mem_W0 ⟨etaZ1, etaZ1_mem_W0⟩
  obtain ⟨p, hp₀, hp₁⟩ := poly_pair_of_no_poles
    (algebraMap (Polynomial ℂ) K (z1Eval pr₀).fst /
      algebraMap (Polynomial ℂ) K (z1Eval pq₀).fst)
    ((algebraMap (Polynomial ℂ) K (z1Eval pr₀).snd *
        algebraMap (Polynomial ℂ) K (z1Eval pq₀).fst -
      algebraMap (Polynomial ℂ) K (z1Eval pr₀).fst *
        algebraMap (Polynomial ℂ) K (z1Eval pq₀).snd) /
      (algebraMap (Polynomial ℂ) K (z1Eval pq₀).fst *
        algebraMap (Polynomial ℂ) K (z1Eval pq₀).fst))
    fun t => by
      obtain ⟨_, r, q, hqp, hqη, heq⟩ :=
        @isTwist_pullback_rep (PolyRing 5 ⧸ IZ0.toIdeal) (PolyRing 5 ⧸ IZ1.toIdeal) _ _ _ _
          AZ _ AZ1 _ tr01.1 tr01.2.down n W0Z1 s0 (ptRayZ t) etaZ (ptRayZ1_mem_W0 t)
          etaZ1_mem_W0 (fun V hV => ptRayZ_etaZ_mem t (W := V) hV)
      obtain ⟨pr, hpr, hpr_eq⟩ := quotGrading_exists r
      obtain ⟨pq, hpq, hpq_eq⟩ := quotGrading_exists q
      have hmap_pq : tr01.1 q.1 = Ideal.Quotient.mk IZ0.toIdeal pq :=
        (congrArg tr01.1 hpq_eq.symm).trans
          (thickening_tr01_mk veroneseIdeal conicForm conicForm_hom pq)
      have hqp0 : ptRayZ t ∈ ProjectiveSpectrum.basicOpen AZ (Ideal.Quotient.mk IZ0.toIdeal pq) :=
        hmap_pq ▸ hqp
      have hqt : (z1Eval pq).fst.eval t ≠ 0 := by
        rw [z1Eval_fst, zChartEval_false_eval]
        have hre : rayEval ![1, t ^ 2, t] pq ≠ 0 := hqp0
        rwa [rayEval_hom _ hpq, ne_eq, Polynomial.monomial_eq_zero_iff] at hre
      have hrep := (congrArg z1StalkHom heq).trans (z1StalkHom_rep r q hqη hpr hpq hpr_eq hpq_eq)
      obtain ⟨he0, he1⟩ := dualKS_eq_extract ((hrep₀ hηU₀).symm.trans hrep)
      exact ⟨(z1Eval pr).fst, (z1Eval pq).fst, (z1Eval pr).snd, (z1Eval pq).snd, hqt, he0, he1⟩
  refine ⟨p, (hrep₀ hηU₀).trans ?_⟩
  dsimp only
  rw [hp₀, hp₁]

theorem exists_liftSndPoly {k : ℕ}
    (Φ : twistSum AZ1 (lineSpec k).1 (lineSpec k).2 ⟶
      twistSum AZ1 (lineSpec (k + 1)).1 (lineSpec (k + 1)).2) :
    ∃ p : Polynomial ℂ × Polynomial ℂ,
      z1StalkHom ((twistHomApply Φ W0Z1 (fun _ => basisTwistSec (J := IZ1) 0 k) 0).1
        ⟨etaZ1, etaZ1_mem_W0⟩) =
      TrivSqZeroExt.inl (sVar ^ (2 * (k + 1)) * kToKS (algebraMap (Polynomial ℂ) K p.1)) +
        TrivSqZeroExt.inr (sVar ^ (2 * (k + 1)) * kToKS (algebraMap (Polynomial ℂ) K p.2)) :=
  section_W0Z1_poly (k + 1) (twistHomApply Φ W0Z1 (fun _ => basisTwistSec (J := IZ1) 0 k) 0)

noncomputable def liftSndPoly {k : ℕ}
    (Φ : twistSum AZ1 (lineSpec k).1 (lineSpec k).2 ⟶
      twistSum AZ1 (lineSpec (k + 1)).1 (lineSpec (k + 1)).2) :
    { p : Polynomial ℂ × Polynomial ℂ //
      z1StalkHom ((twistHomApply Φ W0Z1 (fun _ => basisTwistSec (J := IZ1) 0 k) 0).1
        ⟨etaZ1, etaZ1_mem_W0⟩) =
      TrivSqZeroExt.inl (sVar ^ (2 * (k + 1)) * kToKS (algebraMap (Polynomial ℂ) K p.1)) +
        TrivSqZeroExt.inr (sVar ^ (2 * (k + 1)) * kToKS (algebraMap (Polynomial ℂ) K p.2)) } :=
  ⟨(exists_liftSndPoly Φ).choose, (exists_liftSndPoly Φ).choose_spec⟩

theorem poly_shape_from_z1 {m : ℕ} {r0 qT : PolyRing 5} {p₀ p₁ : Polynomial ℂ}
    (hr0_hom : r0.IsHomogeneous (m + 1)) (hqT_hom : qT.IsHomogeneous m)
    (hqT_deg : (z1Eval qT).fst.natDegree = 4 * m) (hqT_ne : (z1Eval qT).fst ≠ 0)
    (heq0 : algebraMap (Polynomial ℂ) K (z1Eval r0).fst /
        algebraMap (Polynomial ℂ) K (z1Eval qT).fst = algebraMap (Polynomial ℂ) K p₀)
    (heq1 : (algebraMap (Polynomial ℂ) K (z1Eval r0).snd *
          algebraMap (Polynomial ℂ) K (z1Eval qT).fst -
        algebraMap (Polynomial ℂ) K (z1Eval r0).fst *
          algebraMap (Polynomial ℂ) K (z1Eval qT).snd) /
        (algebraMap (Polynomial ℂ) K (z1Eval qT).fst *
          algebraMap (Polynomial ℂ) K (z1Eval qT).fst) = algebraMap (Polynomial ℂ) K p₁) :
    ∃ lam : ℂ, p₁ = Polynomial.C lam + Polynomial.C (p₀.coeff 3) * Polynomial.X +
      Polynomial.C (2 * p₀.coeff 4) * Polynomial.X ^ 2 := by
  let Ar := (z1Eval r0).fst; let Br := (z1Eval r0).snd
  let Aq := (z1Eval qT).fst; let Bq := (z1Eval qT).snd
  have hAqK : algebraMap (Polynomial ℂ) K Aq ≠ 0 := fun h0 =>
    hqT_ne (IsFractionRing.injective (Polynomial ℂ) K (h0.trans (map_zero _).symm))
  have hAr_eq : Ar = p₀ * Aq := IsFractionRing.injective (Polynomial ℂ) K
    (by rw [map_mul, ← heq0, div_mul_cancel₀ _ hAqK])
  have hBr_eq : Br * Aq - Ar * Bq = p₁ * (Aq * Aq) := IsFractionRing.injective (Polynomial ℂ) K
    (by rw [map_mul, map_mul, map_sub, map_mul, map_mul, ← heq1,
          div_mul_cancel₀ _ (mul_ne_zero hAqK hAqK)])
  have hp0_deg : p₀.natDegree ≤ 4 := by
    by_cases hp0 : p₀ = 0
    · simp [hp0]
    · have hr_le : Ar.natDegree ≤ 4 * (m + 1) := by
        change (z1Eval r0).fst.natDegree ≤ _; rw [z1Eval_fst]; exact zChartEval_natDegree_le hr0_hom
      rw [hAr_eq, Polynomial.natDegree_mul hp0 hqT_ne, hqT_deg] at hr_le; omega
  let Er := Polynomial.X ^ 2 * Br - Polynomial.X * Polynomial.derivative Ar +
    Polynomial.C (2 * ((m + 1 : ℕ) : ℂ)) * Ar
  let Eq' := Polynomial.X ^ 2 * Bq - Polynomial.X * Polynomial.derivative Aq +
    Polynomial.C (2 * (m : ℂ)) * Aq
  let Wp := Polynomial.X ^ 2 * p₁ - Polynomial.X * Polynomial.derivative p₀ +
    Polynomial.C 2 * p₀
  have hW_id : Er * Aq - p₀ * Aq * Eq' = Wp * (Aq * Aq) := by
    have hdAr : Polynomial.derivative Ar =
        Polynomial.derivative p₀ * Aq + p₀ * Polynomial.derivative Aq := by
      rw [hAr_eq, Polynomial.derivative_mul]
    have hstep : Er * Aq - p₀ * Aq * Eq' =
        Polynomial.X ^ 2 * (Br * Aq - Ar * Bq) +
          (-Polynomial.X * Polynomial.derivative p₀ + Polynomial.C 2 * p₀) * (Aq * Aq) := by
      simp only [Er, Eq', hdAr, Nat.cast_succ, mul_add, mul_one, Polynomial.C_add]
      rw [hAr_eq]; ring
    rw [hstep, hBr_eq]; simp only [Wp]; ring
  have hWp_bound : Wp = 0 ∨ Wp.natDegree ≤ 2 := by
    by_cases hW0 : Wp = 0
    · exact Or.inl hW0
    · right
      have hLHS_ne : Er * Aq - p₀ * Aq * Eq' ≠ 0 := by
        rw [hW_id]; exact mul_ne_zero hW0 (mul_ne_zero hqT_ne hqT_ne)
      have hLHS_le : (Er * Aq - p₀ * Aq * Eq').natDegree ≤ 8 * m + 2 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · rcases z1Eval_diff_deg hr0_hom with h0 | hle
          · change Er = 0 at h0; simp [h0]
          · change Er.natDegree + 2 ≤ 4 * (m + 1) at hle
            exact le_trans (Polynomial.natDegree_mul_le) (by rw [hqT_deg]; omega)
        · rcases z1Eval_diff_deg hqT_hom with h0 | hle
          · change Eq' = 0 at h0; simp [h0]
          · change Eq'.natDegree + 2 ≤ 4 * m at hle
            have h1 : (p₀ * Aq).natDegree ≤ 4 + 4 * m :=
              le_trans Polynomial.natDegree_mul_le (by rw [hqT_deg]; omega)
            exact le_trans Polynomial.natDegree_mul_le (by omega)
      rw [hW_id, Polynomial.natDegree_mul hW0 (mul_ne_zero hqT_ne hqT_ne),
        Polynomial.natDegree_mul hqT_ne hqT_ne, hqT_deg] at hLHS_le
      omega
  have hWp_lt3 : Wp.natDegree < 3 := by
    rcases hWp_bound with h0 | hle
    · simp [h0]
    · omega
  have hWj : ∀ j : ℕ, 1 ≤ j → p₁.coeff j = ((j : ℂ)) * p₀.coeff (j + 2) := fun j hj => by
    have h0 : Wp.coeff (j + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [Wp, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul,
      Polynomial.coeff_C_mul] at h0
    have hxd : (Polynomial.X * Polynomial.derivative p₀).coeff (j + 2) =
        ((j + 2 : ℕ) : ℂ) * p₀.coeff (j + 2) := by
      rw [show j + 2 = (j + 1) + 1 by omega, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast; ring
    rw [hxd] at h0; push_cast at h0; linear_combination h0
  refine ⟨p₁.coeff 0, Polynomial.ext fun j => ?_⟩
  have hrhs : ∀ i : ℕ,
      (Polynomial.C (p₁.coeff 0) + Polynomial.C (p₀.coeff 3) * Polynomial.X +
        Polynomial.C (2 * p₀.coeff 4) * Polynomial.X ^ 2).coeff i =
      (if i = 0 then p₁.coeff 0 else 0) + (if i = 1 then p₀.coeff 3 else 0) +
        (if i = 2 then 2 * p₀.coeff 4 else 0) := fun i => by
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;> simp [h1, h2, eq_comm]
  rw [hrhs]
  match j with
  | 0 => simp
  | 1 => simpa using hWj 1 (by omega)
  | 2 => simpa using hWj 2 (by omega)
  | n + 3 =>
    simpa [Polynomial.coeff_eq_zero_of_natDegree_lt (p := p₀) (n := n + 5) (by omega)] using
      hWj (n + 3) (by omega)

theorem loc_cancel_transition {R : Type} [CommRing R] {S : Submonoid R}
    {r₀ qT x₀ x₁ r q : R} {w₁ r₁ w₀ : Localization S}
    (hqT : qT ∈ S) (hx₁ : x₁ ∈ S) (hq : q ∈ S)
    (hnum : r₀ * (x₁ * q) = x₀ * r * qT)
    (hw₁ : w₁ = Localization.mk r ⟨q, hq⟩)
    (hlin : w₁ = r₁ * w₀)
    (hcan : Localization.mk x₀ ⟨x₁, hx₁⟩ * r₁ = 1) :
    Localization.mk r₀ ⟨qT, hqT⟩ = w₀ := by
  have h1 : Localization.mk r₀ ⟨qT, hqT⟩ = Localization.mk x₀ ⟨x₁, hx₁⟩ * w₁ := by
    rw [hw₁, Localization.mk_mul]; exact loc_mk_eq hnum
  rw [h1, hlin, ← mul_assoc, hcan, one_mul]

theorem z1_inf_rep {n : ℕ} (t : twistAddSubgroup AZ1 n W1Z1) :
    ∃ (d : ℕ) (pr pq : PolyRing 5),
      pr.IsHomogeneous (d + n) ∧ pq.IsHomogeneous d ∧
      MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ) (veroneseMap pq) ≠ 0 ∧
      ∃ hq : Ideal.Quotient.mk IZ1.toIdeal pq ∈ primeComplOf etaZ1,
        t.1 ⟨etaZ1, etaZ1_mem_W1⟩ =
          Localization.mk (Ideal.Quotient.mk IZ1.toIdeal pr) ⟨_, hq⟩ := by
  have hj1 : MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ) (veroneseGen 1) ≠ 0 := by
    simp [veroneseGen]
  let pInfZ := rayPoint ![0, 1, 0] rayEval_ker_IZ0_inf hj1
  let pInfZ1 := ProjectiveSpectrum.comap tr01.1 tr01.2.down pInfZ
  have hinfW1 : pInfZ1 ∈ W1Z1 :=
    (comap_tr01_mem (MvPolynomial.X 1)).mpr
      ((mem_basicOpen_rayPoint (J := IZ0) _ _ hj1 (MvPolynomial.isHomogeneous_X ℂ 1)).mpr
        (by simp [veroneseMap, veroneseGen]))
  obtain ⟨d, r, q, hqp, hqη0, heq⟩ :=
    @isTwist_pullback_rep (PolyRing 5 ⧸ IZ0.toIdeal) (PolyRing 5 ⧸ IZ1.toIdeal) _ _ _ _
      AZ _ AZ1 _ tr01.1 tr01.2.down n W1Z1 t pInfZ etaZ hinfW1 etaZ1_mem_W1
      (fun V hV => etaZ_mem_of_infPoint_mem hj1 (W := V) hV)
  obtain ⟨pr, hpr, hpr_eq⟩ := quotGrading_exists r
  obtain ⟨pq, hpq, hpq_eq⟩ := quotGrading_exists q
  have hmap_pq : tr01.1 q.1 = Ideal.Quotient.mk IZ0.toIdeal pq :=
    (congrArg tr01.1 hpq_eq.symm).trans
      (thickening_tr01_mk veroneseIdeal conicForm conicForm_hom pq)
  have hqp0 : pInfZ ∈ ProjectiveSpectrum.basicOpen AZ (Ideal.Quotient.mk IZ0.toIdeal pq) :=
    hmap_pq ▸ hqp
  have hq_inf : MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ) (veroneseMap pq) ≠ 0 :=
    (mem_basicOpen_rayPoint (J := IZ0) _ _ hj1 hpq).mp hqp0
  have hqη : Ideal.Quotient.mk IZ1.toIdeal pq ∈ primeComplOf etaZ1 := hpq_eq.symm ▸ hqη0
  exact ⟨d, pr, pq, hpr, hpq, hq_inf, hqη, heq.trans (loc_mk_congr hpr_eq.symm hpq_eq.symm)⟩

theorem z1_qT_props {d k : ℕ} {pr pq : PolyRing 5}
    (hpr : pr.IsHomogeneous (d + (k + 1))) (hpq : pq.IsHomogeneous d)
    (hq_inf : MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ) (veroneseMap pq) ≠ 0) :
    (pq * MvPolynomial.X 1 ^ k).IsHomogeneous (d + k) ∧
    pr.IsHomogeneous (d + k + 1) ∧
    (z1Eval (pq * MvPolynomial.X 1 ^ k)).fst.natDegree = 4 * (d + k) ∧
    (z1Eval (pq * MvPolynomial.X 1 ^ k)).fst ≠ 0 ∧
    (pr * MvPolynomial.X 0 ^ k).IsHomogeneous ((d + k) + (k + 1)) ∧
    z1Eval (pr * MvPolynomial.X 0 ^ k) = z1Eval pr := by
  let qT : PolyRing 5 := pq * MvPolynomial.X 1 ^ k
  have hqT_hom : qT.IsHomogeneous (d + k) :=
    hpq.mul (by simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 6)).pow k)
  have hpr_hom : pr.IsHomogeneous (d + k + 1) := by
    rwa [show d + (k + 1) = d + k + 1 by omega] at hpr
  have hqT_inf : MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ) (veroneseMap qT) ≠ 0 := by
    simpa [qT, veroneseMap, veroneseGen] using hq_inf
  have hqT_deg : (z1Eval qT).fst.natDegree = 4 * (d + k) := by
    rw [z1Eval_fst]; exact zChartEval_natDegree_eq_of_inf hqT_hom hqT_inf
  have hqT_ne : (z1Eval qT).fst ≠ 0 := fun h0 => by
    by_cases hdk : d + k = 0
    · have hk0 : k = 0 := by omega
      have hd0 : d = 0 := by omega
      subst hk0 hd0
      obtain ⟨z, rfl⟩ := poly_hom_zero hpq
      have hz : z ≠ 0 := by simpa [qT, veroneseMap] using hqT_inf
      rw [z1Eval_fst] at h0; simp [qT, zChartEval, veroneseMap, hz] at h0
    · rw [h0, Polynomial.natDegree_zero] at hqT_deg; omega
  have hr0_hom : (pr * MvPolynomial.X 0 ^ k).IsHomogeneous ((d + k) + (k + 1)) := by
    have hm := hpr.mul ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 6)).pow k)
    rwa [show d + (k + 1) + 1 * k = (d + k) + (k + 1) by omega] at hm
  have hz1_r0 : z1Eval (pr * MvPolynomial.X 0 ^ k) = z1Eval pr := by
    simp [map_mul, map_pow, z1Eval, veroneseMap, veroneseGen, z1Vec]
  exact ⟨hqT_hom, hpr_hom, hqT_deg, hqT_ne, hr0_hom, hz1_r0⟩

theorem z1_shape_from_transition {k : ℕ} {w₀ w₁ : StalkLoc etaZ1} {p₀ p₁ : Polynomial ℂ}
    (hlin : w₁ = ((ratioRegSec IZ1 k).1 ⟨etaZ1, etaZ1_mem_W0⟩).val * w₀)
    (hp_spec : z1StalkHom w₀ =
      TrivSqZeroExt.inl (sVar ^ (2 * (k + 1)) * kToKS (algebraMap (Polynomial ℂ) K p₀)) +
        TrivSqZeroExt.inr (sVar ^ (2 * (k + 1)) * kToKS (algebraMap (Polynomial ℂ) K p₁)))
    {d : ℕ} {pr pq : PolyRing 5}
    (hpr : pr.IsHomogeneous (d + (k + 1))) (hpq : pq.IsHomogeneous d)
    (hq_inf : MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℂ) (veroneseMap pq) ≠ 0)
    (hqη : Ideal.Quotient.mk IZ1.toIdeal pq ∈ primeComplOf etaZ1)
    (hw₁ : w₁ = Localization.mk (Ideal.Quotient.mk IZ1.toIdeal pr) ⟨_, hqη⟩) :
    ∃ lam : ℂ, p₁ = Polynomial.C lam + Polynomial.C (p₀.coeff 3) * Polynomial.X +
      Polynomial.C (2 * p₀.coeff 4) * Polynomial.X ^ 2 := by
  obtain ⟨hqT_hom, hpr_hom, hqT_deg, hqT_ne, hr0_hom, hz1_r0⟩ := z1_qT_props hpr hpq hq_inf
  let qT : PolyRing 5 := pq * MvPolynomial.X 1 ^ k
  have hqT_mem : Ideal.Quotient.mk IZ1.toIdeal qT ∈ primeComplOf etaZ1 := by
    change zBigraded qT ≠ 0
    rw [zBigraded_hom hqT_hom, ne_eq, Polynomial.monomial_eq_zero_iff, ← z1Eval_fst]; exact hqT_ne
  have h1m : Ideal.Quotient.mk IZ1.toIdeal (MvPolynomial.X 1 ^ k) ∈ primeComplOf etaZ1 := by
    rw [map_pow]; exact (primeComplOf etaZ1).pow_mem etaZ1_mem_W1 k
  have hpoly : (pr * MvPolynomial.X 0 ^ k) * (MvPolynomial.X 1 ^ k * pq) =
      (MvPolynomial.X 0 ^ k * pr) * qT := by dsimp only [qT]; ring
  have hnum := congrArg (Ideal.Quotient.mk IZ1.toIdeal) hpoly
  simp only [RingHom.map_mul] at hnum
  have hdiv : Localization.mk (Ideal.Quotient.mk IZ1.toIdeal (pr * MvPolynomial.X 0 ^ k))
      ⟨_, hqT_mem⟩ = w₀ :=
    loc_cancel_transition hqT_mem h1m hqη hnum hw₁ hlin
      (ratioRegSec_cancel IZ1 k etaZ1 etaZ1_mem_W0 h1m)
  obtain ⟨heq0, heq1⟩ := dualKS_eq_extract
    ((z1StalkHom_mk_hom hr0_hom hqT_hom hqT_mem).symm.trans
      ((congrArg z1StalkHom hdiv).trans hp_spec))
  rw [hz1_r0] at heq0 heq1
  exact poly_shape_from_z1 hpr_hom hqT_hom hqT_deg hqT_ne heq0 heq1

theorem liftSndPoly_shape {k : ℕ}
    (Φ : twistSum AZ1 (lineSpec k).1 (lineSpec k).2 ⟶
      twistSum AZ1 (lineSpec (k + 1)).1 (lineSpec (k + 1)).2) :
    let p₀ := (liftSndPoly Φ).1.1
    let p₁ := (liftSndPoly Φ).1.2
    ∃ lam : ℂ, p₁ = Polynomial.C lam + Polynomial.C (p₀.coeff 3) * Polynomial.X +
      Polynomial.C (2 * p₀.coeff 4) * Polynomial.X ^ 2 :=
  let e0 : ∀ i : Fin 1, twistAddSubgroup AZ1 ((lineSpec k).2 i) W0Z1 :=
    fun _ => basisTwistSec (J := IZ1) 0 k
  let e1 : ∀ i : Fin 1, twistAddSubgroup AZ1 ((lineSpec k).2 i) W1Z1 :=
    fun _ => basisTwistSec (J := IZ1) 1 k
  have hlin := @twistHomApply_transition (PolyRing 5 ⧸ IZ1.toIdeal) _ _ AZ1 _
    (lineSpec k) (lineSpec (k + 1)) Φ W0Z1 W1Z1 (ratioRegSec IZ1 k) e0 e1
    (fun _ x => (ratioRegSec_mul_X0 IZ1 k ⟨x.1, x.2.1⟩).symm) 0 etaZ1 etaZ1_mem_W0 etaZ1_mem_W1
  Exists.elim (z1_inf_rep (twistHomApply Φ W1Z1 e1 0)) fun _ h1 =>
  Exists.elim h1 fun _ h2 => Exists.elim h2 fun _ h3 =>
  Exists.elim h3.2.2.2 fun hqη hw₁ =>
    z1_shape_from_transition hlin (liftSndPoly Φ).2 h3.1 h3.2.1 h3.2.2.1 hqη hw₁

/-! ### Section 5: Composition of lifted morphisms and final disproof -/

theorem mulLinear_isTwist {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] {k : ℕ}
    {U : Opens (ProjectiveSpectrum.top 𝒜)} (a : A) (ha : a ∈ 𝒜 1)
    (t : twistAddSubgroup 𝒜 k U) :
    IsLocallyTwistedFraction 𝒜 (k + 1) U
      (fun x => Localization.mk a ⟨1, (primeComplOf x.1).one_mem⟩ * t.1 x) := fun x => by
  obtain ⟨V, hxV, hVU, d, r, q, hq, heq⟩ := isTwistSec t x
  have hmem : a * r.1 ∈ 𝒜 (d + (k + 1)) := by
    have hm : a * r.1 ∈ 𝒜 (1 + (d + k)) := SetLike.GradedMul.mul_mem ha r.2
    rwa [show 1 + (d + k) = d + (k + 1) by omega] at hm
  refine ⟨V, hxV, hVU, d, ⟨a * r.1, hmem⟩, q, hq, fun y => ?_⟩
  dsimp only
  rw [heq y, Localization.mk_mul]
  exact loc_mk_congr rfl (one_mul _)

noncomputable def mulLinearHom {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] (k : ℕ) (a : A) (ha : a ∈ 𝒜 1) :
    twistSum 𝒜 (lineSpec k).1 (lineSpec k).2 ⟶
      twistSum 𝒜 (lineSpec (k + 1)).1 (lineSpec (k + 1)).2 where
  val :=
    { app := fun _ => ModuleCat.ofHom
        { toFun := fun s _ =>
            ⟨fun x => Localization.mk a ⟨1, (primeComplOf x.1).one_mem⟩ * (s 0).1 x,
              mulLinear_isTwist a ha (s 0)⟩
          map_add' := fun _ _ => funext fun _ => Subtype.ext (funext fun _ => mul_add _ _ _)
          map_smul' := fun _ _ => funext fun _ => Subtype.ext (funext fun _ =>
            mul_left_comm _ _ _) }
      naturality := fun _ => rfl }

noncomputable def mulFormHom {J : HomogeneousIdeal (polyGrading 5)} (k : ℕ)
    (f : PolyRing 5) (hf : f.IsHomogeneous 1) :
    twistSum (quotGrading J) (lineSpec k).1 (lineSpec k).2 ⟶
      twistSum (quotGrading J) (lineSpec (k + 1)).1 (lineSpec (k + 1)).2 :=
  mulLinearHom k (Ideal.Quotient.mk J.toIdeal f) (quot_mk_hom hf)

theorem dite_self_apply {ι : Type} [DecidableEq ι] {α : ι → Type} [∀ i, Zero (α i)]
    (i : ι) (a : α i) : (if h : i = i then h ▸ a else 0) = a := dif_pos rfl

theorem mulLinearHom_comp_eq {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    {a₁ b₁ a₂ b₂ : A} (ha₁ : a₁ ∈ 𝒜 1) (hb₁ : b₁ ∈ 𝒜 1)
    (ha₂ : a₂ ∈ 𝒜 1) (hb₂ : b₂ ∈ 𝒜 1) (heq : b₁ * a₁ = b₂ * a₂) :
    mulLinearHom (𝒜 := 𝒜) 0 a₁ ha₁ ≫ mulLinearHom (𝒜 := 𝒜) 1 b₁ hb₁ =
      mulLinearHom (𝒜 := 𝒜) 0 a₂ ha₂ ≫ mulLinearHom (𝒜 := 𝒜) 1 b₂ hb₂ :=
  SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => Subtype.ext (funext fun _ => by
      change Localization.mk b₁ ⟨1, _⟩ * (Localization.mk a₁ ⟨1, _⟩ * _) =
        Localization.mk b₂ ⟨1, _⟩ * (Localization.mk a₂ ⟨1, _⟩ * _)
      rw [← mul_assoc, ← mul_assoc, Localization.mk_mul, Localization.mk_mul, heq])))

theorem fin1_dite_zero {α : Fin 1 → Type} [∀ i, Zero (α i)] (b : α 0) :
    (fun i : Fin 1 => (if h : i = 0 then h ▸ b else 0 : α i)) =
      (fun i : Fin 1 => Subsingleton.elim 0 i ▸ b) :=
  funext fun i => by cases Subsingleton.elim i 0; rw [dif_pos rfl]

theorem twistHomApply_line_dite {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] {k m : ℕ}
    (φ : twistSum 𝒜 (lineSpec k).1 (lineSpec k).2 ⟶
      twistSum 𝒜 (lineSpec m).1 (lineSpec m).2)
    {U : Opens (ProjectiveSpectrum.top 𝒜)} (b : twistAddSubgroup 𝒜 k U) (x : U) :
    (twistHomApply φ U (fun _ : Fin 1 => b) 0).1 x =
      (twistHomApply φ U
        (fun i : Fin 1 =>
          (if h : i = 0 then h ▸ b else 0 : twistAddSubgroup 𝒜 ((lineSpec k).2 i) U)) 0).1 x :=
  have hd : (fun i : Fin 1 =>
      (if h : i = 0 then h ▸ b else 0 : twistAddSubgroup 𝒜 ((lineSpec k).2 i) U)) =
      (fun _ : Fin 1 => b) :=
    (fin1_dite_zero (α := fun i => twistAddSubgroup 𝒜 ((lineSpec k).2 i) U) b).trans
      (funext fun i => by cases Subsingleton.elim i 0; rfl)
  congrArg (fun u => (twistHomApply φ U u 0).1 x) hd.symm

theorem entryPolyZ_mulForm (k : ℕ) (f : PolyRing 5) (hf : f.IsHomogeneous 1) :
    entryPolyZ (mulFormHom (J := IZ0) k f hf) 0 0 = zChartEval false f := by
  have hsp : zStalkHom ((twistHomApply (mulFormHom (J := IZ0) k f hf) V0Z
        (fun _ : Fin 1 => basisTwistSec (J := IZ0) 0 k) 0).1 ⟨etaZ, etaZ_mem_V0⟩) =
      sVar ^ (2 * (k + 1)) *
        kToKS (algebraMap (Polynomial ℂ) K (entryPolyZ (mulFormHom (J := IZ0) k f hf) 0 0)) :=
    (congrArg zStalkHom
      (@twistHomApply_line_dite (PolyRing 5 ⧸ IZ0.toIdeal) _ _ AZ _ k (k + 1)
        (mulFormHom (J := IZ0) k f hf) V0Z (basisTwistSec (J := IZ0) 0 k)
        ⟨etaZ, etaZ_mem_V0⟩)).trans (entryPolyZ_spec (mulFormHom (J := IZ0) k f hf) 0 0)
  apply section_V0Z_poly_unique (k + 1) hsp
  have hval : (twistHomApply (mulFormHom (J := IZ0) k f hf) V0Z
        (fun _ : Fin 1 => basisTwistSec (J := IZ0) 0 k) 0).1 ⟨etaZ, etaZ_mem_V0⟩ =
      Localization.mk (Ideal.Quotient.mk IZ0.toIdeal (f * MvPolynomial.X 0 ^ k))
        ⟨Ideal.Quotient.mk IZ0.toIdeal 1, (primeComplOf etaZ).one_mem⟩ :=
    (Localization.mk_mul _ _ _ _).trans
      (loc_mk_congr (map_mul (Ideal.Quotient.mk IZ0.toIdeal) f (MvPolynomial.X 0 ^ k)).symm
        (one_mul _))
  rw [hval]
  have hfh : (f * MvPolynomial.X 0 ^ k).IsHomogeneous (0 + (k + 1)) := by
    have h1 := hf.mul ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 6)).pow k)
    rwa [show 1 + 1 * k = 0 + (k + 1) by omega] at h1
  exact (zStalkHom_mk_hom (d := 0) (n := k + 1) hfh (MvPolynomial.isHomogeneous_one (Fin 6) ℂ)
    (primeComplOf etaZ).one_mem).trans (by simp [zChartEval, veroneseMap, veroneseGen, zChartVec])

theorem mulFormHom_comp_eq {f₁ g₁ f₂ g₂ : PolyRing 5}
    (hf₁ : f₁.IsHomogeneous 1) (hg₁ : g₁.IsHomogeneous 1)
    (hf₂ : f₂.IsHomogeneous 1) (hg₂ : g₂.IsHomogeneous 1)
    (hrel : g₁ * f₁ - g₂ * f₂ ∈ IZ0.toIdeal) :
    mulFormHom (J := IZ0) 0 f₁ hf₁ ≫ mulFormHom (J := IZ0) 1 g₁ hg₁ =
      mulFormHom (J := IZ0) 0 f₂ hf₂ ≫ mulFormHom (J := IZ0) 1 g₂ hg₂ := by
  have heq : Ideal.Quotient.mk IZ0.toIdeal g₁ * Ideal.Quotient.mk IZ0.toIdeal f₁ =
      Ideal.Quotient.mk IZ0.toIdeal g₂ * Ideal.Quotient.mk IZ0.toIdeal f₂ := by
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq]; exact hrel
  exact mulLinearHom_comp_eq (quot_mk_hom hf₁) (quot_mk_hom hg₁)
    (quot_mk_hom hf₂) (quot_mk_hom hg₂) heq

theorem opens_map_basicOpen_le {A₁ A₂ : Type} [CommRing A₁] [Algebra ℂ A₁]
    [CommRing A₂] [Algebra ℂ A₂] {𝒜₁ : ℕ → Submodule ℂ A₁} [GradedAlgebra 𝒜₁]
    {𝒜₂ : ℕ → Submodule ℂ A₂} [GradedAlgebra 𝒜₂]
    (π : 𝒜₂ →+*ᵍ 𝒜₁)
    (hπ : HomogeneousIdeal.irrelevant 𝒜₁ ≤ (HomogeneousIdeal.irrelevant 𝒜₂).map π)
    (a₂ : A₂) (a₁ : A₁) (h : π a₂ = a₁) :
    (Opens.map (projComapHom π hπ)).obj (ProjectiveSpectrum.basicOpen 𝒜₂ a₂) ≤
      ProjectiveSpectrum.basicOpen 𝒜₁ a₁ :=
  h ▸ (fun _ hx => hx :
    (Opens.map (projComapHom π hπ)).obj (ProjectiveSpectrum.basicOpen 𝒜₂ a₂) ≤
      ProjectiveSpectrum.basicOpen 𝒜₁ (π a₂))

theorem compat_line_eval {A₁ A₂ : Type} [CommRing A₁] [Algebra ℂ A₁]
    [CommRing A₂] [Algebra ℂ A₂] {𝒜₁ : ℕ → Submodule ℂ A₁} [GradedAlgebra 𝒜₁]
    {𝒜₂ : ℕ → Submodule ℂ A₂} [GradedAlgebra 𝒜₂]
    (π : 𝒜₂ →+*ᵍ 𝒜₁)
    (hπ : HomogeneousIdeal.irrelevant 𝒜₁ ≤ (HomogeneousIdeal.irrelevant 𝒜₂).map π)
    {k : ℕ}
    (φ₀ : twistSum 𝒜₁ (lineSpec k).1 (lineSpec k).2 ⟶
      twistSum 𝒜₁ (lineSpec (k + 1)).1 (lineSpec (k + 1)).2)
    (φ₁ : twistSum 𝒜₂ (lineSpec k).1 (lineSpec k).2 ⟶
      twistSum 𝒜₂ (lineSpec (k + 1)).1 (lineSpec (k + 1)).2)
    {U₀ : Opens (ProjectiveSpectrum.top 𝒜₁)} {U₁ : Opens (ProjectiveSpectrum.top 𝒜₂)}
    (hle : (Opens.map (projComapHom π hπ)).obj U₁ ≤ U₀)
    (b₀ : twistAddSubgroup 𝒜₁ k U₀) (b₁ : twistAddSubgroup 𝒜₂ k U₁)
    (a₀ : A₁) (a₁ : A₂) (hmap : π a₁ = a₀)
    (hb₀ : ∀ x : U₀, b₀.1 x = Localization.mk a₀ ⟨1, (primeComplOf x.1).one_mem⟩)
    (hb₁ : ∀ y : U₁, b₁.1 y = Localization.mk a₁ ⟨1, (primeComplOf y.1).one_mem⟩)
    (hcompat : twistHomApply φ₀ ((Opens.map (projComapHom π hπ)).obj U₁)
        (restrictTwistSumSection π hπ (lineSpec k).1 (lineSpec k).2 U₁ (fun _ => b₁)) =
      restrictTwistSumSection π hπ (lineSpec (k + 1)).1 (lineSpec (k + 1)).2 U₁
        (twistHomApply φ₁ U₁ (fun _ => b₁)))
    {η : ProjectiveSpectrum 𝒜₁} (hη₁ : ProjectiveSpectrum.comap π hπ η ∈ U₁) :
    (twistHomApply φ₀ U₀ (fun _ : Fin 1 => b₀) 0).1 ⟨η, hle hη₁⟩ =
      stalkPullback π hπ η ((twistHomApply φ₁ U₁ (fun _ => b₁) 0).1 ⟨_, hη₁⟩) :=
  let U' : Opens (ProjectiveSpectrum.top 𝒜₁) := (Opens.map (projComapHom π hπ)).obj U₁
  have hres : restrictTwistSumSection π hπ (lineSpec k).1 (lineSpec k).2 U₁ (fun _ => b₁) =
      (fun _ : Fin 1 => restrictTwistSection 𝒜₁ k hle b₀) :=
    funext fun _ => Subtype.ext (funext fun x =>
      (congrArg (stalkPullback π hπ x.1)
        (hb₁ ⟨ProjectiveSpectrum.comap π hπ x.1, x.2⟩)).trans
        ((stalkPullback_mk_one π hπ x.1 a₁).trans
          ((loc_mk_congr hmap rfl).trans (hb₀ ⟨x.1, hle x.2⟩).symm)))
  (twistHomApply_res φ₀ hle (fun _ => b₀) 0 ⟨η, hη₁⟩).symm.trans
    ((congrArg (fun u => (twistHomApply φ₀ U' u 0).1 ⟨η, hη₁⟩) hres.symm).trans
      (congrArg (fun t => (t 0).1 ⟨η, hη₁⟩) hcompat))

theorem formal_compat_eval (I : HomogeneousIdeal (polyGrading 5))
    (h : PolyRing 5) (hh : h.IsHomogeneous 1) {k : ℕ}
    (Φ : FormalTwistHom I h hh (lineSpec k) (lineSpec (k + 1)))
    (η : ProjectiveSpectrum (quotGrading (thickeningIdeal I h hh 0)))
    (hη : ProjectiveSpectrum.comap (thickeningTransition I h hh (Nat.zero_le 1)).1
      (thickeningTransition I h hh (Nat.zero_le 1)).2.down η ∈
      ProjectiveSpectrum.basicOpen (quotGrading (thickeningIdeal I h hh 1))
        (Ideal.Quotient.mk (thickeningIdeal I h hh 1).toIdeal (MvPolynomial.X 0)))
    (hη0 : η ∈ ProjectiveSpectrum.basicOpen (quotGrading (thickeningIdeal I h hh 0))
      (Ideal.Quotient.mk (thickeningIdeal I h hh 0).toIdeal (MvPolynomial.X 0))) :
    let J0 := thickeningIdeal I h hh 0
    let J1 := thickeningIdeal I h hh 1
    let tr := thickeningTransition I h hh (Nat.zero_le 1)
    let U0 := ProjectiveSpectrum.basicOpen (quotGrading J0)
      (Ideal.Quotient.mk J0.toIdeal (MvPolynomial.X 0))
    let U1 := ProjectiveSpectrum.basicOpen (quotGrading J1)
      (Ideal.Quotient.mk J1.toIdeal (MvPolynomial.X 0))
    (twistHomApply (Φ.1 0) U0 (fun _ : Fin 1 => basisTwistSec (J := J0) 0 k) 0).1 ⟨η, hη0⟩ =
    stalkPullback tr.1 tr.2.down η
      ((twistHomApply (Φ.1 1) U1 (fun _ : Fin 1 => basisTwistSec (J := J1) 0 k) 0).1 ⟨_, hη⟩) :=
  let J0 := thickeningIdeal I h hh 0
  let J1 := thickeningIdeal I h hh 1
  let tr := thickeningTransition I h hh (Nat.zero_le 1)
  let U1 := ProjectiveSpectrum.basicOpen (quotGrading J1)
    (Ideal.Quotient.mk J1.toIdeal (MvPolynomial.X 0))
  compat_line_eval tr.1 tr.2.down (Φ.1 0) (Φ.1 1)
    (opens_map_basicOpen_le tr.1 tr.2.down
      (Ideal.Quotient.mk J1.toIdeal (MvPolynomial.X 0))
      (Ideal.Quotient.mk J0.toIdeal (MvPolynomial.X 0))
      (thickening_tr01_mk I h hh (MvPolynomial.X 0)))
    (basisTwistSec (J := J0) 0 k) (basisTwistSec (J := J1) 0 k)
    (Ideal.Quotient.mk J0.toIdeal (MvPolynomial.X 0 ^ k))
    (Ideal.Quotient.mk J1.toIdeal (MvPolynomial.X 0 ^ k))
    (thickening_tr01_mk I h hh (MvPolynomial.X 0 ^ k))
    (fun _ => rfl) (fun _ => rfl)
    (Φ.2 (Nat.zero_le 1) U1 (fun _ : Fin 1 => basisTwistSec (J := J1) 0 k)) hη

theorem dual_fst_eq_zStalk {m : ℕ} {w : StalkLoc etaZ1} {p q : Polynomial ℂ}
    (hw : z1StalkHom w =
      TrivSqZeroExt.inl (sVar ^ m * kToKS (algebraMap (Polynomial ℂ) K p)) +
        TrivSqZeroExt.inr (sVar ^ m * kToKS (algebraMap (Polynomial ℂ) K q))) :
    zStalkHom (stalkPullback tr01.1 tr01.2.down etaZ w) =
      sVar ^ m * kToKS (algebraMap (Polynomial ℂ) K p) := by
  rw [← z1StalkHom_fst, hw, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.fst_inr, add_zero]

theorem poly_eq_of_sVar_mul {m : ℕ} {p₁ p₂ : Polynomial ℂ}
    (h : sVar ^ m * kToKS (algebraMap (Polynomial ℂ) K p₁) =
      sVar ^ m * kToKS (algebraMap (Polynomial ℂ) K p₂)) : p₁ = p₂ :=
  IsFractionRing.injective (Polynomial ℂ) K
    (kToKS_injective (mul_left_cancel₀ (pow_ne_zero m sVar_ne_zero) h))

theorem entryPolyZ_line_spec {k : ℕ}
    (φ : twistSum AZ (lineSpec k).1 (lineSpec k).2 ⟶
      twistSum AZ (lineSpec (k + 1)).1 (lineSpec (k + 1)).2) :
    zStalkHom ((twistHomApply φ V0Z (fun _ : Fin 1 => basisTwistSec (J := IZ0) 0 k) 0).1
      ⟨etaZ, etaZ_mem_V0⟩) =
    sVar ^ (2 * (k + 1)) * kToKS (algebraMap (Polynomial ℂ) K (entryPolyZ φ 0 0)) :=
  (congrArg zStalkHom
    (@twistHomApply_line_dite (PolyRing 5 ⧸ IZ0.toIdeal) _ _ AZ _ k (k + 1) φ V0Z
      (basisTwistSec (J := IZ0) 0 k) ⟨etaZ, etaZ_mem_V0⟩)).trans
    (entryPolyZ_spec φ 0 0)

theorem liftSndPoly_fst {k : ℕ}
    (Φ : FormalTwistHom veroneseIdeal conicForm conicForm_hom (lineSpec k) (lineSpec (k + 1))) :
    (liftSndPoly (Φ.1 1)).1.1 = entryPolyZ (Φ.1 0) 0 0 :=
  have hev := formal_compat_eval veroneseIdeal conicForm conicForm_hom Φ
    etaZ etaZ1_mem_W0 etaZ_mem_V0
  poly_eq_of_sVar_mul ((dual_fst_eq_zStalk (liftSndPoly (Φ.1 1)).2).symm.trans
    ((congrArg zStalkHom hev.symm).trans (entryPolyZ_line_spec (Φ.1 0))))

theorem z1StalkHom_X0 :
    z1StalkHom (Localization.mk (Ideal.Quotient.mk IZ1.toIdeal (MvPolynomial.X 0))
      ⟨1, (primeComplOf etaZ1).one_mem⟩) = TrivSqZeroExt.inl (sVar ^ 2) := by
  have h0h : (MvPolynomial.X 0 : PolyRing 5).IsHomogeneous (0 + 1) := by
    simpa using MvPolynomial.isHomogeneous_X ℂ (0 : Fin 6)
  have h := z1StalkHom_mk_hom (d := 0) (n := 1) h0h (MvPolynomial.isHomogeneous_one (Fin 6) ℂ)
    (primeComplOf etaZ1).one_mem
  have hz : z1Eval (MvPolynomial.X 0) = 1 := by simp [z1Eval, veroneseMap, veroneseGen, z1Vec]
  have h1 : z1Eval 1 = 1 := map_one z1Eval
  rw [hz, h1] at h
  exact h.trans (by ext <;> simp)

theorem dualKS_cancel_sVar2 {z : DualNumber KS} {a b : KS}
    (h : z * TrivSqZeroExt.inl (sVar ^ 2) =
      TrivSqZeroExt.inl (sVar ^ 2 * a) + TrivSqZeroExt.inr (sVar ^ 2 * b)) :
    z = TrivSqZeroExt.inl a + TrivSqZeroExt.inr b := by
  have h1 : z.fst = a := mul_right_cancel₀ (pow_ne_zero 2 sVar_ne_zero) (by
    have hf := congrArg TrivSqZeroExt.fst h
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero] at hf
    exact hf.trans (mul_comm (sVar ^ 2) a))
  have h2 : z.snd = b := mul_right_cancel₀ (pow_ne_zero 2 sVar_ne_zero) (by
    have hs := congrArg TrivSqZeroExt.snd h
    rw [DualNumber.snd_mul] at hs
    simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inr, mul_zero, zero_add] at hs
    exact hs.trans (mul_comm (sVar ^ 2) b))
  ext
  · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, h1]
  · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, h2]

theorem dualKS_mul_snd (a₁ b₁ a₂ b₂ : Polynomial ℂ) :
    (((TrivSqZeroExt.inl (kToKS (algebraMap (Polynomial ℂ) K a₁)) +
        TrivSqZeroExt.inr (kToKS (algebraMap (Polynomial ℂ) K b₁)) : DualNumber KS) *
      (TrivSqZeroExt.inl (sVar ^ 4 * kToKS (algebraMap (Polynomial ℂ) K a₂)) +
        TrivSqZeroExt.inr (sVar ^ 4 * kToKS (algebraMap (Polynomial ℂ) K b₂)))).snd) =
    sVar ^ 4 * kToKS (algebraMap (Polynomial ℂ) K (a₁ * b₂ + b₁ * a₂)) := by
  rw [DualNumber.snd_mul]
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
    add_zero, zero_add, map_add, map_mul]
  ring

theorem line_comp_factor {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    (y0 : A) (hy0 : y0 ∈ 𝒜 1)
    (Φ : twistSum 𝒜 (lineSpec 0).1 (lineSpec 0).2 ⟶ twistSum 𝒜 (lineSpec 1).1 (lineSpec 1).2)
    (Ψ : twistSum 𝒜 (lineSpec 1).1 (lineSpec 1).2 ⟶ twistSum 𝒜 (lineSpec 2).1 (lineSpec 2).2)
    (b₀ : twistAddSubgroup 𝒜 0 (ProjectiveSpectrum.basicOpen 𝒜 y0))
    (b₁ : twistAddSubgroup 𝒜 1 (ProjectiveSpectrum.basicOpen 𝒜 y0))
    (y1 : A) (hy1 : y0 ^ 1 = y1)
    (hb₁ : ∀ x : ProjectiveSpectrum.basicOpen 𝒜 y0,
      b₁.1 x = Localization.mk y1 ⟨1, (primeComplOf x.1).one_mem⟩)
    (x : ProjectiveSpectrum.basicOpen 𝒜 y0) :
    ∃ u : StalkLoc x.1,
      (twistHomApply Φ (ProjectiveSpectrum.basicOpen 𝒜 y0) (fun _ => b₀) 0).1 x =
        u * Localization.mk y0 ⟨1, (primeComplOf x.1).one_mem⟩ ∧
      (twistHomApply (Φ ≫ Ψ) (ProjectiveSpectrum.basicOpen 𝒜 y0) (fun _ => b₀) 0).1 x =
        u * (twistHomApply Ψ (ProjectiveSpectrum.basicOpen 𝒜 y0) (fun _ => b₁) 0).1 x := by
  let U := ProjectiveSpectrum.basicOpen 𝒜 y0
  obtain ⟨c, hc⟩ := twistDivByLinear y0 hy0 1 (twistHomApply Φ U (fun _ => b₀) 0)
  have hs : twistHomApply Φ U (fun _ => b₀) 0 = twistSmul c b₁ :=
    Subtype.ext (funext fun z => (hc z).trans
      (congrArg ((c.1 z).val * ·) ((loc_mk_congr hy1 rfl).trans (hb₁ z).symm)))
  have h1 : twistHomApply Φ U (fun _ => b₀) = twistPiSmul c (fun _ => b₁) :=
    funext fun i => by fin_cases i; exact hs
  have h2 : twistHomApply (Φ ≫ Ψ) U (fun _ => b₀) =
      twistPiSmul c (twistHomApply Ψ U (fun _ => b₁)) := by
    change twistHomApply Ψ U (twistHomApply Φ U (fun _ => b₀)) = _
    rw [h1]; exact twistHomApply_smul Ψ U c (fun _ => b₁)
  refine ⟨(c.1 x).val, ?_, congrArg (fun t => (t 0).1 x) h2⟩
  simpa only [pow_one] using hc x

theorem z1StalkHom_cancel_X0 {u w : StalkLoc etaZ1} {p q : Polynomial ℂ}
    (hu : w = u * Localization.mk (Ideal.Quotient.mk IZ1.toIdeal (MvPolynomial.X 0))
      ⟨1, (primeComplOf etaZ1).one_mem⟩)
    (hw : z1StalkHom w =
      TrivSqZeroExt.inl (sVar ^ 2 * kToKS (algebraMap (Polynomial ℂ) K p)) +
        TrivSqZeroExt.inr (sVar ^ 2 * kToKS (algebraMap (Polynomial ℂ) K q))) :
    z1StalkHom u =
      TrivSqZeroExt.inl (kToKS (algebraMap (Polynomial ℂ) K p)) +
        TrivSqZeroExt.inr (kToKS (algebraMap (Polynomial ℂ) K q)) :=
  dualKS_cancel_sVar2 (by rw [← z1StalkHom_X0, ← RingHom.map_mul, ← hu]; exact hw)

theorem dualKS_comp_snd {w u v : StalkLoc etaZ1} {a₁ b₁ a₂ b₂ : Polynomial ℂ}
    (hw : w = u * v)
    (hu : z1StalkHom u =
      TrivSqZeroExt.inl (kToKS (algebraMap (Polynomial ℂ) K a₁)) +
        TrivSqZeroExt.inr (kToKS (algebraMap (Polynomial ℂ) K b₁)))
    (hv : z1StalkHom v =
      TrivSqZeroExt.inl (sVar ^ 4 * kToKS (algebraMap (Polynomial ℂ) K a₂)) +
        TrivSqZeroExt.inr (sVar ^ 4 * kToKS (algebraMap (Polynomial ℂ) K b₂))) :
    (z1StalkHom w).snd =
      sVar ^ 4 * kToKS (algebraMap (Polynomial ℂ) K (a₁ * b₂ + b₁ * a₂)) := by
  rw [hw, RingHom.map_mul, hu, hv]
  exact dualKS_mul_snd a₁ b₁ a₂ b₂

theorem liftSndPoly_comp_snd
    (Φ : twistSum AZ1 (lineSpec 0).1 (lineSpec 0).2 ⟶
      twistSum AZ1 (lineSpec 1).1 (lineSpec 1).2)
    (Ψ : twistSum AZ1 (lineSpec 1).1 (lineSpec 1).2 ⟶
      twistSum AZ1 (lineSpec 2).1 (lineSpec 2).2) :
    (z1StalkHom ((twistHomApply (Φ ≫ Ψ) W0Z1 (fun _ => basisTwistSec (J := IZ1) 0 0) 0).1
      ⟨etaZ1, etaZ1_mem_W0⟩)).snd =
    sVar ^ 4 * kToKS (algebraMap (Polynomial ℂ) K
      ((liftSndPoly Φ).1.1 * (liftSndPoly Ψ).1.2 +
        (liftSndPoly Φ).1.2 * (liftSndPoly Ψ).1.1)) :=
  Exists.elim
    (@line_comp_factor (PolyRing 5 ⧸ IZ1.toIdeal) _ _ AZ1 _
      (Ideal.Quotient.mk IZ1.toIdeal (MvPolynomial.X 0))
      (quot_mk_hom (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 6)))
      Φ Ψ (basisTwistSec (J := IZ1) 0 0) (basisTwistSec (J := IZ1) 0 1)
      (Ideal.Quotient.mk IZ1.toIdeal (MvPolynomial.X 0 ^ 1))
      (map_pow_one_symm (Ideal.Quotient.mk IZ1.toIdeal) (MvPolynomial.X 0))
      (fun _ => rfl) ⟨etaZ1, etaZ1_mem_W0⟩)
    (fun _ hu =>
      dualKS_comp_snd hu.2 (z1StalkHom_cancel_X0 hu.1 (liftSndPoly Φ).2) (liftSndPoly Ψ).2)

theorem section_nat_comm {C D : Type} [Category C] [Category D]
    (i : C ⥤ D) (res : D ⥤ C) (η : i ⋙ res ≅ 𝟭 C)
    {X Y : C} {X' Y' : D} (eX : i.obj X ≅ X') (eY : i.obj Y ≅ Y') (u : X ⟶ Y) :
    res.map (eX.inv ≫ i.map u ≫ eY.hom) ≫ ((res.mapIso eY).symm ≪≫ η.app Y).hom =
      ((res.mapIso eX).symm ≪≫ η.app X).hom ≫ u := by
  simp only [Functor.map_comp, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
  rw [← Category.assoc (res.map eY.hom), ← res.map_comp, eY.hom_inv_id, res.map_id,
    Category.id_comp]
  exact congrArg (res.map eX.inv ≫ ·) (η.hom.naturality u)

theorem no_five_forms_poly
    (P0 P1 : ∀ (f : PolyRing 5), f.IsHomogeneous 1 → Polynomial ℂ)
    (hshape0 : ∀ (f : PolyRing 5) (hf : f.IsHomogeneous 1),
      ∃ lam : ℂ, P0 f hf = Polynomial.C lam +
        Polynomial.C ((zChartEval false f).coeff 3) * Polynomial.X +
        Polynomial.C (2 * (zChartEval false f).coeff 4) * Polynomial.X ^ 2)
    (hshape1 : ∀ (g : PolyRing 5) (hg : g.IsHomogeneous 1),
      ∃ mu : ℂ, P1 g hg = Polynomial.C mu +
        Polynomial.C ((zChartEval false g).coeff 3) * Polynomial.X +
        Polynomial.C (2 * (zChartEval false g).coeff 4) * Polynomial.X ^ 2)
    (hrel_snd : ∀ {f₁ g₁ f₂ g₂ : PolyRing 5}
      (hf₁ : f₁.IsHomogeneous 1) (hg₁ : g₁.IsHomogeneous 1)
      (hf₂ : f₂.IsHomogeneous 1) (hg₂ : g₂.IsHomogeneous 1),
      g₁ * f₁ - g₂ * f₂ ∈ IZ0.toIdeal →
      zChartEval false f₁ * P1 g₁ hg₁ + P0 f₁ hf₁ * zChartEval false g₁ =
        zChartEval false f₂ * P1 g₂ hg₂ + P0 f₂ hf₂ * zChartEval false g₂) : False := by
  have hX : ∀ j : Fin 6, (MvPolynomial.X j : PolyRing 5).IsHomogeneous 1 :=
    fun j => MvPolynomial.isHomogeneous_X ℂ j
  have hev0 : zChartEval false (MvPolynomial.X 0) = 1 := by
    simp [zChartEval, veroneseMap, veroneseGen, zChartVec]
  have hev1 : zChartEval false (MvPolynomial.X 1) = Polynomial.X ^ 4 := by
    simp [zChartEval, veroneseMap, veroneseGen, zChartVec]; ring
  have hev2 : zChartEval false (MvPolynomial.X 2) = Polynomial.X ^ 2 := by
    simp [zChartEval, veroneseMap, veroneseGen, zChartVec]
  have hev4 : zChartEval false (MvPolynomial.X 4) = Polynomial.X := by
    simp [zChartEval, veroneseMap, veroneseGen, zChartVec]
  have hev5 : zChartEval false (MvPolynomial.X 5) = Polynomial.X ^ 3 := by
    simp [zChartEval, veroneseMap, veroneseGen, zChartVec]; ring
  obtain ⟨mu0, hmu0⟩ := hshape1 _ (hX 0)
  obtain ⟨lam1, hlam1⟩ := hshape0 _ (hX 1)
  obtain ⟨lam2, hlam2⟩ := hshape0 _ (hX 2)
  obtain ⟨mu2, hmu2⟩ := hshape1 _ (hX 2)
  obtain ⟨lam4, hlam4⟩ := hshape0 _ (hX 4)
  obtain ⟨mu4, hmu4⟩ := hshape1 _ (hX 4)
  obtain ⟨lam5, hlam5⟩ := hshape0 _ (hX 5)
  obtain ⟨mu5, hmu5⟩ := hshape1 _ (hX 5)
  rw [hev0] at hmu0; simp [Polynomial.coeff_one] at hmu0
  rw [hev2] at hlam2 hmu2; simp [Polynomial.coeff_X_pow] at hlam2 hmu2
  rw [hev4] at hlam4 hmu4; simp [Polynomial.coeff_X] at hlam4 hmu4
  rw [hev5] at hlam5 hmu5
  simp [Polynomial.coeff_X_pow] at hlam5 hmu5
  rw [hev1] at hlam1
  simp [Polynomial.coeff_X_pow] at hlam1
  have hr1 := hrel_snd (hX 2) (hX 0) (hX 4) (hX 4)
    (Ideal.mem_sup_left (by change veroneseMap _ = 0; simp [veroneseMap, veroneseGen]; ring))
  rw [hev2, hev0, hev4, hmu0, hlam2, hlam4, hmu4] at hr1
  have hr1' : Polynomial.C lam2 + Polynomial.C mu0 * Polynomial.X ^ 2 =
      Polynomial.C (mu4 + lam4) * Polynomial.X := by
    rw [Polynomial.C_add]; linear_combination hr1
  have hlam2_0 : lam2 = 0 := by
    simpa [add_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] using
      congrArg (fun p => p.coeff 0) hr1'
  have hmu0_0 : mu0 = 0 := by
    simpa [add_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] using
      congrArg (fun p => p.coeff 2) hr1'
  have hr2 := hrel_snd (hX 1) (hX 2) (hX 5) (hX 5)
    (Ideal.mem_sup_left (by change veroneseMap _ = 0; simp [veroneseMap, veroneseGen]; ring))
  rw [hev1, hev2, hev5, hlam1, hmu2, hlam5, hmu5] at hr2
  have hr2' : Polynomial.C lam1 * Polynomial.X ^ 2 + Polynomial.C mu2 * Polynomial.X ^ 4 =
      Polynomial.C (mu5 + lam5) * Polynomial.X ^ 3 := by
    rw [Polynomial.C_ofNat] at hr2
    rw [Polynomial.C_add]; linear_combination hr2
  have hlam1_0 : lam1 = 0 := by
    simpa [add_mul, Polynomial.coeff_X_pow] using congrArg (fun p => p.coeff 2) hr2'
  have hmu2_0 : mu2 = 0 := by
    simpa [add_mul, Polynomial.coeff_X_pow] using congrArg (fun p => p.coeff 4) hr2'
  have hr3_mem : (MvPolynomial.X 0 * MvPolynomial.X 1 -
      MvPolynomial.X 2 * MvPolynomial.X 2 : PolyRing 5) ∈ IZ0.toIdeal := by
    rw [show (MvPolynomial.X 0 * MvPolynomial.X 1 -
        MvPolynomial.X 2 * MvPolynomial.X 2 : PolyRing 5) =
        (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 3 ^ 2) +
          (MvPolynomial.X 3 + MvPolynomial.X 2) * conicForm by simp [conicForm]; ring]
    exact Submodule.add_mem _
      (Ideal.mem_sup_left (by change veroneseMap _ = 0; simp [veroneseMap, veroneseGen]; ring))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
  have hr3 := hrel_snd (hX 1) (hX 0) (hX 2) (hX 2) hr3_mem
  rw [hev1, hev0, hev2, hlam1, hmu0, hlam2, hmu2, hlam1_0, hmu0_0, hlam2_0, hmu2_0] at hr3
  simp only [map_zero, mul_zero, zero_add, mul_one] at hr3
  have h20 : (2 : ℂ) = 0 := by
    simpa [Polynomial.coeff_X_pow] using congrArg (fun p => p.coeff 2) hr3
  exact two_ne_zero h20

theorem rescale_shape {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) {q p₂ : Polynomial ℂ} {lam : ℂ}
    (h : p₂ = Polynomial.C lam +
      Polynomial.C ((Polynomial.C (α * β⁻¹) * q).coeff 3) * Polynomial.X +
      Polynomial.C (2 * (Polynomial.C (α * β⁻¹) * q).coeff 4) * Polynomial.X ^ 2) :
    ∃ lam' : ℂ, Polynomial.C (β * α⁻¹) * p₂ = Polynomial.C lam' +
      Polynomial.C (q.coeff 3) * Polynomial.X +
      Polynomial.C (2 * q.coeff 4) * Polynomial.X ^ 2 := by
  refine ⟨β * α⁻¹ * lam, ?_⟩
  have hc : (β * α⁻¹) * (α * β⁻¹) = 1 := by field_simp
  simp only [h, Polynomial.coeff_C_mul, mul_add, ← mul_assoc, ← Polynomial.C_mul]
  have h3 : β * α⁻¹ * α * β⁻¹ * q.coeff 3 = q.coeff 3 := by linear_combination q.coeff 3 * hc
  have h4 : β * α⁻¹ * 2 * α * β⁻¹ * q.coeff 4 = 2 * q.coeff 4 := by
    linear_combination 2 * q.coeff 4 * hc
  rw [h3, h4]

theorem rescale_rel_poly {α₀ α₁ α₂ : ℂ} (hα₀ : α₀ ≠ 0) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {q₁ r₁ q₂ r₂ a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : Polynomial ℂ}
    (h : a₁ * d₁ + b₁ * c₁ = a₂ * d₂ + b₂ * c₂)
    (ha₁ : a₁ = Polynomial.C (α₀ * α₁⁻¹) * q₁) (hc₁ : c₁ = Polynomial.C (α₁ * α₂⁻¹) * r₁)
    (ha₂ : a₂ = Polynomial.C (α₀ * α₁⁻¹) * q₂) (hc₂ : c₂ = Polynomial.C (α₁ * α₂⁻¹) * r₂) :
    q₁ * (Polynomial.C (α₂ * α₁⁻¹) * d₁) + (Polynomial.C (α₁ * α₀⁻¹) * b₁) * r₁ =
      q₂ * (Polynomial.C (α₂ * α₁⁻¹) * d₂) + (Polynomial.C (α₁ * α₀⁻¹) * b₂) * r₂ := by
  rw [ha₁, hc₁, ha₂, hc₂] at h
  have hsc := congrArg (Polynomial.C (α₂ * α₀⁻¹) * ·) h
  have hc1 : (α₂ * α₀⁻¹) * (α₀ * α₁⁻¹) = α₂ * α₁⁻¹ := by field_simp
  have hc0 : (α₂ * α₀⁻¹) * (α₁ * α₂⁻¹) = α₁ * α₀⁻¹ := by field_simp
  have hs : ∀ u v w z : Polynomial ℂ,
      Polynomial.C (α₂ * α₀⁻¹) *
        (Polynomial.C (α₀ * α₁⁻¹) * u * v + w * (Polynomial.C (α₁ * α₂⁻¹) * z)) =
      u * (Polynomial.C (α₂ * α₁⁻¹) * v) + (Polynomial.C (α₁ * α₀⁻¹) * w) * z :=
    fun u v w z => by
      calc Polynomial.C (α₂ * α₀⁻¹) *
            (Polynomial.C (α₀ * α₁⁻¹) * u * v + w * (Polynomial.C (α₁ * α₂⁻¹) * z))
          = (Polynomial.C (α₂ * α₀⁻¹) * Polynomial.C (α₀ * α₁⁻¹)) * u * v +
            (Polynomial.C (α₂ * α₀⁻¹) * Polynomial.C (α₁ * α₂⁻¹)) * w * z := by ring
        _ = _ := by rw [← Polynomial.C_mul, ← Polynomial.C_mul, hc1, hc0]; ring
  rwa [hs, hs] at hsc

theorem functor_conj_comp_eq {C D : Type} [Category C] [Category D] (i : C ⥤ D)
    {X₀ X₁ X₂ : C} {Y₀ Y₁ Y₂ : D}
    (e₀ : i.obj X₀ ≅ Y₀) (e₁ : i.obj X₁ ≅ Y₁) (e₂ : i.obj X₂ ≅ Y₂)
    {u₁ u₂ : X₀ ⟶ X₁} {v₁ v₂ : X₁ ⟶ X₂} (h : u₁ ≫ v₁ = u₂ ≫ v₂) :
    (e₀.inv ≫ i.map u₁ ≫ e₁.hom) ≫ (e₁.inv ≫ i.map v₁ ≫ e₂.hom) =
      (e₀.inv ≫ i.map u₂ ≫ e₁.hom) ≫ (e₁.inv ≫ i.map v₂ ≫ e₂.hom) := by
  have hs : ∀ (u : X₀ ⟶ X₁) (v : X₁ ⟶ X₂),
      (e₀.inv ≫ i.map u ≫ e₁.hom) ≫ (e₁.inv ≫ i.map v ≫ e₂.hom) =
        e₀.inv ≫ i.map (u ≫ v) ≫ e₂.hom := fun u v => by
    rw [i.map_comp]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hs, hs, h]

theorem entryPolyZ_normalized {k : ℕ} {α β : ℂ} (hβ : β ≠ 0)
    {φ : twistSum AZ (lineSpec k).1 (lineSpec k).2 ⟶
      twistSum AZ (lineSpec (k + 1)).1 (lineSpec (k + 1)).2}
    {e₀ : twistSum AZ (lineSpec k).1 (lineSpec k).2 ⟶ twistSum AZ (lineSpec k).1 (lineSpec k).2}
    {e₁ : twistSum AZ (lineSpec (k + 1)).1 (lineSpec (k + 1)).2 ⟶
      twistSum AZ (lineSpec (k + 1)).1 (lineSpec (k + 1)).2}
    (he₀ : entryPolyZ e₀ 0 0 = Polynomial.C α)
    (he₁ : entryPolyZ e₁ 0 0 = Polynomial.C β)
    {f : PolyRing 5} (hf : f.IsHomogeneous 1)
    (hcomm : φ ≫ e₁ = e₀ ≫ mulFormHom (J := IZ0) k f hf) :
    entryPolyZ φ 0 0 = Polynomial.C (α * β⁻¹) * zChartEval false f := by
  have hp := congrArg (fun ψ => entryPolyZ (E := lineSpec k) (F := lineSpec (k + 1)) ψ 0 0) hcomm
  have hpl : entryPolyZ (E := lineSpec k) (F := lineSpec (k + 1)) (φ ≫ e₁) 0 0 =
      entryPolyZ φ 0 0 * Polynomial.C β := by
    rw [entryPolyZ_comp, Fin.sum_univ_one, he₁]
  have hpr : entryPolyZ (E := lineSpec k) (F := lineSpec (k + 1))
      (e₀ ≫ mulFormHom (J := IZ0) k f hf) 0 0 =
      Polynomial.C α * zChartEval false f := by
    rw [entryPolyZ_comp, Fin.sum_univ_one, he₀, entryPolyZ_mulForm]
  apply mul_right_cancel₀ (Polynomial.C_ne_zero.mpr hβ)
  rw [hpl.symm.trans (hp.trans hpr), mul_assoc, mul_comm _ (Polynomial.C β),
    ← mul_assoc, ← Polynomial.C_mul, mul_assoc, inv_mul_cancel₀ hβ, mul_one]

noncomputable def lineComp02Ev
    (Ξ : twistSum AZ1 (lineSpec 0).1 (lineSpec 0).2 ⟶
      twistSum AZ1 (lineSpec 2).1 (lineSpec 2).2) : KS :=
  (z1StalkHom ((twistHomApply Ξ W0Z1
    (fun _ : Fin 1 => basisTwistSec (J := IZ1) 0 0) 0).1 ⟨etaZ1, etaZ1_mem_W0⟩)).snd

theorem lift_comp_snd_eq
    {Φ₁ Φ₂ : twistSum AZ1 (lineSpec 0).1 (lineSpec 0).2 ⟶
      twistSum AZ1 (lineSpec 1).1 (lineSpec 1).2}
    {Ψ₁ Ψ₂ : twistSum AZ1 (lineSpec 1).1 (lineSpec 1).2 ⟶
      twistSum AZ1 (lineSpec 2).1 (lineSpec 2).2}
    (h : Φ₁ ≫ Ψ₁ = Φ₂ ≫ Ψ₂) :
    (liftSndPoly Φ₁).1.1 * (liftSndPoly Ψ₁).1.2 + (liftSndPoly Φ₁).1.2 * (liftSndPoly Ψ₁).1.1 =
      (liftSndPoly Φ₂).1.1 * (liftSndPoly Ψ₂).1.2 + (liftSndPoly Φ₂).1.2 * (liftSndPoly Ψ₂).1.1 :=
  have h1 : lineComp02Ev (Φ₁ ≫ Ψ₁) = _ := liftSndPoly_comp_snd Φ₁ Ψ₁
  have h2 : lineComp02Ev (Φ₂ ≫ Ψ₂) = _ := liftSndPoly_comp_snd Φ₂ Ψ₂
  poly_eq_of_sVar_mul (h1.symm.trans ((congrArg lineComp02Ev h).trans h2))

theorem formal_obj_eq_line
    (i : TwistCat AZ ⥤ FormalTwistCat veroneseIdeal conicForm conicForm_hom)
    (η : i ⋙ resFunctor veroneseIdeal conicForm conicForm_hom ≅ 𝟭 (TwistCat AZ)) (n : ℕ) :
    i.obj ⟨lineSpec n⟩ = ⟨lineSpec n⟩ := by
  let eη := η.app ⟨lineSpec n⟩
  have hspec : (i.obj ⟨lineSpec n⟩).spec = lineSpec n :=
    eq_lineSpec_of_iso (E := (i.obj ⟨lineSpec n⟩).spec) (n := n)
      ⟨eη.hom, eη.inv, eη.hom_inv_id, eη.inv_hom_id⟩
  cases h : i.obj ⟨lineSpec n⟩
  rw [h] at hspec; subst hspec; rfl

theorem no_functorial_lift :
    ¬ ∃ i : TwistCat AZ ⥤ FormalTwistCat veroneseIdeal conicForm conicForm_hom,
        Nonempty (i ⋙ resFunctor veroneseIdeal conicForm conicForm_hom ≅ 𝟭 (TwistCat AZ)) := by
  rintro ⟨i, ⟨η⟩⟩
  let objZ (n : ℕ) : TwistCat AZ := ⟨lineSpec n⟩
  let objF (n : ℕ) : FormalTwistCat veroneseIdeal conicForm conicForm_hom := ⟨lineSpec n⟩
  let eF (n : ℕ) : i.obj (objZ n) ≅ objF n := eqToIso (formal_obj_eq_line i η n)
  let res := resFunctor veroneseIdeal conicForm conicForm_hom
  let eZ (n : ℕ) : objZ n ≅ objZ n := (res.mapIso (eF n)).symm ≪≫ η.app (objZ n)
  obtain ⟨α₀, hα₀, hα₀_eq⟩ :=
    end_lineSpec_scalar 0 ⟨(eZ 0).hom, (eZ 0).inv, (eZ 0).hom_inv_id, (eZ 0).inv_hom_id⟩
  obtain ⟨α₁, hα₁, hα₁_eq⟩ :=
    end_lineSpec_scalar 1 ⟨(eZ 1).hom, (eZ 1).inv, (eZ 1).hom_inv_id, (eZ 1).inv_hom_id⟩
  obtain ⟨α₂, hα₂, hα₂_eq⟩ :=
    end_lineSpec_scalar 2 ⟨(eZ 2).hom, (eZ 2).inv, (eZ 2).hom_inv_id, (eZ 2).inv_hom_id⟩
  let lift0 (f : PolyRing 5) (hf : f.IsHomogeneous 1) : objF 0 ⟶ objF 1 :=
    (eF 0).inv ≫ i.map (mulFormHom (J := IZ0) 0 f hf : objZ 0 ⟶ objZ 1) ≫ (eF 1).hom
  let lift1 (g : PolyRing 5) (hg : g.IsHomogeneous 1) : objF 1 ⟶ objF 2 :=
    (eF 1).inv ≫ i.map (mulFormHom (J := IZ0) 1 g hg : objZ 1 ⟶ objZ 2) ≫ (eF 2).hom
  have hnat0 : ∀ (f : PolyRing 5) (hf : f.IsHomogeneous 1),
      (liftSndPoly ((lift0 f hf).1 1)).1.1 =
        Polynomial.C (α₀ * α₁⁻¹) * zChartEval false f := fun f hf =>
    (liftSndPoly_fst (lift0 f hf)).trans (entryPolyZ_normalized hα₁ hα₀_eq hα₁_eq hf
      (section_nat_comm i res η (eF 0) (eF 1) (mulFormHom (J := IZ0) 0 f hf : objZ 0 ⟶ objZ 1)))
  have hnat1 : ∀ (g : PolyRing 5) (hg : g.IsHomogeneous 1),
      (liftSndPoly ((lift1 g hg).1 1)).1.1 =
        Polynomial.C (α₁ * α₂⁻¹) * zChartEval false g := fun g hg =>
    (liftSndPoly_fst (lift1 g hg)).trans (entryPolyZ_normalized hα₂ hα₁_eq hα₂_eq hg
      (section_nat_comm i res η (eF 1) (eF 2) (mulFormHom (J := IZ0) 1 g hg : objZ 1 ⟶ objZ 2)))
  refine no_five_forms_poly
    (fun f hf => Polynomial.C (α₁ * α₀⁻¹) * (liftSndPoly ((lift0 f hf).1 1)).1.2)
    (fun g hg => Polynomial.C (α₂ * α₁⁻¹) * (liftSndPoly ((lift1 g hg).1 1)).1.2)
    (fun f hf => Exists.elim (liftSndPoly_shape ((lift0 f hf).1 1)) fun _ h =>
      rescale_shape hα₀ hα₁ (hnat0 f hf ▸ h))
    (fun g hg => Exists.elim (liftSndPoly_shape ((lift1 g hg).1 1)) fun _ h =>
      rescale_shape hα₁ hα₂ (hnat1 g hg ▸ h))
    (fun hf₁ hg₁ hf₂ hg₂ hrel =>
      have hF : lift0 _ hf₁ ≫ lift1 _ hg₁ = lift0 _ hf₂ ≫ lift1 _ hg₂ :=
        functor_conj_comp_eq i (eF 0) (eF 1) (eF 2)
          (mulFormHom_comp_eq hf₁ hg₁ hf₂ hg₂ hrel :
            (mulFormHom (J := IZ0) 0 _ hf₁ : objZ 0 ⟶ objZ 1) ≫
              (mulFormHom (J := IZ0) 1 _ hg₁ : objZ 1 ⟶ objZ 2) =
            (mulFormHom (J := IZ0) 0 _ hf₂ : objZ 0 ⟶ objZ 1) ≫
              (mulFormHom (J := IZ0) 1 _ hg₂ : objZ 1 ⟶ objZ 2))
      rescale_rel_poly hα₀ hα₁ hα₂
        (lift_comp_snd_eq (congrFun (congrArg Subtype.val hF) 1))
        (hnat0 _ hf₁) (hnat1 _ hg₁) (hnat0 _ hf₂) (hnat1 _ hg₂))

theorem disproof_main : ¬ (type_of% @OMA.S_mo_380811.main) := fun h =>
  no_functorial_lift
    (h 5 veroneseIdeal veroneseIdeal_isPrime veronese_geom.1 veronese_geom.2.1 veronese_geom.2.2
      conicForm conicForm_hom conicForm_notMem conic_geom.1 conic_geom.2.1 conic_geom.2.2)

end Mo380811

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380811.main) :=
  Mo380811.disproof_main
