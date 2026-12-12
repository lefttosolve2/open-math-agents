import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1
import Mathlib

-- Reference: google-deepmind/formal-papers (PaperLib.RingTheory.CohenStructure.EqualChar)
-- Credit: @Oceanswave

/-!
# Equal-Characteristic `0` Cohen Structure Theorem with a System of Parameters

This file proves `OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1.H1`:
every complete Noetherian local domain `B` of characteristic `0` with residue field of
characteristic `0` admits a system of parameters `x : List B`, a coefficient field
`K = ResidueField B` of characteristic `0`, and a finite injective ring homomorphism
`φ : MvPowerSeries (Fin x.length) K →+* B` sending `X i` to `x[i]`.

## Proof outline

1. **System of parameters**: apply Krull's height theorem
   (`Ideal.exists_finset_card_eq_height_of_isNoetherianRing`) to `maximalIdeal B`.
2. **Coefficient field in characteristic `0`**: construct `ℚ →+* B` by inverting nonzero natural
   numbers in the local ring `B` (using `CharZero (ResidueField B)`), prove that every field
   extension of a characteristic `0` field is formally smooth via a separating transcendence basis,
   and lift `id : ResidueField B →ₐ[ℚ] ResidueField B` via
   `Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete`.
3. **Power series evaluation**: pass from `maximalIdeal B`-adic completeness to `I`-adic
   completeness for `I = Ideal.ofList x` (since `√I = 𝔪`), and construct `φ` via
   `MvPowerSeries.eval₂Hom`.
4. **Module-finiteness**: show `B ⧸ I` is finite over `K` from `B ⧸ √I ≃ K`, then lift finite
   generation from `B ⧸ I` to `B` by complete Nakayama (`surjective_of_mkQ_comp_surjective`).
5. **Injectivity**: compute `ringKrullDim (MvPowerSeries (Fin d) K) = d = ringKrullDim B` and
   deduce `Function.Injective φ` from incomparability for integral extensions.
-/

namespace CohenStructureEqualCharZero

open IsLocalRing

/- ### Section 1: Existence of a system of parameters -/

private theorem exists_isSystemOfParameters (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : ∃ rs : List R, IsLocalRing.IsSystemOfParameters R rs := by
  obtain ⟨s, hmin, hcard⟩ := (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing
  refine ⟨s.toList, ?_, ?_⟩
  · rw [Finset.length_toList, ← maximalIdeal_height_eq_ringKrullDim, ← hcard]
    rfl
  · have hspan : Ideal.ofList s.toList = Ideal.span (s : Set R) :=
      congrArg Ideal.span (Set.ext fun _ ↦ Finset.mem_toList)
    rw [hspan]
    refine le_antisymm
      ((maximalIdeal.isMaximal R).isPrime.isRadical.radical_le_iff.mpr hmin.1.2) ?_
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun J ⟨hIJ, hJp⟩ ↦ hmin.2 ⟨hJp, hIJ⟩ (le_maximalIdeal hJp.ne_top)

/- ### Section 2: Rational base map, formal smoothness in characteristic `0`, and coefficient fields -/

section CoefficientField

private noncomputable def ratHomOfCharZeroResidue (R : Type*) [CommRing R] [IsLocalRing R]
    [CharZero (ResidueField R)] : ℚ →+* R := by
  classical
  have hunit_nat : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R) := fun n hn ↦ by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact Nat.cast_ne_zero.mpr hn
  let invDen (q : ℚ) : R := ((hunit_nat q.den q.den_nz).unit⁻¹ : Rˣ)
  have hmul_den : ∀ q : ℚ, ((q.num : R) * invDen q) * (q.den : R) = (q.num : R) := fun q ↦ by
    dsimp only [invDen]
    rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  exact
    { toFun := fun q ↦ (q.num : R) * invDen q
      map_one' := by simp [invDen]
      map_zero' := by simp
      map_mul' q₁ q₂ := by
        have hu : IsUnit ((q₁.den : R) * q₂.den * (q₁ * q₂).den) :=
          ((hunit_nat _ q₁.den_nz).mul (hunit_nat _ q₂.den_nz)).mul
            (hunit_nat _ (q₁ * q₂).den_nz)
        apply hu.mul_right_cancel
        have hint : ((q₁ * q₂).num : ℤ) * q₁.den * q₂.den =
            q₁.num * q₂.num * (q₁ * q₂).den := by
          apply Int.cast_injective (α := ℚ)
          push_cast
          have h1 := Rat.mul_den_eq_num (q := q₁)
          have h2 := Rat.mul_den_eq_num (q := q₂)
          have h3 := Rat.mul_den_eq_num (q := q₁ * q₂)
          calc ((q₁ * q₂).num : ℚ) * q₁.den * q₂.den
              = ((q₁ * q₂ : ℚ) * (q₁ * q₂).den) * q₁.den * q₂.den := by rw [h3]
            _ = (q₁ * q₁.den) * (q₂ * q₂.den) * (q₁ * q₂).den := by ring
            _ = (q₁.num : ℚ) * q₂.num * (q₁ * q₂).den := by rw [h1, h2]
        have hcast := congrArg (Int.cast (R := R)) hint
        push_cast at hcast
        calc ((q₁ * q₂).num : R) * invDen (q₁ * q₂) *
              ((q₁.den : R) * q₂.den * (q₁ * q₂).den)
            = (((q₁ * q₂).num : R) * invDen (q₁ * q₂) * (q₁ * q₂).den) *
                (q₁.den : R) * q₂.den := by ring
          _ = ((q₁ * q₂).num : R) * (q₁.den : R) * q₂.den := by rw [hmul_den]
          _ = (q₁.num : R) * q₂.num * (q₁ * q₂).den := hcast
          _ = ((q₁.num : R) * invDen q₁ * (q₁.den : R)) *
                ((q₂.num : R) * invDen q₂ * (q₂.den : R)) * (q₁ * q₂).den := by
              rw [hmul_den, hmul_den]
          _ = (q₁.num : R) * invDen q₁ * ((q₂.num : R) * invDen q₂) *
                ((q₁.den : R) * q₂.den * (q₁ * q₂).den) := by ring
      map_add' q₁ q₂ := by
        have hu : IsUnit ((q₁.den : R) * q₂.den * (q₁ + q₂).den) :=
          ((hunit_nat _ q₁.den_nz).mul (hunit_nat _ q₂.den_nz)).mul
            (hunit_nat _ (q₁ + q₂).den_nz)
        apply hu.mul_right_cancel
        have hint : ((q₁ + q₂).num : ℤ) * q₁.den * q₂.den =
            (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den := by
          apply Int.cast_injective (α := ℚ)
          push_cast
          have h1 := Rat.mul_den_eq_num (q := q₁)
          have h2 := Rat.mul_den_eq_num (q := q₂)
          have h3 := Rat.mul_den_eq_num (q := q₁ + q₂)
          calc ((q₁ + q₂).num : ℚ) * q₁.den * q₂.den
              = ((q₁ + q₂ : ℚ) * (q₁ + q₂).den) * q₁.den * q₂.den := by rw [h3]
            _ = (q₁ * q₁.den * q₂.den + q₂ * q₂.den * q₁.den) *
                  (q₁ + q₂).den := by ring
            _ = (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den := by rw [h1, h2]
        have hcast := congrArg (Int.cast (R := R)) hint
        push_cast at hcast
        calc ((q₁ + q₂).num : R) * invDen (q₁ + q₂) *
              ((q₁.den : R) * q₂.den * (q₁ + q₂).den)
            = (((q₁ + q₂).num : R) * invDen (q₁ + q₂) * (q₁ + q₂).den) *
                (q₁.den : R) * q₂.den := by ring
          _ = ((q₁ + q₂).num : R) * (q₁.den : R) * q₂.den := by rw [hmul_den]
          _ = (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den := hcast
          _ = (((q₁.num : R) * invDen q₁ * (q₁.den : R)) * q₂.den +
                ((q₂.num : R) * invDen q₂ * (q₂.den : R)) * q₁.den) *
                  (q₁ + q₂).den := by
              rw [hmul_den, hmul_den]
          _ = ((q₁.num : R) * invDen q₁ + (q₂.num : R) * invDen q₂) *
                ((q₁.den : R) * q₂.den * (q₁ + q₂).den) := by ring }

private theorem formallySmooth_of_charZero {K L : Type*} [Field K] [Field L]
    [Algebra K L] [CharZero K] : Algebra.FormallySmooth K L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap K L).injective
  have := Algebra.IsAlgebraic.isSeparable_of_perfectField
    (K := IntermediateField.adjoin K (Set.range ((↑) : s → L))) (L := L)
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

private theorem exists_residueFieldSection_of_charZero_field (k R : Type*) [Field k] [CharZero k]
    [CommRing R] [IsLocalRing R] [Algebra k R] [IsAdicComplete (maximalIdeal R) R] :
    ∃ s : ResidueField R →+* R, ∀ a, residue R (s a) = a := by
  have _ : Algebra.FormallySmooth k (ResidueField R) := formallySmooth_of_charZero
  obtain ⟨s, hs⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (R := k) (I := maximalIdeal R) (AlgHom.id k (ResidueField R))
  exact ⟨s.toRingHom, fun a ↦ AlgHom.congr_fun hs a⟩

private theorem exists_residueFieldSection_charZero (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [CharZero (ResidueField R)] :
    ∃ s : ResidueField R →+* R, ∀ a, residue R (s a) = a := by
  let _ : Algebra ℚ R := (ratHomOfCharZeroResidue R).toAlgebra
  exact exists_residueFieldSection_of_charZero_field ℚ R

end CoefficientField

/- ### Section 3: Cofinal adic completeness and power series evaluation -/

section AdicAndEval

private lemma smul_pow_le_smul_pow {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I J : Ideal R} (hIJ : I ≤ J) (n : ℕ) :
    (I ^ n • (⊤ : Submodule R M)) ≤ J ^ n • ⊤ :=
  Submodule.smul_mono (Ideal.pow_right_mono hIJ n) le_rfl

private lemma smul_pow_mul_le_smul_pow {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I J : Ideal R} {k : ℕ} (hJI : J ^ k ≤ I) (n : ℕ) :
    (J ^ (k * n) • (⊤ : Submodule R M)) ≤ I ^ n • ⊤ := by
  rw [pow_mul]
  exact Submodule.smul_mono (Ideal.pow_right_mono hJI n) le_rfl

private theorem isHausdorff_iff_of_le_of_pow_le {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {I J : Ideal R} {k : ℕ} (_hk : k ≠ 0) (hIJ : I ≤ J) (hJI : J ^ k ≤ I) :
    IsHausdorff I M ↔ IsHausdorff J M := by
  refine ⟨fun hI ↦ ⟨fun m hm ↦ ?_⟩, fun hJ ↦ ⟨fun m hm ↦ ?_⟩⟩
  · refine hI.haus m fun n ↦ SModEq.mono (smul_pow_mul_le_smul_pow hJI n) (hm (k * n))
  · refine hJ.haus m fun n ↦ SModEq.mono (smul_pow_le_smul_pow hIJ n) (hm n)

private theorem isPrecomplete_iff_of_le_of_pow_le {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {I J : Ideal R} {k : ℕ} (hk : k ≠ 0) (hIJ : I ≤ J) (hJI : J ^ k ≤ I) :
    IsPrecomplete I M ↔ IsPrecomplete J M := by
  refine ⟨fun hI ↦ ⟨fun f hf ↦ ?_⟩, fun hJ ↦ ⟨fun f hf ↦ ?_⟩⟩
  · have hg : ∀ {m n}, m ≤ n → f (k * m) ≡ f (k * n) [SMOD (I ^ m • ⊤ : Submodule R M)] :=
      fun {m n} hmn ↦ SModEq.mono (smul_pow_mul_le_smul_pow hJI m)
        (hf (Nat.mul_le_mul_left k hmn))
    obtain ⟨L, hL⟩ := hI.prec (f := fun n ↦ f (k * n)) hg
    refine ⟨L, fun n ↦ ?_⟩
    have hkn : n ≤ k * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hk)
    exact (hf hkn).trans (SModEq.mono (smul_pow_le_smul_pow hIJ n) (hL n))
  · have hfJ : ∀ {m n}, m ≤ n → f m ≡ f n [SMOD (J ^ m • ⊤ : Submodule R M)] :=
      fun {m n} hmn ↦ SModEq.mono (smul_pow_le_smul_pow hIJ m) (hf hmn)
    obtain ⟨L, hL⟩ := hJ.prec (f := f) hfJ
    refine ⟨L, fun n ↦ ?_⟩
    have hkn : n ≤ k * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hk)
    exact (hf hkn).trans (SModEq.mono (smul_pow_mul_le_smul_pow hJI n) (hL (k * n)))

private theorem isAdicComplete_iff_of_le_of_pow_le {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {I J : Ideal R} {k : ℕ} (hk : k ≠ 0) (hIJ : I ≤ J) (hJI : J ^ k ≤ I) :
    IsAdicComplete I M ↔ IsAdicComplete J M := by
  rw [isAdicComplete_iff, isAdicComplete_iff, isHausdorff_iff_of_le_of_pow_le hk hIJ hJI,
    isPrecomplete_iff_of_le_of_pow_le hk hIJ hJI]

private lemma isAdicComplete_of_radical_eq_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] {I : Ideal R}
    (hle : I ≤ maximalIdeal R) (hrad : I.radical = maximalIdeal R) :
    IsAdicComplete I R := by
  obtain ⟨N₁, hN₁⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad.ge
    (IsNoetherian.noetherian (maximalIdeal R))
  have hpow : maximalIdeal R ^ max N₁ 1 ≤ I :=
    (Ideal.pow_le_pow_right (le_max_left N₁ 1)).trans hN₁
  have hk : max N₁ 1 ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₁ 1))
  exact (isAdicComplete_iff_of_le_of_pow_le (R := R) (M := R) hk hle hpow).mpr ‹_›

private lemma isTopologicallyNilpotent_of_mem_isAdic {R : Type*} [CommRing R] [TopologicalSpace R]
    {I : Ideal R} (hI : IsAdic I) {a : R} (ha : a ∈ I) : IsTopologicallyNilpotent a := by
  rw [IsTopologicallyNilpotent, hI.hasBasis_nhds_zero.tendsto_right_iff]
  intro n _
  refine Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩
  exact Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow ha m)

private lemma hasEval_of_mem_isAdic {σ R : Type*} [Finite σ] [CommRing R] [TopologicalSpace R]
    {I : Ideal R} (hI : IsAdic I) {a : σ → R} (ha : ∀ i, a i ∈ I) :
    MvPowerSeries.HasEval a where
  hpow i := isTopologicallyNilpotent_of_mem_isAdic hI (ha i)
  tendsto_zero := by simp [Filter.cofinite_eq_bot]

private theorem exists_ringHom_mvPowerSeries_of_isAdicComplete {σ A R : Type*} [Finite σ]
    [CommRing A] [CommRing R] {I : Ideal R} [IsAdicComplete I R] (s : A →+* R) (x : σ → R)
    (hx : ∀ i, x i ∈ I) :
    ∃ φ : MvPowerSeries σ A →+* R,
      φ.comp MvPowerSeries.C = s ∧ ∀ i, φ (MvPowerSeries.X i) = x i := by
  let _ : WithIdeal R := ⟨I⟩
  let _ : UniformSpace A := ⊥
  have hI : IsAdic I := rfl
  obtain ⟨_, _⟩ := hI.isAdicComplete_iff.mp ‹_›
  have hs' : Continuous s := continuous_of_discreteTopology
  have ha : MvPowerSeries.HasEval x := hasEval_of_mem_isAdic hI hx
  refine ⟨MvPowerSeries.eval₂Hom hs' ha, ?_, fun i ↦ ?_⟩
  · ext a
    simp [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_C]
  · simp [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X]

end AdicAndEval

/- ### Section 4: Module-finiteness via complete Nakayama -/

section ModuleFinite

private lemma isPrecomplete_pi {R : Type*} [CommRing R] (I : Ideal R) {ι : Type*}
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [Finite ι]
    [∀ i, IsPrecomplete I (M i)] : IsPrecomplete I (∀ i, M i) := by
  classical
  have := Fintype.ofFinite ι
  refine (AdicCompletion.of_surjective_iff).mp fun y ↦ ?_
  choose x hx using fun j ↦ AdicCompletion.of_surjective I (M j) (AdicCompletion.pi I M y j)
  refine ⟨x, (AdicCompletion.piEquivOfFintype I M).injective (_root_.funext fun j ↦ ?_)⟩
  have hpi : ∀ z, AdicCompletion.pi I M (AdicCompletion.of I (∀ i, M i) z) j =
      AdicCompletion.of I (M j) (z j) := fun z ↦ by
    simp [AdicCompletion.pi, AdicCompletion.map_of]
  rw [AdicCompletion.piEquivOfFintype_apply, AdicCompletion.piEquivOfFintype_apply, hpi, hx]

private lemma isHausdorff_comap_of_isAdicComplete {A R : Type*} [CommRing A] [CommRing R]
    (φ : A →+* R) {I_A : Ideal A} {I : Ideal R} (hmap : I_A.map φ = I) [IsAdicComplete I R] :
    let _ : Algebra A R := φ.toAlgebra
    IsHausdorff I_A R := by
  let _ : Algebra A R := φ.toAlgebra
  have hh : IsHausdorff I R := IsAdicComplete.toIsHausdorff
  refine IsHausdorff.mk fun r hr ↦ hh.haus' r fun n ↦ ?_
  have hrn := hr n
  rw [SModEq.zero] at hrn ⊢
  change r ∈ I_A ^ n • (⊤ : Submodule A R) at hrn
  rw [Ideal.smul_top_eq_map, show Ideal.map (algebraMap A R) (I_A ^ n) = (I_A ^ n).map φ from rfl,
    Ideal.map_pow, hmap] at hrn
  change r ∈ I ^ n • (⊤ : Submodule R R)
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  exact hrn

private lemma moduleFinite_quotient_of_radical {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (I : Ideal A) (hI : (nilradical (A ⧸ I)).FG)
    [Module.Finite R (A ⧸ I.radical)] : Module.Finite R (A ⧸ I) := by
  have hrad : I.radical.map (Ideal.Quotient.mk I) = nilradical (A ⧸ I) := by
    rw [Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective Ideal.mk_ker.le,
      Ideal.map_quotient_self, nilradical, Submodule.zero_eq_bot]
  have hker : RingHom.ker (Ideal.Quotient.factorₐ R I.le_radical) = nilradical (A ⧸ I) := by
    rw [← RingHom.ker_coe_toRingHom, Ideal.Quotient.coe_factorₐ, Ideal.Quotient.factor_ker, hrad]
  exact Module.finite_of_surjective_of_ker_le_nilradical _
    (Ideal.Quotient.factor_surjective I.le_radical) hker.le (hker ▸ hI)

private lemma exists_fin_quotient_gen_over_residue {R k : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Field k] (s : k →+* R)
    (hs : ∀ a : ResidueField R, ∃ c : k, IsLocalRing.residue R (s c) = a)
    {I : Ideal R} (_hle : I ≤ maximalIdeal R) (hrad : I.radical = maximalIdeal R) :
    ∃ (m : ℕ) (e : Fin m → R),
      ∀ r : R, ∃ c : Fin m → k, r - ∑ j, s (c j) * e j ∈ I := by
  let _ : Algebra k R := s.toAlgebra
  have hsurj_rad : Function.Surjective (Algebra.linearMap k (R ⧸ I.radical)) := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := hs (IsLocalRing.residue R r)
    refine ⟨c, ?_⟩
    change Ideal.Quotient.mk I.radical (s c) = Ideal.Quotient.mk I.radical r
    rw [Ideal.Quotient.eq, hrad, ← Ideal.Quotient.eq_zero_iff_mem]
    change IsLocalRing.residue R (s c - r) = 0
    rw [map_sub, hc, sub_self]
  have hfin_rad : Module.Finite k (R ⧸ I.radical) :=
    Module.Finite.of_surjective (Algebra.linearMap k (R ⧸ I.radical)) hsurj_rad
  have hnoeth_q : IsNoetherianRing (R ⧸ I) := inferInstance
  have hnil_fg : (nilradical (R ⧸ I)).FG := IsNoetherian.noetherian _
  have hfin_I : Module.Finite k (R ⧸ I) := moduleFinite_quotient_of_radical I hnil_fg
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' k (R ⧸ I)
  choose e he using fun j : Fin m ↦ Ideal.Quotient.mk_surjective (f (Pi.single j 1))
  refine ⟨m, e, fun r ↦ ?_⟩
  obtain ⟨c, hc⟩ := hf (Ideal.Quotient.mk I r)
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have hc_sum : c = ∑ j : Fin m, c j • Pi.single j (1 : k) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hc]
  conv_lhs => rw [hc_sum, map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ← he j]
  change c j • Ideal.Quotient.mk I (e j) = Ideal.Quotient.mk I (s (c j) * e j)
  rw [map_mul, Algebra.smul_def]
  rfl

private theorem moduleFinite_mvPowerSeries_of_eval_of_radical_eq_maximalIdeal
    {R k : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [Field k] {d : ℕ}
    (s : k →+* R) (hs : ∀ a : ResidueField R, ∃ c : k, IsLocalRing.residue R (s c) = a)
    (x : Fin d → R) (hx_mem : ∀ i, x i ∈ maximalIdeal R)
    (hx_rad : (Ideal.span (Set.range x)).radical = maximalIdeal R)
    (φ : MvPowerSeries (Fin d) k →+* R)
    (hφ_C : φ.comp MvPowerSeries.C = s) (hφ_X : ∀ i, φ (MvPowerSeries.X i) = x i) :
    RingHom.Finite φ := by
  let A := MvPowerSeries (Fin d) k
  let _ : Algebra A R := φ.toAlgebra
  let I : Ideal R := Ideal.span (Set.range x)
  have hle : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.range_subset_iff.mpr hx_mem)
  have hcomp_I : IsAdicComplete I R :=
    isAdicComplete_of_radical_eq_maximalIdeal hle hx_rad
  let I_A : Ideal A := Ideal.span (Set.range (MvPowerSeries.X : Fin d → A))
  have hmap : I_A.map φ = I := by
    rw [Ideal.map_span, ← Set.range_comp]
    exact congrArg Ideal.span (congrArg Set.range (funext hφ_X))
  have hhaus : IsHausdorff I_A R := isHausdorff_comap_of_isAdicComplete φ hmap
  have hprec_A : IsPrecomplete I_A A := IsAdicComplete.toIsPrecomplete
  obtain ⟨m, e, he⟩ := exists_fin_quotient_gen_over_residue s hs hle hx_rad
  have hprec_pi : IsPrecomplete I_A (Fin m → A) := isPrecomplete_pi I_A (fun _ : Fin m ↦ A)
  let g : (Fin m → A) →ₗ[A] R := Fintype.linearCombination A e
  have hsurj_mkQ :
      Function.Surjective ((Submodule.mkQ (I_A • (⊤ : Submodule A R))).comp g) := by
    intro q
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨c, hc⟩ := he r
    refine ⟨fun j ↦ MvPowerSeries.C (c j), ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hgv : g (fun j ↦ MvPowerSeries.C (c j)) = ∑ j : Fin m, s (c j) * e j := by
      simp only [g, Fintype.linearCombination_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change φ (MvPowerSeries.C (c j)) * e j = s (c j) * e j
      rw [← RingHom.comp_apply φ MvPowerSeries.C (c j), hφ_C]
    rw [Ideal.smul_top_eq_map,
      show Ideal.map (algebraMap A R) I_A = I_A.map φ from rfl, hmap]
    change g (fun j ↦ MvPowerSeries.C (c j)) - r ∈ I
    rw [hgv, ← neg_mem_iff, neg_sub]
    exact hc
  exact Module.Finite.of_surjective g (surjective_of_mkQ_comp_surjective hsurj_mkQ)

end ModuleFinite

/- ### Section 5: Krull dimension and injectivity -/

section DimensionAndInjectivity

private lemma ker_constantCoeff_powerSeries {R : Type*} [CommSemiring R] :
    RingHom.ker (PowerSeries.constantCoeff (R := R)) = Ideal.span {PowerSeries.X} := by
  ext f
  simp [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

private theorem ringKrullDim_powerSeries_of_isNoetherianRing {R : Type*} [CommRing R]
    [IsNoetherianRing R] : ringKrullDim (PowerSeries R) = ringKrullDim R + 1 := by
  have hX : IsSMulRegular (PowerSeries R) (PowerSeries.X : PowerSeries R) :=
    PowerSeries.X_mul_injective
  have hJ : (PowerSeries.X : PowerSeries R) ∈ Ring.jacobson (PowerSeries R) := by
    rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
    intro M hM
    by_contra hXM
    have htop : M ⊔ Ideal.span {(PowerSeries.X : PowerSeries R)} = ⊤ := by
      by_contra hne
      have heq := hM.eq_of_le hne le_sup_left
      exact hXM (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have h1 : (1 : PowerSeries R) ∈ M ⊔ Ideal.span {(PowerSeries.X : PowerSeries R)} := by
      rw [htop]; trivial
    rw [Submodule.mem_sup] at h1
    obtain ⟨m, hmM, y, hy, hmy⟩ := h1
    rw [Ideal.mem_span_singleton] at hy
    obtain ⟨a, rfl⟩ := hy
    have hunit : IsUnit m := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hcc := congrArg PowerSeries.constantCoeff hmy
      simp only [map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero, map_one] at hcc
      rw [hcc]
      exact isUnit_one
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M hmM hunit)
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson hX hJ,
    ← ker_constantCoeff_powerSeries,
    ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj)]

private theorem ringKrullDim_mvPowerSeries_fin (A : Type*) [CommRing A]
    [IsNoetherianRing A] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) A) = ringKrullDim A + (n : WithBot ℕ∞) := by
  induction n with
  | zero =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) A).toRingEquiv]
    simp
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv A n).toRingEquiv]
    have _ : IsNoetherianRing (MvPowerSeries (Fin n) A) := inferInstance
    rw [ringKrullDim_powerSeries_of_isNoetherianRing, ih, add_assoc]
    congr 1

private lemma primeSpectrumComap_strictMono_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] :
    StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
  intro P Q h
  have hlt : P.asIdeal < Q.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal P Q).2 h
  obtain ⟨x, hxQ, hxP⟩ := SetLike.exists_of_lt hlt
  have hcomap := Ideal.comap_lt_comap_of_integral_mem_sdiff hlt.le
    (show x ∈ (Q.asIdeal : Set S) \ (P.asIdeal : Set S) from ⟨hxQ, hxP⟩)
    (Algebra.IsIntegral.isIntegral (R := R) x)
  exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).1 hcomap

private theorem ringKrullDim_le_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] : ringKrullDim S ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono _ primeSpectrumComap_strictMono_of_isIntegral

private theorem finiteRingKrullDim_of_ringKrullDim_eq_natCast {R : Type*} [CommSemiring R] {n : ℕ}
    (h : ringKrullDim R = n) : FiniteRingKrullDim R :=
  finiteRingKrullDim_iff_ne_bot_and_top.mpr
    (h ▸ ⟨WithBot.natCast_ne_bot _, WithBot.coe_inj.not.mpr (ENat.natCast_ne_top _)⟩)

private theorem injective_of_surjective_of_ringKrullDim_le {R S : Type*} [CommRing R]
    [IsDomain R] [FiniteRingKrullDim R] [CommRing S] (f : R →+* S) (hf : Function.Surjective f)
    (hdim : ringKrullDim R ≤ ringKrullDim S) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun r hr ↦ by_contra fun hr0 ↦ ?_
  have hlt := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero hr0) hr
  lift ringKrullDim R to ℕ∞ using ringKrullDim_ne_bot with d hd
  lift d to ℕ using by simpa [← hd] using ringKrullDim_ne_top (R := R)
  exact (ENat.WithBot.add_one_le_natCast_iff.mp hlt).not_ge hdim

private theorem injective_of_isIntegral_of_ringKrullDim_le {R S : Type*} [CommRing R]
    [IsDomain R] [FiniteRingKrullDim R] [CommRing S] (f : R →+* S) (hf : f.IsIntegral)
    (hdim : ringKrullDim R ≤ ringKrullDim S) : Function.Injective f := by
  let _ : Algebra (R ⧸ RingHom.ker f) S := f.kerLift.toAlgebra
  have _ : Algebra.IsIntegral (R ⧸ RingHom.ker f) S := ⟨hf.kerLift⟩
  have hquot : Function.Injective (Ideal.Quotient.mk (RingHom.ker f)) :=
    injective_of_surjective_of_ringKrullDim_le _ Ideal.Quotient.mk_surjective
      (hdim.trans (ringKrullDim_le_of_isIntegral (R := R ⧸ RingHom.ker f)))
  rw [RingHom.injective_iff_ker_eq_bot, Ideal.mk_ker] at hquot
  exact (RingHom.injective_iff_ker_eq_bot f).mpr hquot

end DimensionAndInjectivity

end CohenStructureEqualCharZero

theorem OMA.solution :
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1.H1 := by
  intro B _ _ _ _ _ _ hczRes
  obtain ⟨x, hx⟩ := CohenStructureEqualCharZero.exists_isSystemOfParameters B
  let xFun : Fin x.length → B := fun i ↦ x[i]
  have hspan_eq : Ideal.span (Set.range xFun) = Ideal.ofList x := by
    refine congrArg Ideal.span (Set.ext fun r ↦ ?_)
    simp only [Set.mem_range, Set.mem_ofPred_eq, xFun, List.mem_iff_getElem]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.1, y.2, hy⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩⟩
  have hx_rad : (Ideal.span (Set.range xFun)).radical = IsLocalRing.maximalIdeal B := by
    rw [hspan_eq, hx.radical_eq]
  have hx_le : Ideal.span (Set.range xFun) ≤ IsLocalRing.maximalIdeal B :=
    Ideal.le_radical.trans_eq hx_rad
  have hx_mem : ∀ i : Fin x.length, xFun i ∈ IsLocalRing.maximalIdeal B := fun i ↦
    hx_le (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs⟩ := CohenStructureEqualCharZero.exists_residueFieldSection_charZero B
  have _ : IsAdicComplete (Ideal.span (Set.range xFun)) B :=
    CohenStructureEqualCharZero.isAdicComplete_of_radical_eq_maximalIdeal hx_le hx_rad
  obtain ⟨φ, hφ_C, hφ_X⟩ :=
    CohenStructureEqualCharZero.exists_ringHom_mvPowerSeries_of_isAdicComplete
      (I := Ideal.span (Set.range xFun)) s xFun fun i ↦ Ideal.subset_span ⟨i, rfl⟩
  have hfin : RingHom.Finite φ :=
    CohenStructureEqualCharZero.moduleFinite_mvPowerSeries_of_eval_of_radical_eq_maximalIdeal
      s (fun a ↦ ⟨a, hs a⟩) xFun hx_mem hx_rad φ hφ_C hφ_X
  let A := MvPowerSeries (Fin x.length) (IsLocalRing.ResidueField B)
  have _ : IsDomain A := NoZeroDivisors.to_isDomain A
  have hdim_A : ringKrullDim A = (x.length : WithBot ℕ∞) := by
    rw [CohenStructureEqualCharZero.ringKrullDim_mvPowerSeries_fin,
      ringKrullDim_eq_zero_of_isField (Field.toIsField _), zero_add]
  have _ : FiniteRingKrullDim A :=
    CohenStructureEqualCharZero.finiteRingKrullDim_of_ringKrullDim_eq_natCast hdim_A
  have hint : φ.IsIntegral := by
    let _ : Algebra A B := φ.toAlgebra
    have _ : Module.Finite A B := hfin
    exact (Algebra.IsIntegral.of_finite A B).isIntegral
  have hinj : Function.Injective φ :=
    CohenStructureEqualCharZero.injective_of_isIntegral_of_ringKrullDim_le φ hint
      (by rw [hdim_A, hx.length_eq])
  exact ⟨x, IsLocalRing.ResidueField B, inferInstance, hczRes, φ, hx, hφ_X, hinj, hfin⟩
