import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2
-- Credit: @loicfontaine-max

/-!
Reduce prime-power modularity for short integral Weierstrass models over `ℚ`
(`WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2`) to:
- `H1`: normalized multiplicative weight-2 cusp form matching `E.LFunction` at primes `p` and
  prime squares `p^2` with the degree-2 Hecke prime-power recurrence, for semistable curves;
- `H2`: the same for curves with at least one prime of additive reduction.

`main` proves the local-to-global degree-2 Euler recurrence for `E.LFunction (p ^ k)` over `ℚ`
from Mathlib's `WeierstrassCurve.LFunction` (via `PowerSeries.mul_invOfUnit`, residue field
cardinalities of `v.adicCompletionIntegers ℚ`, and `ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries`),
and closes all prime powers `k ≥ 1` by two-step induction.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R1

open ArithmeticFunction IsDedekindDomain NumberField

/-- Modularity at primes and prime squares with Hecke prime-power recurrence
for semistable short integral Weierstrass models. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∀ v : HeightOneSpectrum (𝓞 ℚ),
      let Wv := (E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)
      Wv.HasGoodReduction (v.adicCompletionIntegers ℚ) ∨
        Wv.HasMultiplicativeReduction (v.adicCompletionIntegers ℚ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime →
          (UpperHalfPlane.qExpansion 1 f).coeff p = (E.LFunction p : ℂ) ∧
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ 2) = (E.LFunction (p ^ 2) : ℂ) ∧
          ∀ k : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 2)) =
            (UpperHalfPlane.qExpansion 1 f).coeff p *
              (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 1)) -
            ((UpperHalfPlane.qExpansion 1 f).coeff p ^ 2 -
              (UpperHalfPlane.qExpansion 1 f).coeff (p ^ 2)) *
              (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k))

/-- Modularity at primes and prime squares with Hecke prime-power recurrence
for short integral Weierstrass models with at least one prime of additive reduction. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∃ v : HeightOneSpectrum (𝓞 ℚ),
      let Wv := (E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)
      ¬ Wv.HasGoodReduction (v.adicCompletionIntegers ℚ) ∧
        ¬ Wv.HasMultiplicativeReduction (v.adicCompletionIntegers ℚ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime →
          (UpperHalfPlane.qExpansion 1 f).coeff p = (E.LFunction p : ℂ) ∧
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ 2) = (E.LFunction (p ^ 2) : ℂ) ∧
          ∀ k : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 2)) =
            (UpperHalfPlane.qExpansion 1 f).coeff p *
              (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 1)) -
            ((UpperHalfPlane.qExpansion 1 f).coeff p ^ 2 -
              (UpperHalfPlane.qExpansion 1 f).coeff (p ^ 2)) *
              (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k))

lemma localPolynomial_coeff_zero (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  classical
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

lemma localPolynomial_coeff_ge_three (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (m : ℕ) (hm : 3 ≤ m) :
    (W.localPolynomial R).coeff m = 0 := by
  classical
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    simp [show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega]
  · simp [Polynomial.coeff_one, Polynomial.coeff_X, show m ≠ 0 by omega, show 1 ≠ m by omega]
  · simp [Polynomial.coeff_one, Polynomial.coeff_X, show m ≠ 0 by omega, show 1 ≠ m by omega]
  · simp [Polynomial.coeff_one, show m ≠ 0 by omega]

lemma localPowerSeries_mul_eq_one (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R : PowerSeries ℤ) * W.localPowerSeries R = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  apply PowerSeries.mul_invOfUnit
  rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  rfl

lemma localPowerSeries_coeff_zero (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPowerSeries R).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [WeierstrassCurve.localPowerSeries]

lemma localPowerSeries_coeff_relation (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (n : ℕ) (hn : 1 ≤ n) :
    (W.localPowerSeries R).coeff n +
      (W.localPolynomial R).coeff 1 * (W.localPowerSeries R).coeff (n - 1) +
      (if 2 ≤ n then (W.localPolynomial R).coeff 2 * (W.localPowerSeries R).coeff (n - 2) else 0) = 0 := by
  have hmul := congrArg (PowerSeries.coeff n) (localPowerSeries_mul_eq_one R W)
  rw [PowerSeries.coeff_one, if_neg (by omega : n ≠ 0), PowerSeries.coeff_mul] at hmul
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    PowerSeries.coeff i (W.localPolynomial R : PowerSeries ℤ) *
      PowerSeries.coeff j (W.localPowerSeries R))] at hmul
  have htrim : ∀ i ∈ Finset.range (n + 1), 3 ≤ i →
      PowerSeries.coeff i (W.localPolynomial R : PowerSeries ℤ) *
        PowerSeries.coeff (n - i) (W.localPowerSeries R) = 0 := by
    intro i _ hi
    rw [Polynomial.coeff_coe, localPolynomial_coeff_ge_three R W i hi, zero_mul]
  rcases n with _ | (_ | k)
  · omega
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.sub_self, Polynomial.coeff_coe, localPolynomial_coeff_zero, one_mul] at hmul
    simpa [Nat.sub_self] using hmul
  · have hsub : Finset.range (k + 3) = {0, 1, 2} ∪ (Finset.range (k + 3) \ {0, 1, 2}) := by
      ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_range]; omega
    rw [hsub, Finset.sum_union Finset.disjoint_sdiff] at hmul
    have hrest : ∑ i ∈ Finset.range (k + 3) \ {0, 1, 2},
        PowerSeries.coeff i (W.localPolynomial R : PowerSeries ℤ) *
          PowerSeries.coeff (k + 2 - i) (W.localPowerSeries R) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_singleton] at hi
      exact htrim i (Finset.mem_range.mpr hi.1) (by omega)
    rw [hrest, add_zero] at hmul
    have hsum3 : ∑ i ∈ ({0, 1, 2} : Finset ℕ),
        PowerSeries.coeff i (W.localPolynomial R : PowerSeries ℤ) *
          PowerSeries.coeff (k + 2 - i) (W.localPowerSeries R) =
        PowerSeries.coeff 0 (W.localPolynomial R : PowerSeries ℤ) *
          PowerSeries.coeff (k + 2) (W.localPowerSeries R) +
        (PowerSeries.coeff 1 (W.localPolynomial R : PowerSeries ℤ) *
          PowerSeries.coeff (k + 1) (W.localPowerSeries R) +
        PowerSeries.coeff 2 (W.localPolynomial R : PowerSeries ℤ) *
          PowerSeries.coeff k (W.localPowerSeries R)) := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.sub_zero, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    rw [hsum3, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_coe,
      localPolynomial_coeff_zero, one_mul] at hmul
    simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
      show 2 ≤ k + 2 by omega, ↓reduceIte]
    linarith

lemma localPowerSeries_recurrence (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (k : ℕ) :
    (W.localPowerSeries R).coeff (k + 2) =
      (W.localPowerSeries R).coeff 1 * (W.localPowerSeries R).coeff (k + 1) -
      ((W.localPowerSeries R).coeff 1 ^ 2 - (W.localPowerSeries R).coeff 2) *
        (W.localPowerSeries R).coeff k := by
  have h0 := localPowerSeries_coeff_zero R W
  have h1 := localPowerSeries_coeff_relation R W 1 (by omega)
  have h2 := localPowerSeries_coeff_relation R W 2 (by omega)
  have hk := localPowerSeries_coeff_relation R W (k + 2) (by omega)
  simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by omega, show (2 : ℕ) - 2 = 0 by omega,
    show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
    show ¬ (2 ≤ 1) by omega, le_refl, show 2 ≤ k + 2 by omega, ↓reduceIte, h0, mul_one,
    add_zero] at h1 h2 hk
  have hp1 : (W.localPolynomial R).coeff 1 = -(W.localPowerSeries R).coeff 1 := by linarith
  have hp2 : (W.localPolynomial R).coeff 2 =
      (W.localPowerSeries R).coeff 1 ^ 2 - (W.localPowerSeries R).coeff 2 := by
    rw [hp1] at h2; linarith
  rw [hp1, hp2] at hk
  linarith

lemma valued_algebraMap_rat (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℚ) :
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) z) = v.valuation ℚ z :=
  v.valuedAdicCompletion_eq_valuation' z

lemma comap_maximalIdeal_adicCompletionIntegers_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)).comap
      (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap]
  have hmem : algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) x ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ↔
      Valued.v (algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) x) < 1 :=
    Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion ℚ) _))
      (a := algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) x)
  rw [hmem,
    show algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) x =
      algebraMap ℚ (v.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ x) from
    (IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ (v.adicCompletion ℚ) x).symm,
    valued_algebraMap_rat v (algebraMap (𝓞 ℚ) ℚ x),
    v.valuation_of_algebraMap, v.intValuation_lt_one_iff_mem]

lemma rat_valuation_le_one_approx (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℚ)
    (hz : v.valuation ℚ z ≤ 1) :
    ∃ a : 𝓞 ℚ, v.valuation ℚ (z - algebraMap (𝓞 ℚ) ℚ a) < 1 := by
  let a₀ : 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm z.num
  let b₀ : 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm (z.den : ℤ)
  have hb₀_ne : (b₀ : ℚ) ≠ 0 := by
    have : (b₀ : ℚ) = (z.den : ℚ) := by
      simpa [b₀] using Rat.ringOfIntegersEquiv_symm_apply_coe (z.den : ℤ)
    rw [this]
    exact Nat.cast_ne_zero.mpr z.den_nz
  have hz_eq : z = (algebraMap (𝓞 ℚ) ℚ a₀) / (algebraMap (𝓞 ℚ) ℚ b₀) := by
    have ha : (algebraMap (𝓞 ℚ) ℚ a₀ : ℚ) = (z.num : ℚ) := by
      simpa [a₀] using Rat.ringOfIntegersEquiv_symm_apply_coe z.num
    have hb : (algebraMap (𝓞 ℚ) ℚ b₀ : ℚ) = (z.den : ℚ) := by
      simpa [b₀] using Rat.ringOfIntegersEquiv_symm_apply_coe (z.den : ℤ)
    rw [ha, hb, Rat.num_div_den]
  have hb₀_not_mem : b₀ ∉ v.asIdeal := by
    intro hmem
    have hlt_b : v.intValuation b₀ < 1 := (v.intValuation_lt_one_iff_mem b₀).mpr hmem
    have hlt_a : v.intValuation a₀ < 1 := by
      rw [hz_eq, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap] at hz
      have hpos : 0 < v.intValuation b₀ := by
        rw [zero_lt_iff]
        exact v.intValuation_ne_zero b₀ (fun h0 => hb₀_ne (by simp [h0]))
      have hle : v.intValuation a₀ ≤ v.intValuation b₀ := by
        rwa [div_le_one₀ hpos] at hz
      exact lt_of_le_of_lt hle hlt_b
    have ha_mem : a₀ ∈ v.asIdeal := (v.intValuation_lt_one_iff_mem a₀).mp hlt_a
    -- Since z.num and z.den are coprime in ℤ, 1 ∈ Ideal.span {a₀, b₀} ⊆ v.asIdeal!
    have hcop : IsCoprime z.num (z.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr z.reduced
    obtain ⟨u, w, huw⟩ := hcop
    have h1 : (1 : 𝓞 ℚ) = Rat.ringOfIntegersEquiv.symm u * a₀ +
        Rat.ringOfIntegersEquiv.symm w * b₀ := by
      apply Rat.ringOfIntegersEquiv.injective
      simp [a₀, b₀, huw]
    have h1_mem : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
      rw [h1]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ ha_mem) (v.asIdeal.mul_mem_left _ hmem)
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  -- Since v.asIdeal is maximal and b₀ ∉ v.asIdeal, there exists c : 𝓞 ℚ with b₀ * c - a₀ ∈ v.asIdeal!
  have hmax : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have htop : Ideal.span {b₀} ⊔ v.asIdeal = ⊤ := by
    by_contra hne
    have heq := hmax.eq_of_le hne le_sup_right
    exact hb₀_not_mem (heq ▸ Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton b₀)))
  have ha_in_top : a₀ ∈ Ideal.span {b₀} ⊔ v.asIdeal := by rw [htop]; trivial
  rw [Submodule.mem_sup] at ha_in_top
  obtain ⟨s, hs, r, hr, hsr⟩ := ha_in_top
  rw [Ideal.mem_span_singleton] at hs
  obtain ⟨c, rfl⟩ := hs
  refine ⟨c, ?_⟩
  have hdiff : z - algebraMap (𝓞 ℚ) ℚ c =
      (algebraMap (𝓞 ℚ) ℚ r) / (algebraMap (𝓞 ℚ) ℚ b₀) := by
    rw [hz_eq]
    have hsub : algebraMap (𝓞 ℚ) ℚ a₀ - algebraMap (𝓞 ℚ) ℚ c * algebraMap (𝓞 ℚ) ℚ b₀ =
        algebraMap (𝓞 ℚ) ℚ r := by
      rw [← map_mul, ← map_sub, ← hsr]
      ring_nf
    rw [div_sub' hb₀_ne, mul_comm, hsub]
  rw [hdiff, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap]
  have hb1 : v.intValuation b₀ = 1 :=
    le_antisymm (v.intValuation_le_one b₀)
      (not_lt.mp fun hlt => hb₀_not_mem ((v.intValuation_lt_one_iff_mem b₀).mp hlt))
  rw [hb1, div_one]
  exact (v.intValuation_lt_one_iff_mem r).mpr hr

lemma card_residueField_adicCompletionIntegers_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = Nat.card (𝓞 ℚ ⧸ v.asIdeal) := by
  let f : (𝓞 ℚ ⧸ v.asIdeal) →+* IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) :=
    Ideal.quotientMap (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ))
      (le_of_eq (comap_maximalIdeal_adicCompletionIntegers_rat v).symm)
  have hbij : Function.Bijective f := by
    refine ⟨Ideal.quotientMap_injective'
      (le_of_eq (comap_maximalIdeal_adicCompletionIntegers_rat v)), ?_⟩
    intro q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    -- Approximate y.val : v.adicCompletion ℚ by z : ℚ within Valued.v < 1
    have hnhds : {w : v.adicCompletion ℚ | Valued.v (w - y.val) < 1} ∈ nhds y.val :=
      Valued.mem_nhds.mpr ⟨1, fun w hw => by
        simpa [Valuation.restrict_lt_iff_lt_embedding] using hw⟩
    have hmem_cl : y.val ∈ closure (Set.range (algebraMap ℚ (v.adicCompletion ℚ))) :=
      v.denseRange_algebraMap (K := ℚ) y.val
    obtain ⟨_, hz_ball, ⟨z, rfl⟩⟩ := mem_closure_iff_nhds.mp hmem_cl _ hnhds
    have hz_val : v.valuation ℚ z ≤ 1 := by
      rw [← valued_algebraMap_rat v z]
      have hy_le : Valued.v y.val ≤ 1 := y.2
      have h1 : algebraMap ℚ (v.adicCompletion ℚ) z =
          (algebraMap ℚ (v.adicCompletion ℚ) z - y.val) + y.val := by ring
      rw [h1]
      exact (Valuation.map_add _ _ _).trans (max_le (le_of_lt hz_ball) hy_le)
    obtain ⟨a, ha⟩ := rat_valuation_le_one_approx v z hz_val
    refine ⟨Ideal.Quotient.mk v.asIdeal a, ?_⟩
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) a) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)) y
    rw [Ideal.Quotient.eq]
    have hmem_max : algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) a - y ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ↔
        Valued.v (algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) a - y.val) < 1 :=
      Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion ℚ) _))
        (a := algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) a - y)
    rw [hmem_max]
    have hsplit : algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) a - y.val =
        (algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) a - algebraMap ℚ (v.adicCompletion ℚ) z) +
        (algebraMap ℚ (v.adicCompletion ℚ) z - y.val) := by ring
    rw [hsplit]
    have ha' : Valued.v (algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) a -
        algebraMap ℚ (v.adicCompletion ℚ) z) < 1 := by
      rw [Valuation.map_sub_swap,
        show algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) a =
          algebraMap ℚ (v.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ a) from
          (IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ (v.adicCompletion ℚ) a).symm,
        ← map_sub, valued_algebraMap_rat v]
      exact ha
    exact (Valuation.map_add _ _ _).trans_lt (max_lt ha' hz_ball)
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

lemma rat_ideal_card_prime_and_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ p : ℕ, p.Prime ∧
      v.asIdeal = Ideal.span {Rat.ringOfIntegersEquiv.symm (p : ℤ)} ∧
      Nat.card (𝓞 ℚ ⧸ v.asIdeal) = p := by
  let I : Ideal ℤ := v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom
  have hI_prime : I.IsPrime := Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    apply v.ne_bot
    have hmap := congrArg (Ideal.map Rat.ringOfIntegersEquiv.symm.toRingHom) hbot
    rw [Ideal.map_map, show Rat.ringOfIntegersEquiv.symm.toRingHom.comp
      Rat.ringOfIntegersEquiv.toRingHom = RingHom.id _ from by ext z; simp,
      Ideal.map_id, Ideal.map_bot] at hmap
    exact hmap
  obtain ⟨a, ha0⟩ := IsPrincipalIdealRing.principal I
  have ha : I = Ideal.span {a} := ha0
  have ha_prime : Prime a := by
    rw [← Ideal.span_singleton_prime]
    · rwa [← ha]
    · intro h0; rw [h0, Ideal.span_singleton_zero] at ha; exact hI_ne ha
  let p : ℕ := a.natAbs
  have hp_prime : p.Prime := Int.prime_iff_natAbs_prime.mp ha_prime
  have hI_span : I = Ideal.span {(p : ℤ)} := by
    rw [ha, Ideal.span_singleton_eq_span_singleton]
    exact Int.associated_natAbs a
  have hv_span : v.asIdeal = Ideal.span {Rat.ringOfIntegersEquiv.symm (p : ℤ)} := by
    have hmap := congrArg (Ideal.map Rat.ringOfIntegersEquiv.symm.toRingHom) hI_span
    rw [Ideal.map_map, show Rat.ringOfIntegersEquiv.symm.toRingHom.comp
      Rat.ringOfIntegersEquiv.toRingHom = RingHom.id _ from by ext z; simp,
      Ideal.map_id, Ideal.map_span, Set.image_singleton] at hmap
    exact hmap
  have hcard : Nat.card (𝓞 ℚ ⧸ v.asIdeal) = p := by
    have e1 : (𝓞 ℚ ⧸ v.asIdeal) ≃+* (ℤ ⧸ I) :=
      Ideal.quotientEquiv v.asIdeal I Rat.ringOfIntegersEquiv (by
        simp [I])
    have e2 : (ℤ ⧸ I) ≃+* ZMod p := by
      rw [hI_span]
      exact Int.quotientSpanNatEquivZMod p
    rw [Nat.card_congr e1.toEquiv, Nat.card_congr e2.toEquiv, Nat.card_zmod]
  exact ⟨p, hp_prime, hv_span, hcard⟩

lemma rat_residueField_card_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))).Prime := by
  rw [card_residueField_adicCompletionIntegers_rat]
  obtain ⟨p, hp, _, hcard⟩ := rat_ideal_card_prime_and_eq v
  rwa [hcard]

lemma rat_residueField_card_injective :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  intro v₁ v₂ heq
  dsimp only at heq
  rw [card_residueField_adicCompletionIntegers_rat, card_residueField_adicCompletionIntegers_rat] at heq
  obtain ⟨p₁, _, hs₁, hc₁⟩ := rat_ideal_card_prime_and_eq v₁
  obtain ⟨p₂, _, hs₂, hc₂⟩ := rat_ideal_card_prime_and_eq v₂
  have hp : p₁ = p₂ := hc₁.symm.trans (heq.trans hc₂)
  ext : 1
  rw [hs₁, hs₂, hp]

lemma ofPowerSeries_prime_pow_ne {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (G : PowerSeries ℤ) (hG : G.constantCoeff = 1) (m : ℕ) :
    ofPowerSeries q G (p ^ m) = (1 : ArithmeticFunction ℤ) (p ^ m) := by
  cases m with
  | zero =>
    simp [ofPowerSeries_apply_one, hG]
  | succ m =>
    have hpow_ne : p ^ (m + 1) ≠ 1 :=
      fun h => hp.ne_one ((Nat.pow_eq_one.mp h).resolve_right (Nat.succ_ne_zero m))
    rw [ofPowerSeries_apply hq.one_lt, Function.extend_apply', Pi.zero_apply,
      one_apply_ne hpow_ne]
    rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [pow_zero] at hk
      exact hpow_ne hk.symm
    | succ k =>
      have hdvd : q ∣ p ^ (m + 1) := ⟨q ^ k, by rw [← hk, pow_succ']⟩
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

lemma mul_apply_prime_pow_of_eq_one' {f g : ArithmeticFunction ℤ} {p : ℕ} (hp : p.Prime)
    (hg : ∀ j : ℕ, g (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j)) (m : ℕ) :
    (f * g) (p ^ m) = f (p ^ m) := by
  have heq : (f * g) (p ^ m) = (f * 1) (p ^ m) := by
    rw [mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hdvd : x.2 ∣ p ^ m :=
      Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rw [hj, hg j]
  simpa using heq

lemma finset_prod_ofPowerSeries_prime_pow_of_not_mem {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (q : ι → ℕ) (hq : ∀ i, (q i).Prime)
    (G : ι → PowerSeries ℤ) (hG : ∀ i, (G i).constantCoeff = 1)
    {p : ℕ} (hp : p.Prime) (hnot : ∀ i ∈ S, q i ≠ p) (m : ℕ) :
    (∏ i ∈ S, ofPowerSeries (q i) (G i)) (p ^ m) = (1 : ArithmeticFunction ℤ) (p ^ m) := by
  induction S using Finset.induction_on generalizing m with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_comm]
    rw [mul_apply_prime_pow_of_eq_one' hp
      (fun j => ofPowerSeries_prime_pow_ne (hq a) hp (hnot a (Finset.mem_insert_self a s)) (G a) (hG a) j)]
    exact ih (fun i hi => hnot i (Finset.mem_insert_of_mem hi)) m

lemma finset_prod_ofPowerSeries_prime_pow_of_mem {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (q : ι → ℕ) (hq : ∀ i, (q i).Prime) (hq_inj : Function.Injective q)
    (G : ι → PowerSeries ℤ) (hG : ∀ i, (G i).constantCoeff = 1)
    {p : ℕ} (hp : p.Prime) {v : ι} (hv : v ∈ S) (hqv : q v = p) (m : ℕ) :
    (∏ i ∈ S, ofPowerSeries (q i) (G i)) (p ^ m) = (G v).coeff m := by
  rw [← Finset.mul_prod_erase S _ hv]
  have hrest : ∀ j : ℕ, (∏ i ∈ S.erase v, ofPowerSeries (q i) (G i)) (p ^ j) =
      (1 : ArithmeticFunction ℤ) (p ^ j) := by
    intro j
    apply finset_prod_ofPowerSeries_prime_pow_of_not_mem (S.erase v) q hq G hG hp
    intro i hi heq
    exact (Finset.mem_erase.mp hi).1 (hq_inj (heq.trans hqv.symm))
  rw [mul_apply_prime_pow_of_eq_one' hp hrest m, hqv, ofPowerSeries_apply_pow hp.one_lt]

lemma LFunction_apply_one_rat (E : WeierstrassCurve ℚ) : E.LFunction 1 = 1 := by
  have hmul : E.LFunction.IsMultiplicative := by
    unfold WeierstrassCurve.LFunction
    apply ArithmeticFunction.isMultiplicative_eulerProduct
    intro v
    unfold WeierstrassCurve.localEulerFactor
    apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
    · exact (rat_residueField_card_prime v).isPrimePow
    · simp [WeierstrassCurve.localPowerSeries]
  exact hmul.1

lemma LFunction_prime_pow_recurrence (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    E.LFunction (p ^ (k + 2)) =
      E.LFunction p * E.LFunction (p ^ (k + 1)) -
      (E.LFunction p ^ 2 - E.LFunction (p ^ 2)) * E.LFunction (p ^ k) := by
  classical
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun v ↦ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let G : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ :=
    fun v ↦ (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have hG : ∀ v, (G v).constantCoeff = 1 := fun v ↦ by simp [G, WeierstrassCurve.localPowerSeries]
  haveI hNorth : Northcott q := ⟨fun B => by
    refine Set.Finite.of_finite_image ?_ (rat_residueField_card_injective.injOn)
    exact (Set.finite_Iic B).subset (by rintro _ ⟨v, hv, rfl⟩; exact hv)⟩
  have hL : E.LFunction = eulerProduct (fun v ↦ ofPowerSeries (q v) (G v)) := rfl
  have hev1 := tendsTo_eulerProduct_ofPowerSeries q G hG (p ^ 1)
  have hev2 := tendsTo_eulerProduct_ofPowerSeries q G hG (p ^ 2)
  have hevk := tendsTo_eulerProduct_ofPowerSeries q G hG (p ^ k)
  have hevk1 := tendsTo_eulerProduct_ofPowerSeries q G hG (p ^ (k + 1))
  have hevk2 := tendsTo_eulerProduct_ofPowerSeries q G hG (p ^ (k + 2))
  have hall := hev1.and (hev2.and (hevk.and (hevk1.and hevk2)))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨S₀, hS₀⟩ := hall
  by_cases hex : ∃ v : HeightOneSpectrum (𝓞 ℚ), q v = p
  · obtain ⟨v, hv⟩ := hex
    let S := insert v S₀
    have hS : S₀ ≤ S := Finset.subset_insert v S₀
    obtain ⟨h1, h2, hk, hk1, hk2⟩ := hS₀ S hS
    have hval (m : ℕ) : (∏ i ∈ S, ofPowerSeries (q i) (G i)) (p ^ m) = (G v).coeff m :=
      finset_prod_ofPowerSeries_prime_pow_of_mem S q rat_residueField_card_prime
        rat_residueField_card_injective G hG hp (Finset.mem_insert_self v S₀) hv m
    simp only [pow_one] at h1
    rw [hL, ← h1, ← h2, ← hk, ← hk1, ← hk2]
    rw [show (∏ i ∈ S, ofPowerSeries (q i) (G i)) p = (∏ i ∈ S, ofPowerSeries (q i) (G i)) (p ^ 1)
      by simp]
    rw [hval 1, hval 2, hval k, hval (k + 1), hval (k + 2)]
    exact localPowerSeries_recurrence (v.adicCompletionIntegers ℚ) (E.baseChange (v.adicCompletion ℚ)) k
  · obtain ⟨h1, h2, hk, hk1, hk2⟩ := hS₀ S₀ le_rfl
    have hnot : ∀ i ∈ S₀, q i ≠ p := fun i _ hi => hex ⟨i, hi⟩
    have hval (m : ℕ) : (∏ i ∈ S₀, ofPowerSeries (q i) (G i)) (p ^ m) =
        (1 : ArithmeticFunction ℤ) (p ^ m) :=
      finset_prod_ofPowerSeries_prime_pow_of_not_mem S₀ q rat_residueField_card_prime G hG hp hnot m
    simp only [pow_one] at h1
    rw [hL, ← h1, ← h2, ← hk, ← hk1, ← hk2]
    rw [show (∏ i ∈ S₀, ofPowerSeries (q i) (G i)) p = (∏ i ∈ S₀, ofPowerSeries (q i) (G i)) (p ^ 1)
      by simp]
    rw [hval 1, hval 2, hval k, hval (k + 1), hval (k + 2)]
    have hne (n : ℕ) (hn : 1 ≤ n) : (1 : ArithmeticFunction ℤ) (p ^ n) = 0 :=
      one_apply_ne (fun h => hp.ne_one ((Nat.pow_eq_one.mp h).resolve_right (by omega)))
    rw [hne 1 (by omega), hne 2 (by omega), hne (k + 1) (by omega), hne (k + 2) (by omega)]
    ring

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2.H2 := by
  intro h1 h2 A B hΔ
  let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  have hmod : ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime →
          (UpperHalfPlane.qExpansion 1 f).coeff p = (E.LFunction p : ℂ) ∧
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ 2) = (E.LFunction (p ^ 2) : ℂ) ∧
          ∀ k : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 2)) =
            (UpperHalfPlane.qExpansion 1 f).coeff p *
              (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 1)) -
            ((UpperHalfPlane.qExpansion 1 f).coeff p ^ 2 -
              (UpperHalfPlane.qExpansion 1 f).coeff (p ^ 2)) *
              (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k)) := by
    by_cases hsemi : ∀ v : HeightOneSpectrum (𝓞 ℚ),
        let Wv := (E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)
        Wv.HasGoodReduction (v.adicCompletionIntegers ℚ) ∨
          Wv.HasMultiplicativeReduction (v.adicCompletionIntegers ℚ)
    · exact h1 A B hΔ hsemi
    · dsimp only at hsemi
      push Not at hsemi
      exact h2 A B hΔ hsemi
  obtain ⟨N, hN, f, hf1, hmul, hrec⟩ := hmod
  refine ⟨N, hN, f, hf1, hmul, fun p hp k _ ↦ ?_⟩
  obtain ⟨hp1, hp2, hfrec⟩ := hrec p hp
  have hall : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff (p ^ n) = (E.LFunction (p ^ n) : ℂ) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | (_ | m)
      · simp [hf1, LFunction_apply_one_rat]
      · simpa using hp1
      · rcases m with _ | m'
        · exact hp2
        · rw [hfrec (m' + 1), hp1, hp2, ih (m' + 2) (by omega), ih (m' + 1) (by omega)]
          have hErec := LFunction_prime_pow_recurrence E hp (m' + 1)
          exact_mod_cast hErec.symm
  exact hall k

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R1
