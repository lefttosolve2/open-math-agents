import OMAStatements.S_mo_289013
import Mathlib

open NumberField IsDedekindDomain

namespace OMA.S_mo_289013

section Proof289013

open Filter Topology WithZeroMulInt WithZero
open scoped NumberField NNReal

private lemma norm_le_one_iff_mem_integers {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    ‖x‖ ≤ 1 ↔ x ∈ v.adicCompletionIntegers K := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, FinitePlace.norm_def]
  have h1 : (1 : ℝ≥0) < (Ideal.absNorm v.asIdeal : ℝ≥0) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  rw [show (1 : ℝ) = ((1 : ℝ≥0) : ℝ) from rfl, NNReal.coe_le_coe]
  constructor
  · intro hx
    by_contra hgt
    have hgt' : (1 : ℤᵐ⁰) < Valued.v x := lt_of_not_ge hgt
    have hstrict := (toNNReal_strictMono h1) hgt'
    rw [map_one] at hstrict
    exact not_lt_of_ge hx hstrict
  · intro hx
    have hle := (toNNReal_strictMono h1).monotone hx
    rwa [map_one] at hle

private lemma toNNReal_exp_eq {e : ℝ≥0} (he : e ≠ 0) (z : ℤ) :
    toNNReal he (WithZero.exp z) = e ^ z := by
  change (if h : (WithZero.coe (Multiplicative.ofAdd z) : ℤᵐ⁰) = 0 then (0 : ℝ≥0)
    else e ^ Multiplicative.toAdd (WithZero.unzero h)) = e ^ z
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe, toAdd_ofAdd]

private lemma valued_algebraMap {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (y : K) :
    Valued.v (algebraMap K (v.adicCompletion K) y) = v.valuation K y := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v y

private lemma norm_gt_absNorm_of_notMem_integers {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : v.adicCompletion K}
    (hx : x ∉ v.adicCompletionIntegers K) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ ‖x‖ := by
  rw [HeightOneSpectrum.notMem_adicCompletionIntegers] at hx
  rw [FinitePlace.norm_def]
  have h1 : (1 : ℝ≥0) < (Ideal.absNorm v.asIdeal : ℝ≥0) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have h0 : (Ideal.absNorm v.asIdeal : ℝ≥0) ≠ 0 :=
    NumberField.HeightOneSpectrum.absNorm_ne_zero v
  have hge : WithZero.exp (1 : ℤ) ≤ Valued.v x := by
    cases h : Valued.v x with
    | zero =>
      rw [h] at hx
      exact absurd hx (not_lt_of_ge zero_le)
    | coe a =>
      rw [h] at hx
      have ha : (0 : ℤ) < Multiplicative.toAdd a := by
        have : WithZero.exp (0 : ℤ) < WithZero.exp (Multiplicative.toAdd a) := hx
        exact WithZero.exp_lt_exp.mp this
      have h1a : (1 : ℤ) ≤ Multiplicative.toAdd a := by omega
      exact WithZero.exp_le_exp.mpr h1a
  have hmono := (toNNReal_strictMono h1).monotone hge
  have hexp : (toNNReal h0 (WithZero.exp (1 : ℤ)) : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [toNNReal_exp_eq h0 1, zpow_one]
    simp
  have hmono' : (toNNReal h0 (WithZero.exp (1 : ℤ)) : ℝ) ≤ (toNNReal h0 (Valued.v x) : ℝ) := by
    exact_mod_cast hmono
  rwa [hexp] at hmono'

private lemma isCompact_adicCompletionIntegers {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  have heq : (v.adicCompletionIntegers K : Set (v.adicCompletion K)) =
      Metric.closedBall (0 : v.adicCompletion K) 1 := by
    ext x
    simp only [SetLike.mem_coe, Metric.mem_closedBall, dist_zero_right, norm_le_one_iff_mem_integers]
  rw [heq]
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_, Metric.isClosed_closedBall.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set q : ℝ := (Ideal.absNorm v.asIdeal : ℝ)
  have hq1 : 1 < q := by
    dsimp only [q]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hqinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min hε zero_lt_one) hqinv_lt
  set δ : ℝ := q⁻¹ ^ k
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_eps : δ < ε := lt_of_lt_of_le hk (min_le_left _ _)
  have hδ_lt_one : δ < 1 := lt_of_lt_of_le hk (min_le_right _ _)
  have hfin_quot : Finite ((𝓞 K) ⧸ (v.asIdeal ^ k)) :=
    (v.asIdeal ^ k).finiteQuotientOfFreeOfNeBot (pow_ne_zero k v.ne_bot)
  let rep : (𝓞 K) ⧸ (v.asIdeal ^ k) → 𝓞 K := fun c => Quotient.out c
  let emb : 𝓞 K → v.adicCompletion K := fun r => algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K r)
  refine ⟨Set.range (emb ∘ rep), Set.finite_range _, ?_⟩
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hdense := HeightOneSpectrum.denseRange_algebraMap (K := K) v
  obtain ⟨y, hy_dist⟩ : ∃ y : K, dist (algebraMap K (v.adicCompletion K) y) x < δ := by
    obtain ⟨y, hy⟩ := hdense.exists_mem_open Metric.isOpen_ball ⟨x, Metric.mem_ball_self hδ_pos⟩
    exact ⟨y, hy⟩
  have h1nn : (1 : ℝ≥0) < (Ideal.absNorm v.asIdeal : ℝ≥0) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have h0nn : (Ideal.absNorm v.asIdeal : ℝ≥0) ≠ 0 :=
    NumberField.HeightOneSpectrum.absNorm_ne_zero v
  have hnorm_y_sub_x : ‖algebraMap K (v.adicCompletion K) y - x‖ < δ := by
    rwa [dist_eq_norm] at hy_dist
  have hval_sub_le : Valued.v (algebraMap K (v.adicCompletion K) y - x) ≤ 1 := by
    rw [← HeightOneSpectrum.mem_adicCompletionIntegers, ← norm_le_one_iff_mem_integers]
    linarith
  have hval_x_le : Valued.v x ≤ 1 := by
    rw [← HeightOneSpectrum.mem_adicCompletionIntegers, ← norm_le_one_iff_mem_integers]
    exact hx
  have hval_y_le : v.valuation K y ≤ 1 := by
    have h1 : Valued.v (algebraMap K (v.adicCompletion K) y) ≤ 1 := by
      have : algebraMap K (v.adicCompletion K) y =
          (algebraMap K (v.adicCompletion K) y - x) + x := by ring
      rw [this]
      exact le_trans ((Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).map_add _ _)
        (max_le hval_sub_le hval_x_le)
    rwa [valued_algebraMap] at h1
  have hy_subring : y ∈ HeightOneSpectrum.valuationSubringAtPrime K v := by
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    exact hval_y_le
  obtain ⟨a, b, hb_notMem, hy_eq⟩ :
      ∃ (a b : 𝓞 K), b ∉ v.asIdeal ∧ y = algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b := by
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ :=
      IsLocalization.surj v.asIdeal.primeCompl (⟨y, hy_subring⟩ : HeightOneSpectrum.valuationSubringAtPrime K v)
    have habK : y * algebraMap (𝓞 K) K b = algebraMap (𝓞 K) K a := congrArg Subtype.val hab
    have hbne : algebraMap (𝓞 K) K b ≠ 0 := by
      intro hb0
      have : b = 0 := (FaithfulSMul.algebraMap_injective (𝓞 K) K) (by simpa using hb0)
      subst this
      exact hb v.asIdeal.zero_mem
    refine ⟨a, b, hb, ?_⟩
    exact eq_div_of_mul_eq hbne habK
  have hcop : IsCoprime (Ideal.span ({b} : Set (𝓞 K))) (v.asIdeal ^ k) := by
    apply IsCoprime.pow_right
    rw [Ideal.isCoprime_iff_sup_eq]
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have hne : Ideal.span ({b} : Set (𝓞 K)) ⊔ v.asIdeal ≠ v.asIdeal := by
      intro heq
      apply hb_notMem
      have hb_mem : b ∈ Ideal.span ({b} : Set (𝓞 K)) ⊔ v.asIdeal :=
        Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton b))
      rwa [heq] at hb_mem
    by_contra hntop
    exact hne (hmax.eq_of_le hntop le_sup_right).symm
  have hcop' : ∃ r : 𝓞 K, 1 - r * b ∈ v.asIdeal ^ k := by
    rw [Ideal.isCoprime_iff_exists] at hcop
    obtain ⟨u, hu, m, hm, hum⟩ := hcop
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨r, rfl⟩ := hu
    refine ⟨r, ?_⟩
    have : 1 - r * b = m := by linear_combination -hum
    rwa [this]
  obtain ⟨r, hr⟩ := hcop'
  set c : 𝓞 K := a * r
  set a₀ : 𝓞 K := rep (Ideal.Quotient.mk (v.asIdeal ^ k) c)
  have hca₀ : c - a₀ ∈ v.asIdeal ^ k := by
    rw [← Ideal.Quotient.eq]
    exact (Quotient.out_eq (Ideal.Quotient.mk (v.asIdeal ^ k) c)).symm
  have hdiff_mem : a - b * a₀ ∈ v.asIdeal ^ k := by
    have h1 : a - b * a₀ = a * (1 - r * b) + b * (c - a₀) := by
      dsimp only [c]; ring
    rw [h1]
    exact (v.asIdeal ^ k).add_mem ((v.asIdeal ^ k).mul_mem_left a hr)
      ((v.asIdeal ^ k).mul_mem_left b hca₀)
  have hb0 : algebraMap (𝓞 K) K b ≠ 0 := by
    intro hb0
    have : b = 0 := (FaithfulSMul.algebraMap_injective (𝓞 K) K) (by simpa using hb0)
    subst this
    exact hb_notMem (v.asIdeal.zero_mem)
  have hval_b : v.intValuation b = 1 := (v.intValuation_eq_one_iff).mpr hb_notMem
  have hval_diff : v.intValuation (a - b * a₀) ≤ WithZero.exp (-(k : ℤ)) := by
    rwa [HeightOneSpectrum.intValuation_le_pow_iff_mem]
  have hnorm_y_a0 : ‖algebraMap K (v.adicCompletion K) y - emb a₀‖ ≤ δ := by
    have hsub_K : y - algebraMap (𝓞 K) K a₀ =
        algebraMap (𝓞 K) K (a - b * a₀) / algebraMap (𝓞 K) K b := by
      rw [hy_eq, map_sub, map_mul]
      field_simp
    have hsub_C : algebraMap K (v.adicCompletion K) y - emb a₀ =
        algebraMap K (v.adicCompletion K) (y - algebraMap (𝓞 K) K a₀) := by
      simp [emb, map_sub]
    rw [hsub_C, hsub_K, FinitePlace.norm_def, valued_algebraMap,
      map_div₀, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
      hval_b, div_one]
    have hmono := (toNNReal_strictMono h1nn).monotone hval_diff
    have hmono' : (toNNReal h0nn (v.intValuation (a - b * a₀)) : ℝ) ≤
        (toNNReal h0nn (WithZero.exp (-(k : ℤ))) : ℝ) := by exact_mod_cast hmono
    have hrhs : (toNNReal h0nn (WithZero.exp (-(k : ℤ))) : ℝ) = δ := by
      rw [toNNReal_exp_eq h0nn (-(k : ℤ))]
      simp [δ, q, zpow_neg, inv_pow]
    rwa [hrhs] at hmono'
  have hnorm_x_a0 : ‖x - emb a₀‖ ≤ δ := by
    have htri : x - emb a₀ = -(algebraMap K (v.adicCompletion K) y - x) +
        (algebraMap K (v.adicCompletion K) y - emb a₀) := by ring
    have hmax : Valued.v (x - emb a₀) ≤
        max (Valued.v (algebraMap K (v.adicCompletion K) y - x))
          (Valued.v (algebraMap K (v.adicCompletion K) y - emb a₀)) := by
      rw [htri]
      have h1 : Valued.v (-(algebraMap K (v.adicCompletion K) y - x) +
            (algebraMap K (v.adicCompletion K) y - emb a₀)) ≤
          max (Valued.v (-(algebraMap K (v.adicCompletion K) y - x)))
            (Valued.v (algebraMap K (v.adicCompletion K) y - emb a₀)) :=
        (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).map_add _ _
      rwa [Valuation.map_neg] at h1
    have hnorm_le_max : ‖x - emb a₀‖ ≤
        max ‖algebraMap K (v.adicCompletion K) y - x‖
          ‖algebraMap K (v.adicCompletion K) y - emb a₀‖ := by
      rw [FinitePlace.norm_def, FinitePlace.norm_def, FinitePlace.norm_def]
      have hm := (toNNReal_strictMono h1nn).monotone hmax
      rw [Monotone.map_max (toNNReal_strictMono h1nn).monotone] at hm
      exact_mod_cast hm
    exact le_trans hnorm_le_max (max_le hnorm_y_sub_x.le hnorm_y_a0)
  rw [Set.mem_iUnion₂]
  refine ⟨emb a₀, ⟨Ideal.Quotient.mk (v.asIdeal ^ k) c, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact lt_of_le_of_lt hnorm_x_a0 hδ_lt_eps

private lemma isCompact_closedBall_adicCompletion {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (B : ℝ) :
    IsCompact (Metric.closedBall (0 : v.adicCompletion K) B) := by
  obtain ⟨π, hπ_mem, hπ_ne⟩ : ∃ π : 𝓞 K, π ∈ v.asIdeal ∧ π ≠ 0 := by
    have hne : v.asIdeal ≠ ⊥ := v.ne_bot
    by_contra hall
    apply hne
    rw [Submodule.eq_bot_iff]
    intro π hπ
    by_contra hne0
    exact hall ⟨π, hπ, hne0⟩
  set p : v.adicCompletion K := algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K π)
  have hp_pos : 0 < ‖p‖ := by
    rw [norm_pos_iff]
    intro h0
    have : algebraMap (𝓞 K) K π = 0 :=
      (RingHom.injective (algebraMap K (v.adicCompletion K))) (by simpa [p] using h0)
    exact hπ_ne ((FaithfulSMul.algebraMap_injective (𝓞 K) K) (by simpa using this))
  have hp_lt_one : ‖p‖ < 1 := by
    dsimp only [p]
    rw [FinitePlace.norm_def, valued_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap]
    have h1nn : (1 : ℝ≥0) < (Ideal.absNorm v.asIdeal : ℝ≥0) :=
      NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
    have hlt : v.intValuation π < 1 := (v.intValuation_lt_one_iff_mem π).mpr hπ_mem
    have hs := (toNNReal_strictMono h1nn) hlt
    rw [map_one] at hs
    exact_mod_cast hs
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (max B 1)⁻¹ by positivity) hp_lt_one
  have hsub : Metric.closedBall (0 : v.adicCompletion K) B ⊆
      (fun z : v.adicCompletion K => (p ^ m)⁻¹ * z) ''
        (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    refine ⟨p ^ m * x, ?_, ?_⟩
    · rw [SetLike.mem_coe, ← norm_le_one_iff_mem_integers, norm_mul, norm_pow]
      have hB : B ≤ max B 1 := le_max_left B 1
      have hmax_pos : (0 : ℝ) < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
      have hpm : ‖p‖ ^ m * max B 1 < 1 := by
        have := mul_lt_mul_of_pos_right hm hmax_pos
        rwa [inv_mul_cancel₀ hmax_pos.ne'] at this
      have hx_le : ‖x‖ ≤ max B 1 := le_trans hx hB
      have hmul : ‖p‖ ^ m * ‖x‖ ≤ ‖p‖ ^ m * max B 1 :=
        mul_le_mul_of_nonneg_left hx_le (by positivity)
      linarith
    · dsimp only
      have hpne : p ^ m ≠ 0 := pow_ne_zero m (norm_pos_iff.mp hp_pos)
      rw [← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
  have hcomp_img : IsCompact ((fun z : v.adicCompletion K => (p ^ m)⁻¹ * z) ''
      (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :=
    (isCompact_adicCompletionIntegers v).image (continuous_const.mul continuous_id)
  exact hcomp_img.of_isClosed_subset Metric.isClosed_closedBall hsub

private lemma isCompact_finiteAdele_bounded {K : Type} [Field K] [NumberField K] (B : ℝ) :
    IsCompact {a : FiniteAdeleRing (𝓞 K) K | ∀ v : HeightOneSpectrum (𝓞 K), ‖a v‖ ≤ B} := by
  let S : Set (HeightOneSpectrum (𝓞 K)) := {v | Ideal.absNorm v.asIdeal ≤ ⌊B⌋₊}
  have hS_fin : S.Finite := by
    have hI_fin : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ ⌊B⌋₊}.Finite :=
      Ideal.finite_setOfPred_absNorm_le ⌊B⌋₊
    have hinj : Function.Injective (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) :=
      fun _ _ h => HeightOneSpectrum.ext h
    exact hI_fin.preimage (hinj.injOn)
  have hcofin : Filter.cofinite ≤ Filter.principal Sᶜ := by
    rw [Filter.le_principal_iff, Filter.mem_cofinite, compl_compl]
    exact hS_fin
  let P_S := RestrictedProduct (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) (Filter.principal Sᶜ)
  let Q : Set P_S := {a | ∀ v : HeightOneSpectrum (𝓞 K), ‖a v‖ ≤ B}
  have hQ_comp : IsCompact Q := by
    have hpi : IsCompact (Set.univ.pi fun v : HeightOneSpectrum (𝓞 K) =>
        Metric.closedBall (0 : v.adicCompletion K) B) :=
      isCompact_univ_pi fun v => isCompact_closedBall_adicCompletion v B
    have hsub_range : Set.univ.pi (fun v : HeightOneSpectrum (𝓞 K) =>
        Metric.closedBall (0 : v.adicCompletion K) B) ⊆
        Set.range ((↑) : P_S → ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K) := by
      intro f hf
      have hmem : ∀ᶠ v in Filter.principal Sᶜ, f v ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
        rw [Filter.eventually_principal]
        intro v hv
        have hfv : ‖f v‖ ≤ B := by
          have := hf v (Set.mem_univ v)
          rwa [Metric.mem_closedBall, dist_zero_right] at this
        by_contra hnot
        have hge := norm_gt_absNorm_of_notMem_integers v hnot
        have hlt_floor : ⌊B⌋₊ < Ideal.absNorm v.asIdeal := by
          by_contra hle
          exact hv (not_lt.mp hle)
        have hB_lt : B < (Ideal.absNorm v.asIdeal : ℝ) := by
          have : B < (⌊B⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one B
          have : (⌊B⌋₊ : ℝ) + 1 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hlt_floor
          linarith
        linarith
      exact ⟨⟨f, hmem⟩, rfl⟩
    have hpre : ((↑) : P_S → ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K) ⁻¹'
        (Set.univ.pi fun v : HeightOneSpectrum (𝓞 K) => Metric.closedBall (0 : v.adicCompletion K) B) = Q := by
      ext a
      simp [Q, Metric.mem_closedBall, dist_zero_right]
    rw [← hpre]
    exact (RestrictedProduct.isEmbedding_coe_of_principal.isCompact_preimage_iff hsub_range).mpr hpi
  have himg_eq : RestrictedProduct.inclusion (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (fun v : HeightOneSpectrum (𝓞 K) => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) hcofin '' Q =
      {a : FiniteAdeleRing (𝓞 K) K | ∀ v : HeightOneSpectrum (𝓞 K), ‖a v‖ ≤ B} := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩ v
      exact hx v
    · intro ha
      have hmem : ∀ᶠ v in Filter.principal Sᶜ, a v ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
        rw [Filter.eventually_principal]
        intro v hv
        by_contra hnot
        have hge := norm_gt_absNorm_of_notMem_integers v hnot
        have hlt_floor : ⌊B⌋₊ < Ideal.absNorm v.asIdeal := by
          by_contra hle; exact hv (not_lt.mp hle)
        have hB_lt : B < (Ideal.absNorm v.asIdeal : ℝ) := by
          have : B < (⌊B⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one B
          have : (⌊B⌋₊ : ℝ) + 1 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hlt_floor
          linarith
        have hav : ‖a v‖ ≤ B := ha v
        linarith
      exact ⟨⟨a.1, hmem⟩, fun v => ha v, rfl⟩
  rw [← himg_eq]
  exact hQ_comp.image (RestrictedProduct.continuous_inclusion hcofin)

private lemma discrete_addSubgroup_of_finite_inter_closedBall {E : Type*} [NormedAddCommGroup E]
    (V : AddSubgroup E) (hfin : ((V : Set E) ∩ Metric.closedBall (0 : E) 1).Finite) :
    DiscreteTopology V := by
  have hopen_zero : IsOpen ({(0 : V)} : Set V) := by
    let F : Set E := ((V : Set E) ∩ Metric.closedBall (0 : E) 1) \ {0}
    have hF_closed : IsClosed F := (hfin.subset Set.sdiff_subset).isClosed
    let W : Set E := Metric.ball (0 : E) 1 \ F
    have hW_open : IsOpen W := Metric.isOpen_ball.sdiff hF_closed
    have hpre : ((↑) : V → E) ⁻¹' W = {(0 : V)} := by
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, W, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
        F, Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_singleton_iff, Subtype.ext_iff,
        ZeroMemClass.coe_zero]
      constructor
      · rintro ⟨hlt, hnot⟩
        by_contra hne
        exact hnot ⟨⟨hx, hlt.le⟩, hne⟩
      · rintro rfl
        exact ⟨by simp, fun h => h.2 rfl⟩
    rw [← hpre]
    exact hW_open.preimage continuous_subtype_val
  rw [discreteTopology_iff_isOpen_singleton]
  intro v
  have htrans : (fun w : V => w - v) ⁻¹' {(0 : V)} = {v} := by
    ext w; simp [sub_eq_zero]
  rw [← htrans]
  exact hopen_zero.preimage (continuous_id.sub continuous_const)

private lemma addGroup_fg_of_ker_range {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (hker : AddGroup.FG f.ker) (hrange : AddGroup.FG f.range) :
    AddGroup.FG G := by
  obtain ⟨sK, hsK⟩ := hker
  obtain ⟨sR, hsR⟩ := hrange
  classical
  let lift : f.range → G := fun y => Classical.choose y.2
  have hlift : ∀ y : f.range, f (lift y) = y.1 := fun y => Classical.choose_spec y.2
  set S_K : Finset G := sK.image Subtype.val
  set S_R : Finset G := sR.image lift
  refine ⟨S_K ∪ S_R, ?_⟩
  rw [eq_top_iff]
  intro g _
  have hfg : (⟨f g, ⟨g, rfl⟩⟩ : f.range) ∈ AddSubgroup.closure (sR : Set f.range) := by
    rw [hsR]; trivial
  have hmem_image : ∀ r : f.range,
      r ∈ AddSubgroup.closure (sR : Set f.range) →
      ∃ g' ∈ AddSubgroup.closure (S_R : Set G), f g' = r.1 := by
    intro r hr
    refine AddSubgroup.closure_induction
      (p := fun r _ => ∃ g' ∈ AddSubgroup.closure (S_R : Set G), f g' = r.1)
      ?_ ?_ ?_ ?_ hr
    · intro y hy
      refine ⟨lift y, AddSubgroup.subset_closure ?_, hlift y⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem lift hy)
    · exact ⟨0, AddSubgroup.zero_mem _, map_zero f⟩
    · rintro _ _ _ _ ⟨g₁, hg₁, h1⟩ ⟨g₂, hg₂, h2⟩
      exact ⟨g₁ + g₂, AddSubgroup.add_mem _ hg₁ hg₂, by rw [map_add, h1, h2]; rfl⟩
    · rintro _ _ ⟨g₁, hg₁, h1⟩
      exact ⟨-g₁, AddSubgroup.neg_mem _ hg₁, by rw [map_neg, h1]; rfl⟩
  obtain ⟨g', hg', hfg'⟩ := hmem_image ⟨f g, ⟨g, rfl⟩⟩ hfg
  have hker_mem : (⟨g - g', by rw [AddMonoidHom.mem_ker, map_sub, hfg', sub_self]⟩ : f.ker) ∈
      AddSubgroup.closure (sK : Set f.ker) := by
    rw [hsK]; trivial
  have hker_in : g - g' ∈ AddSubgroup.closure (S_K : Set G) := by
    have hmap : AddSubgroup.map f.ker.subtype (AddSubgroup.closure (sK : Set f.ker)) =
        AddSubgroup.closure (f.ker.subtype '' (sK : Set f.ker)) :=
      AddMonoidHom.map_closure f.ker.subtype (sK : Set f.ker)
    have hmem : g - g' ∈ AddSubgroup.map f.ker.subtype (AddSubgroup.closure (sK : Set f.ker)) :=
      ⟨⟨g - g', by rw [AddMonoidHom.mem_ker, map_sub, hfg', sub_self]⟩, hker_mem, rfl⟩
    rw [hmap] at hmem
    simpa [S_K, Finset.coe_image] using hmem
  have h1 : g - g' ∈ AddSubgroup.closure ((S_K ∪ S_R : Finset G) : Set G) :=
    AddSubgroup.closure_mono (by simp [Finset.coe_union]) hker_in
  have h2 : g' ∈ AddSubgroup.closure ((S_K ∪ S_R : Finset G) : Set G) :=
    AddSubgroup.closure_mono (by simp [Finset.coe_union]) hg'
  have hsum := AddSubgroup.add_mem _ h1 h2
  rwa [sub_add_cancel] at hsum

theorem w_main : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ)
    (U : AddSubgroup (Fin n → AdeleRing (𝓞 K) K)), DiscreteTopology U →
    (∃ B : ℝ, 0 < B ∧
      ∀ u ∈ U, ∀ (v : HeightOneSpectrum (𝓞 K)) (i : Fin n), ‖(u i).2 v‖ ≤ B) →
    AddGroup.FG U := by
  intro K _ _ n U hdisc ⟨B, _, hB⟩
  have : T2Space (FiniteAdeleRing (𝓞 K) K) :=
    T2Space.of_injective_continuous (fun a b h => DFunLike.ext' h)
      RestrictedProduct.continuous_coe
  have : T2Space (InfiniteAdeleRing K) := inferInstanceAs (T2Space (∀ v : InfinitePlace K, v.Completion))
  have : T2Space (AdeleRing (𝓞 K) K) := inferInstanceAs (T2Space (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K))
  have hU_closed : IsClosed (U : Set (Fin n → AdeleRing (𝓞 K) K)) :=
    AddSubgroup.isClosed_of_discrete
  let C_fin : Set (Fin n → FiniteAdeleRing (𝓞 K) K) :=
    Set.univ.pi fun _ => {a : FiniteAdeleRing (𝓞 K) K | ∀ v : HeightOneSpectrum (𝓞 K), ‖a v‖ ≤ B}
  have hC_comp : IsCompact C_fin :=
    isCompact_univ_pi fun _ => isCompact_finiteAdele_bounded B
  let E := Fin n → InfinitePlace K → ℂ
  let embInf : (Fin n → InfiniteAdeleRing K) →+ E :=
    { toFun := fun x i v => InfinitePlace.Completion.extensionEmbedding v (x i v)
      map_zero' := by ext i v; exact map_zero _
      map_add' := fun x y => by ext i v; exact map_add _ _ _ }
  have hemb_isClosed : IsClosedEmbedding embInf := by
    have h1 : IsClosedEmbedding (fun (x : InfiniteAdeleRing K) (v : InfinitePlace K) =>
        InfinitePlace.Completion.extensionEmbedding v (x v)) :=
      IsClosedEmbedding.piMap
        (fun v : InfinitePlace K => (InfinitePlace.Completion.isometry_extensionEmbedding v).isClosedEmbedding)
    exact IsClosedEmbedding.piMap (fun _ : Fin n => h1)
  let splitHomeo : (Fin n → AdeleRing (𝓞 K) K) ≃ₜ
      (Fin n → InfiniteAdeleRing K) × (Fin n → FiniteAdeleRing (𝓞 K) K) :=
    { toFun := fun u => (fun i => (u i).1, fun i => (u i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun u => by ext i <;> rfl
      right_inv := fun ⟨a, b⟩ => by ext i <;> rfl
      continuous_toFun := Continuous.prodMk
        (continuous_pi fun i => continuous_fst.comp (continuous_apply i))
        (continuous_pi fun i => continuous_snd.comp (continuous_apply i))
      continuous_invFun := continuous_pi fun i =>
        ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd) }
  let π : (Fin n → AdeleRing (𝓞 K) K) →+ E :=
    { toFun := fun u => embInf (fun i => (u i).1)
      map_zero' := by ext i v; exact map_zero (InfinitePlace.Completion.extensionEmbedding v)
      map_add' := fun x y => by ext i v; exact map_add (InfinitePlace.Completion.extensionEmbedding v) _ _ }
  let πU : U →+ E := π.comp U.subtype
  have hfin_pre : ∀ L : Set E, IsCompact L → ({u : U | πU u ∈ L}).Finite := by
    intro L hL
    have hK_comp : IsCompact ((embInf ⁻¹' L) ×ˢ C_fin) :=
      (hemb_isClosed.isCompact_preimage hL).prod hC_comp
    let K_ad : Set (Fin n → AdeleRing (𝓞 K) K) := splitHomeo ⁻¹' ((embInf ⁻¹' L) ×ˢ C_fin)
    have hKad_comp : IsCompact K_ad := splitHomeo.isCompact_preimage.mpr hK_comp
    have hUK_comp : IsCompact ((U : Set (Fin n → AdeleRing (𝓞 K) K)) ∩ K_ad) :=
      hKad_comp.inter_left hU_closed
    have hpre_eq : ((↑) : U → Fin n → AdeleRing (𝓞 K) K) ⁻¹' K_ad =
        ((↑) : U → Fin n → AdeleRing (𝓞 K) K) ⁻¹' ((U : Set (Fin n → AdeleRing (𝓞 K) K)) ∩ K_ad) := by
      ext u; simp
    have hpre_sub : IsCompact (((↑) : U → Fin n → AdeleRing (𝓞 K) K) ⁻¹' K_ad) := by
      rw [hpre_eq]
      have hemb : IsInducing ((↑) : U → Fin n → AdeleRing (𝓞 K) K) := IsInducing.subtypeVal
      refine (hemb.isCompact_preimage_iff ?_).mpr hUK_comp
      intro x hx
      exact ⟨⟨x, hx.1⟩, rfl⟩
    have hsub_fin : (((↑) : U → Fin n → AdeleRing (𝓞 K) K) ⁻¹' K_ad).Finite :=
      hpre_sub.finite_of_discrete
    refine hsub_fin.subset ?_
    intro u hu
    exact ⟨hu, fun i _ v => hB u.1 u.2 v i⟩
  have hker_fg : AddGroup.FG πU.ker := by
    have hfin_ker : (πU.ker : Set U).Finite := hfin_pre {0} isCompact_singleton
    have : Finite πU.ker := hfin_ker.to_subtype
    exact AddGroup.fg_of_finite
  have hrange_disc : DiscreteTopology πU.range := by
    apply discrete_addSubgroup_of_finite_inter_closedBall
    have hball_comp : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall 0 1
    have hfin := hfin_pre (Metric.closedBall (0 : E) 1) hball_comp
    have hsub : (πU.range : Set E) ∩ Metric.closedBall (0 : E) 1 ⊆
        πU '' {u : U | πU u ∈ Metric.closedBall (0 : E) 1} := by
      rintro y ⟨⟨u, rfl⟩, hy⟩
      exact ⟨u, hy, rfl⟩
    exact (hfin.image πU).subset hsub
  have hrange_fg : AddGroup.FG πU.range := by
    let L : Submodule ℤ E := πU.range.toIntSubmodule
    have : DiscreteTopology L := hrange_disc
    have : Module.Finite ℤ L := instModuleFinite_of_discrete_submodule L
    have hfg : Submodule.FG (⊤ : Submodule ℤ L) := Module.Finite.fg_top
    obtain ⟨s, hs⟩ := hfg
    refine ⟨s, ?_⟩
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    have hx : x ∈ Submodule.span ℤ (s : Set L) := by rw [hs]; trivial
    refine Submodule.span_induction (p := fun y _ => y ∈ AddSubgroup.closure (s : Set L)) ?_ ?_ ?_ ?_ hx
    · intro y hy; exact AddSubgroup.subset_closure hy
    · exact AddSubgroup.zero_mem _
    · intro y z _ _ hy hz; exact AddSubgroup.add_mem _ hy hz
    · intro c y _ hy; exact zsmul_mem hy c
  exact addGroup_fg_of_ker_range πU hker_fg hrange_fg

end Proof289013

end OMA.S_mo_289013

theorem OMA.solution : type_of% @OMA.S_mo_289013.main := OMA.S_mo_289013.w_main

