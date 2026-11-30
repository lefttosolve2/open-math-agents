import OMAStatements.S_mo_456991
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.S_mo_456991

private lemma totalVariation_sub_le {X : Type} [MeasurableSpace X] (μ ν : SignedMeasure X) :
    (μ - ν).totalVariation ≤ μ.totalVariation + ν.totalVariation := by
  rw [sub_eq_add_neg, SignedMeasure.totalVariation_eq_variation,
    SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation]
  refine (VectorMeasure.variation_add_le).trans ?_
  rw [← SignedMeasure.totalVariation_eq_variation (-ν), SignedMeasure.totalVariation_neg,
    SignedMeasure.totalVariation_eq_variation]

private lemma integrable_lip_of_moment {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {x₀ : X} {μ : SignedMeasure X} {f : X → ℝ}
    (hf : LipschitzWith 1 f) (hf0 : f x₀ = 0)
    (hmom : ∫⁻ x, ENNReal.ofReal (dist x x₀) ∂μ.totalVariation < ⊤) :
    Integrable f μ.toJordanDecomposition.posPart ∧
      Integrable f μ.toJordanDecomposition.negPart := by
  have hbound : ∀ x : X, ‖f x‖ₑ ≤ ENNReal.ofReal (dist x x₀) := by
    intro x
    have h1 : dist (f x) (f x₀) ≤ 1 * dist x x₀ := hf.dist_le_mul x x₀
    rw [hf0, Real.dist_eq, sub_zero, one_mul] at h1
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal h1
  have htot : HasFiniteIntegral f μ.totalVariation := by
    rw [HasFiniteIntegral]
    exact lt_of_le_of_lt (lintegral_mono hbound) hmom
  have hpos_le : μ.toJordanDecomposition.posPart ≤ μ.totalVariation := by
    change μ.toJordanDecomposition.posPart ≤
      μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart
    exact Measure.le_add_right le_rfl
  have hneg_le : μ.toJordanDecomposition.negPart ≤ μ.totalVariation := by
    change μ.toJordanDecomposition.negPart ≤
      μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart
    exact Measure.le_add_left le_rfl
  exact ⟨⟨hf.continuous.aestronglyMeasurable, htot.mono_measure hpos_le⟩,
    ⟨hf.continuous.aestronglyMeasurable, htot.mono_measure hneg_le⟩⟩

private lemma sInt_neg {X : Type} [MeasurableSpace X] (μ : SignedMeasure X) (f : X → ℝ) :
    sInt (-μ) f = -sInt μ f := by
  unfold sInt
  rw [SignedMeasure.toJordanDecomposition_neg, JordanDecomposition.neg_posPart,
    JordanDecomposition.neg_negPart]
  ring

private lemma sInt_add {X : Type} [MeasurableSpace X] (μ ν : SignedMeasure X) (f : X → ℝ)
    (hμp : Integrable f μ.toJordanDecomposition.posPart)
    (hμn : Integrable f μ.toJordanDecomposition.negPart)
    (hνp : Integrable f ν.toJordanDecomposition.posPart)
    (hνn : Integrable f ν.toJordanDecomposition.negPart)
    (hsp : Integrable f (μ + ν).toJordanDecomposition.posPart)
    (hsn : Integrable f (μ + ν).toJordanDecomposition.negPart) :
    sInt (μ + ν) f = sInt μ f + sInt ν f := by
  have hmeas_eq :
      (μ + ν).toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart +
        ν.toJordanDecomposition.negPart =
      (μ + ν).toJordanDecomposition.negPart + μ.toJordanDecomposition.posPart +
        ν.toJordanDecomposition.posPart := by
    ext s hs
    have heq_real :
        ((μ + ν).toJordanDecomposition.posPart.real s) -
          ((μ + ν).toJordanDecomposition.negPart.real s) =
        (μ.toJordanDecomposition.posPart.real s - μ.toJordanDecomposition.negPart.real s) +
          (ν.toJordanDecomposition.posPart.real s - ν.toJordanDecomposition.negPart.real s) := by
      have h1 : (μ + ν) s = μ s + ν s := rfl
      have h2 : ∀ (ρ : SignedMeasure X),
          ρ s = ρ.toJordanDecomposition.posPart.real s - ρ.toJordanDecomposition.negPart.real s := by
        intro ρ
        conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition ρ]
        rw [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hs]
      rw [← h2 (μ + ν), ← h2 μ, ← h2 ν]
      exact h1
    have hsum_real :
        (μ + ν).toJordanDecomposition.posPart.real s + μ.toJordanDecomposition.negPart.real s +
          ν.toJordanDecomposition.negPart.real s =
        (μ + ν).toJordanDecomposition.negPart.real s + μ.toJordanDecomposition.posPart.real s +
          ν.toJordanDecomposition.posPart.real s := by
      linarith
    simp only [Measure.add_apply]
    have htoReal : ∀ (m : Measure X) [IsFiniteMeasure m],
        ENNReal.ofReal (m.real s) = m s := fun m _ => by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top m s)]
    have hnn : ∀ (m : Measure X), 0 ≤ m.real s := fun m => ENNReal.toReal_nonneg
    have hlhs_nn : 0 ≤ (μ + ν).toJordanDecomposition.posPart.real s +
        μ.toJordanDecomposition.negPart.real s := add_nonneg (hnn _) (hnn _)
    have hrhs_nn : 0 ≤ (μ + ν).toJordanDecomposition.negPart.real s +
        μ.toJordanDecomposition.posPart.real s := add_nonneg (hnn _) (hnn _)
    have hof := congrArg ENNReal.ofReal hsum_real
    rw [ENNReal.ofReal_add hlhs_nn (hnn _),
      ENNReal.ofReal_add (hnn _) (hnn _),
      ENNReal.ofReal_add hrhs_nn (hnn _),
      ENNReal.ofReal_add (hnn _) (hnn _)] at hof
    simpa only [htoReal] using hof
  have hint_eq := congrArg (fun m => ∫ x, f x ∂m) hmeas_eq
  rw [integral_add_measure (hsp.add_measure hμn) hνn, integral_add_measure hsp hμn,
    integral_add_measure (hsn.add_measure hμp) hνp, integral_add_measure hsn hμp] at hint_eq
  unfold sInt
  linarith

private lemma dirac_diff_props {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {x₀ a : X} (ha : a ≠ x₀) {c : ℝ} (hc0 : 0 < c) (hc1 : 2 * c ≤ 1)
    (hmom : c * dist a x₀ ≤ 1) :
    ∃ σ : SignedMeasure X, σ ∈ M x₀ ∧ ∀ (f : X → ℝ), Continuous f → sInt σ f = c * (f a - f x₀) := by
  let mPos : Measure X := ENNReal.ofReal c • Measure.dirac a
  let mNeg : Measure X := ENNReal.ofReal c • Measure.dirac x₀
  have : IsFiniteMeasure mPos := ⟨by simp [mPos]⟩
  have : IsFiniteMeasure mNeg := ⟨by simp [mNeg]⟩
  let σ : SignedMeasure X := mPos.toSignedMeasure - mNeg.toSignedMeasure
  have hmut : mPos.MutuallySingular mNeg := by
    refine ⟨{a}ᶜ, (measurableSet_singleton a).compl, ?_, ?_⟩
    · simp [mPos]
    · simp [mNeg, ha.symm]
  let j : JordanDecomposition X := ⟨mPos, mNeg, hmut⟩
  have hjσ : j.toSignedMeasure = σ := rfl
  have hjd : σ.toJordanDecomposition = j := by
    rw [← hjσ]
    simp
  have htv : σ.totalVariation = mPos + mNeg := by
    change σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart = mPos + mNeg
    rw [hjd]
  have hinner : σ.totalVariation.InnerRegular := by
    rw [htv]
    refine ⟨fun s hs r hr => ?_⟩
    by_cases ha_s : a ∈ s <;> by_cases hx_s : x₀ ∈ s
    · have hpair_c : IsCompact ({a, x₀} : Set X) := (Set.toFinite ({a, x₀} : Set X)).isCompact
      refine ⟨{a, x₀}, Set.pair_subset ha_s hx_s, hpair_c, ?_⟩
      have heq : (mPos + mNeg) {a, x₀} = (mPos + mNeg) s := by
        simp [mPos, mNeg, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hpair_c.measurableSet,
          ha_s, hx_s]
      rwa [heq]
    · refine ⟨{a}, Set.singleton_subset_iff.mpr ha_s, isCompact_singleton, ?_⟩
      have heq : (mPos + mNeg) {a} = (mPos + mNeg) s := by
        simp [mPos, mNeg, Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (measurableSet_singleton a), ha_s, hx_s, ha.symm]
      rwa [heq]
    · refine ⟨{x₀}, Set.singleton_subset_iff.mpr hx_s, isCompact_singleton, ?_⟩
      have heq : (mPos + mNeg) {x₀} = (mPos + mNeg) s := by
        simp [mPos, mNeg, Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (measurableSet_singleton x₀), ha_s, hx_s, ha]
      rwa [heq]
    · refine ⟨∅, Set.empty_subset s, isCompact_empty, ?_⟩
      have heq : (mPos + mNeg) ∅ = (mPos + mNeg) s := by
        simp [mPos, mNeg, Measure.dirac_apply' _ hs, ha_s, hx_s]
      rwa [heq]
  have huniv : σ Set.univ = 0 := by
    change (mPos.toSignedMeasure - mNeg.toSignedMeasure) Set.univ = 0
    rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ]
    simp [mPos, mNeg]
  have htv_univ : σ.totalVariation Set.univ ≤ 1 := by
    rw [htv]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, mPos, mNeg,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (le_of_lt hc0) (le_of_lt hc0), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmom_le : ∫⁻ x, ENNReal.ofReal (dist x x₀) ∂σ.totalVariation ≤ 1 := by
    have hmeas : Measurable (fun x : X => ENNReal.ofReal (dist x x₀)) :=
      (continuous_dist.comp (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal
    rw [htv, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' a hmeas, lintegral_dirac' x₀ hmeas]
    simp only [dist_self, ENNReal.ofReal_zero, mul_zero, add_zero, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (le_of_lt hc0), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hmom
  refine ⟨σ, ⟨hinner, huniv, htv_univ, hmom_le⟩, fun f hf => ?_⟩
  unfold sInt
  rw [hjd]
  change (∫ x, f x ∂mPos) - (∫ x, f x ∂mNeg) = c * (f a - f x₀)
  simp only [mPos, mNeg, integral_smul_measure, ENNReal.toReal_ofReal (le_of_lt hc0), smul_eq_mul,
    integral_dirac' _ a hf.stronglyMeasurable, integral_dirac' _ x₀ hf.stronglyMeasurable]
  ring

private lemma not_krCompact_of_sep {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {x₀ : X} {u : ℕ → SignedMeasure X} (hu : ∀ n, u n ∈ M x₀)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ n m : ℕ, n < m →
      ∃ f : X → ℝ, LipschitzWith 1 f ∧ f x₀ = 0 ∧ δ ≤ sInt (u m) f - sInt (u n) f) :
    ¬ KRCompact X x₀ := by
  intro hcomp
  rcases hcomp u hu with ⟨μ, hμM, φ, hφmono, htend⟩
  have hball : ∀ᶠ k in atTop, KR x₀ (u (φ k) - μ) < ((δ / 3 : ℝ) : EReal) :=
    htend.eventually (Iio_mem_nhds (by exact_mod_cast (by linarith : (0 : ℝ) < δ / 3)))
  rcases Filter.eventually_atTop.mp hball with ⟨K, hK⟩
  have hlt1 : KR x₀ (u (φ K) - μ) < ((δ / 3 : ℝ) : EReal) := hK K le_rfl
  have hlt2 : KR x₀ (u (φ (K + 1)) - μ) < ((δ / 3 : ℝ) : EReal) := hK (K + 1) (Nat.le_succ K)
  rcases hsep (φ K) (φ (K + 1)) (hφmono (Nat.lt_succ_self K)) with ⟨f, hflip, hf0, hfge⟩
  have hmom_lt : ∀ ρ ∈ M x₀, ∫⁻ x, ENNReal.ofReal (dist x x₀) ∂ρ.totalVariation < ⊤ :=
    fun ρ hρ => lt_of_le_of_lt hρ.2.2.2 ENNReal.one_lt_top
  have hmom_sub : ∀ ρ₁ ∈ M x₀, ∀ ρ₂ ∈ M x₀,
      ∫⁻ x, ENNReal.ofReal (dist x x₀) ∂(ρ₁ - ρ₂).totalVariation < ⊤ := by
    intro ρ₁ h₁ ρ₂ h₂
    refine lt_of_le_of_lt (lintegral_mono' (totalVariation_sub_le ρ₁ ρ₂) le_rfl) ?_
    rw [lintegral_add_measure]
    exact ENNReal.add_lt_top.mpr ⟨hmom_lt ρ₁ h₁, hmom_lt ρ₂ h₂⟩
  have hI_um := integrable_lip_of_moment hflip hf0 (hmom_lt _ (hu (φ (K + 1))))
  have hI_un := integrable_lip_of_moment hflip hf0 (hmom_lt _ (hu (φ K)))
  have hI_μ := integrable_lip_of_moment hflip hf0 (hmom_lt _ hμM)
  have hI_mμ := integrable_lip_of_moment hflip hf0 (hmom_sub _ (hu (φ (K + 1))) _ hμM)
  have hI_nμ := integrable_lip_of_moment hflip hf0 (hmom_sub _ (hu (φ K)) _ hμM)
  have h1 : sInt (u (φ (K + 1))) f = sInt (u (φ (K + 1)) - μ) f + sInt μ f := by
    have heq : (u (φ (K + 1)) - μ) + μ = u (φ (K + 1)) := sub_add_cancel _ _
    have hadd := sInt_add (u (φ (K + 1)) - μ) μ f hI_mμ.1 hI_mμ.2 hI_μ.1 hI_μ.2
      (by rw [heq]; exact hI_um.1) (by rw [heq]; exact hI_um.2)
    rwa [heq] at hadd
  have h2 : sInt (u (φ K)) f = sInt (u (φ K) - μ) f + sInt μ f := by
    have heq : (u (φ K) - μ) + μ = u (φ K) := sub_add_cancel _ _
    have hadd := sInt_add (u (φ K) - μ) μ f hI_nμ.1 hI_nμ.2 hI_μ.1 hI_μ.2
      (by rw [heq]; exact hI_un.1) (by rw [heq]; exact hI_un.2)
    rwa [heq] at hadd
  have hdiff : sInt (u (φ (K + 1))) f - sInt (u (φ K)) f =
      sInt (u (φ (K + 1)) - μ) f + sInt (u (φ K) - μ) (-f) := by
    have hneg : sInt (u (φ K) - μ) (-f) = -sInt (u (φ K) - μ) f := by
      unfold sInt
      simp only [Pi.neg_apply, integral_neg]
      ring
    linarith
  have hle1 : ((sInt (u (φ (K + 1)) - μ) f : ℝ) : EReal) ≤ KR x₀ (u (φ (K + 1)) - μ) :=
    le_iSup (fun g : {g : X → ℝ // LipschitzWith 1 g ∧ g x₀ = 0} =>
      ((sInt (u (φ (K + 1)) - μ) g.1 : ℝ) : EReal)) ⟨f, hflip, hf0⟩
  have hneg_lip : LipschitzWith 1 (-f) := by
    intro x y
    simpa [edist_neg_neg] using hflip x y
  have hneg_0 : (-f) x₀ = 0 := by simp [hf0]
  have hle2 : ((sInt (u (φ K) - μ) (-f) : ℝ) : EReal) ≤ KR x₀ (u (φ K) - μ) :=
    le_iSup (fun g : {g : X → ℝ // LipschitzWith 1 g ∧ g x₀ = 0} =>
      ((sInt (u (φ K) - μ) g.1 : ℝ) : EReal)) ⟨-f, hneg_lip, hneg_0⟩
  have hlt_r1 : sInt (u (φ (K + 1)) - μ) f < δ / 3 := by
    exact_mod_cast (lt_of_le_of_lt hle1 hlt2)
  have hlt_r2 : sInt (u (φ K) - μ) (-f) < δ / 3 := by
    exact_mod_cast (lt_of_le_of_lt hle2 hlt1)
  linarith

private lemma not_krCompact_real : ¬ KRCompact ℝ 0 := by
  let a : ℕ → ℝ := fun n => (2 : ℝ) ^ n
  let c : ℕ → ℝ := fun n => 1 / (2 * (2 : ℝ) ^ n)
  have hex : ∀ n : ℕ, ∃ σ : SignedMeasure ℝ,
      σ ∈ M 0 ∧ ∀ (f : ℝ → ℝ), Continuous f → sInt σ f = c n * (f (a n) - f 0) := by
    intro n
    have ha : a n ≠ 0 := by positivity
    have hc0 : 0 < c n := by dsimp [c]; positivity
    have hc1 : 2 * c n ≤ 1 := by
      dsimp [c]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      field_simp [ne_of_gt hpos]
      linarith
    have hmom : c n * dist (a n) 0 ≤ 1 := by
      dsimp [c, a]
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      field_simp [ne_of_gt hpos]
      norm_num
    exact dirac_diff_props ha hc0 hc1 hmom
  choose u hprops using hex
  refine not_krCompact_of_sep (fun n => (hprops n).1) (by norm_num : (0 : ℝ) < 1 / 4) ?_
  intro n m hnm
  let f : ℝ → ℝ := fun x => max 0 (x - a n)
  have hflip : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [f, one_mul, Real.dist_eq]
    have h1 : |max 0 (x - a n) - max 0 (y - a n)| ≤ |(x - a n) - (y - a n)| := by
      rw [abs_le]
      constructor <;> cases le_total 0 (x - a n) <;> cases le_total 0 (y - a n) <;>
        simp_all [max_eq_left, max_eq_right] <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    simpa [sub_sub_sub_cancel_right] using h1
  have hf0 : f 0 = 0 := by
    dsimp [f, a]
    exact max_eq_left (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity])
  refine ⟨f, hflip, hf0, ?_⟩
  rw [(hprops m).2 f hflip.continuous, (hprops n).2 f hflip.continuous, hf0, sub_zero, sub_zero]
  have hfn : f (a n) = 0 := by simp [f]
  have hpow : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hnm)
  have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
  have hfm : f (a m) = a m - a n := by
    dsimp [f, a]
    exact max_eq_right (by linarith)
  rw [hfn, mul_zero, sub_zero, hfm]
  dsimp [c, a]
  have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  rw [pow_succ] at hpow
  linarith

private noncomputable def basisBCF (n : ℕ) : BoundedContinuousFunction ℕ ℝ :=
  ⟨⟨fun k => if k = n then 1 else 0, continuous_of_discreteTopology⟩, 1, fun x y => by
    change |(if x = n then (1 : ℝ) else 0) - (if y = n then 1 else 0)| ≤ 1
    split_ifs <;> norm_num⟩

private lemma norm_basisBCF (n : ℕ) : ‖basisBCF n‖ = 1 := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro k; dsimp [basisBCF]; split_ifs <;> norm_num
  · have := BoundedContinuousFunction.norm_coe_le_norm (basisBCF n) n
    simpa [basisBCF] using this

private lemma dist_basisBCF {n m : ℕ} (hnm : n ≠ m) : dist (basisBCF n) (basisBCF m) = 1 := by
  rw [dist_eq_norm]
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro k
    change |basisBCF n k - basisBCF m k| ≤ 1
    dsimp [basisBCF]
    split_ifs <;> norm_num
  · have h := BoundedContinuousFunction.norm_coe_le_norm (basisBCF n - basisBCF m) n
    change |basisBCF n n - basisBCF m n| ≤ ‖basisBCF n - basisBCF m‖ at h
    simpa [basisBCF, hnm] using h

private lemma not_krCompact_closedBall_bcf
    [MeasurableSpace (BoundedContinuousFunction ℕ ℝ)]
    [BorelSpace (BoundedContinuousFunction ℕ ℝ)] :
    ¬ KRCompact (Metric.closedBall (0 : BoundedContinuousFunction ℕ ℝ) 1)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
  let B := Metric.closedBall (0 : BoundedContinuousFunction ℕ ℝ) 1
  let x₀ : B := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let pt : ℕ → B := fun n => ⟨basisBCF n, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_basisBCF]⟩
  have hex : ∀ n : ℕ, ∃ σ : SignedMeasure B,
      σ ∈ M x₀ ∧ ∀ (f : B → ℝ), Continuous f → sInt σ f = (1 / 2) * (f (pt n) - f x₀) := by
    intro n
    have ha : pt n ≠ x₀ := by
      intro h
      have h1 : basisBCF n = 0 := congrArg Subtype.val h
      have h2 := norm_basisBCF n
      rw [h1, norm_zero] at h2
      norm_num at h2
    have hmom : (1 / 2 : ℝ) * dist (pt n) x₀ ≤ 1 := by
      change (1 / 2 : ℝ) * dist (basisBCF n) 0 ≤ 1
      rw [dist_zero_right, norm_basisBCF]
      norm_num
    exact dirac_diff_props ha (by norm_num) (by norm_num) hmom
  choose u hprops using hex
  refine not_krCompact_of_sep (fun n => (hprops n).1) (by norm_num : (0 : ℝ) < 1 / 2) ?_
  intro n m hnm
  let f : B → ℝ := fun x => 1 - dist x (pt m)
  have hflip : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [f, Real.dist_eq, sub_sub_sub_cancel_left, NNReal.coe_one, one_mul]
    rw [abs_sub_comm]
    exact abs_dist_sub_le x y (pt m)
  have hf0 : f x₀ = 0 := by
    change 1 - dist (0 : BoundedContinuousFunction ℕ ℝ) (basisBCF m) = 0
    rw [dist_zero_left, norm_basisBCF, sub_self]
  refine ⟨f, hflip, hf0, ?_⟩
  rw [(hprops m).2 f hflip.continuous, (hprops n).2 f hflip.continuous, hf0, sub_zero, sub_zero]
  have hfm : f (pt m) = 1 := by simp [f]
  have hfn : f (pt n) = 0 := by
    change 1 - dist (basisBCF n) (basisBCF m) = 0
    rw [dist_basisBCF (ne_of_lt hnm), sub_self]
  rw [hfm, hfn]
  norm_num

end OMA.S_mo_456991

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456991.main) := by
  rintro (h1 | h2 | h3)
  · exact OMA.S_mo_456991.not_krCompact_real (h1 ℝ 0)
  · let _ : MeasurableSpace (BoundedContinuousFunction ℕ ℝ) := borel _
    have : BorelSpace (BoundedContinuousFunction ℕ ℝ) := ⟨rfl⟩
    exact OMA.S_mo_456991.not_krCompact_closedBall_bcf (h2 (BoundedContinuousFunction ℕ ℝ))
  · exact OMA.S_mo_456991.not_krCompact_real (h3 ℝ)
