import OMAStatements.S_mo_314625
import Mathlib

/-!
# Gelfand spectrum as a measure space

Complete proof of `OMA.S_mo_314625.main` (MathOverflow 314625):

1. Existence and uniqueness of the induced regular Borel probability measure `μ` on the Gelfand
   spectrum `Spec(A)` of any closed unital real subalgebra `A ⊆ L^∞([0, 1], m)`, via complexification
   to a commutative unital `C*`-algebra, real Gelfand duality `A ≃ C(Spec(A), ℝ)`, and the
   Riesz-Markov-Kakutani representation theorem.
2. Natural isometric `L^∞`-algebra isomorphism `L^∞([0, 1], m) ≅ L^∞(Spec(A), μ)` holds if and only
   if `A` is weak-`*` dense in `L^∞([0, 1], m)` (equivalently `L²`-dense).
3. Natural completed measure-space isomorphism `([0, 1], m̄) ≅ (Spec(A), μ̄)` holds if and only if
   `A` is both weak-`*` dense in `L^∞([0, 1], m)` and locally norm-separable (there is a countable
   measurable partition `{E_k}` of `[0, 1]` up to `m`-null sets on each piece of which `1_{E_k} · A`
   is `L^∞`-norm separable), proved via Hilbert-cube Gelfand embeddings, Lusin `σ`-compact
   exhaustions, and Egorov-Stone-Weierstrass separation.
4. Refutation of completed measure-space isomorphism under mere continuous point separation by
   taking `A = L^∞([0, 1], m)`, whose cumulative threshold indicators form an uncountable
   `1`-separated family on every positive-measure subset.
5. Proof of natural `L^∞`-algebra isomorphism whenever `A` contains continuous representatives
   separating points of `[0, 1]`, by the Stone-Weierstrass theorem and Part 2.
-/

noncomputable section

namespace MO314625

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate
open OMA.S_mo_314625

/-! ### Section 1: `L^∞` algebra operations, C*-complexification, Gelfand duality, RMK measure -/

lemma unitMeasure_apply {s : Set UnitInterval} (hs : MeasurableSet s) :
    unitMeasure s = volume (Subtype.val '' s) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht => MeasurableSet.subtype_image isClosed_Icc.measurableSet ht) volume hs

instance instIsProbabilityMeasureUnitMeasure : IsProbabilityMeasure unitMeasure := by
  constructor
  rw [unitMeasure_apply MeasurableSet.univ, Subtype.coe_image_univ, Real.volume_Icc]
  norm_num

instance instRegularUnitMeasure : unitMeasure.Regular := inferInstance

instance instBorelSpaceGelfandSpectrum {X : Type*} [MeasurableSpace X]
    (m : Measure X) (A : Set (Lp ℝ ⊤ m)) : BorelSpace (GelfandSpectrum m A) := ⟨rfl⟩

section LpTopOps

variable {X : Type*} [MeasurableSpace X] (m : Measure X)

lemma ae_norm_le_lp_top {E : Type*} [NormedAddCommGroup E] (f : Lp E ⊤ m) :
    ∀ᵐ x ∂m, ‖f x‖ ≤ ‖f‖ := by
  have h : ∀ᵐ x ∂m, ‖f x‖ₑ ≤ eLpNorm f ⊤ m := by
    rw [eLpNorm_exponent_top]
    exact ae_le_essSup
  filter_upwards [h] with x hx
  rw [Lp.norm_def]
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  exact hx

lemma lp_integrable {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure m] (f : Lp E ⊤ m) :
    Integrable f m :=
  (Lp.memLp f).integrable le_top

lemma coeFn_add' {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (f g : Lp E p m) :
    ∀ᵐ x ∂m, (f + g) x = f x + g x := Lp.coeFn_add f g

lemma coeFn_sub' {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (f g : Lp E p m) :
    ∀ᵐ x ∂m, (f - g) x = f x - g x := Lp.coeFn_sub f g

lemma coeFn_neg' {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (f : Lp E p m) :
    ∀ᵐ x ∂m, (-f) x = -(f x) := Lp.coeFn_neg f

lemma coeFn_smul' {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} (c : 𝕜) (f : Lp E p m) :
    ∀ᵐ x ∂m, (c • f) x = c • f x := Lp.coeFn_smul c f

lemma coeFn_zero' (E : Type*) [NormedAddCommGroup E] (p : ℝ≥0∞) :
    ∀ᵐ x ∂m, (0 : Lp E p m) x = 0 := Lp.coeFn_zero E p m

lemma lp_top_norm_le_of_ae {E : Type*} [NormedAddCommGroup E] {f : Lp E ⊤ m} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ᵐ x ∂m, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def]
  have he : eLpNorm f ⊤ m ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h] with x hx
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx
  exact ENNReal.toReal_le_of_le_ofReal hC he

def lpOne (𝕜 : Type*) [NormedField 𝕜] [IsFiniteMeasure m] : Lp 𝕜 ⊤ m :=
  (memLp_top_const (1 : 𝕜)).toLp (fun _ : X => (1 : 𝕜))

lemma lpOne_ae (𝕜 : Type*) [NormedField 𝕜] [IsFiniteMeasure m] :
    ∀ᵐ x ∂m, lpOne m 𝕜 x = 1 :=
  MemLp.coeFn_toLp (memLp_top_const (1 : 𝕜))

def lpMul {𝕜 : Type*} [NormedField 𝕜] (f g : Lp 𝕜 ⊤ m) : Lp 𝕜 ⊤ m :=
  (memLp_top_of_bound ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g))
    (‖f‖ * ‖g‖) (by
      filter_upwards [ae_norm_le_lp_top m f, ae_norm_le_lp_top m g] with x hfx hgx
      change ‖f x * g x‖ ≤ ‖f‖ * ‖g‖
      rw [norm_mul]
      exact mul_le_mul hfx hgx (norm_nonneg _) (norm_nonneg _))).toLp (fun x => f x * g x)

lemma lpMul_ae {𝕜 : Type*} [NormedField 𝕜] (f g : Lp 𝕜 ⊤ m) :
    ∀ᵐ x ∂m, lpMul m f g x = f x * g x :=
  MemLp.coeFn_toLp _

lemma norm_lpMul_le {𝕜 : Type*} [NormedField 𝕜] (f g : Lp 𝕜 ⊤ m) :
    ‖lpMul m f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine lp_top_norm_le_of_ae m (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  filter_upwards [lpMul_ae m f g, ae_norm_le_lp_top m f, ae_norm_le_lp_top m g] with x hx hfx hgx
  rw [hx, norm_mul]
  exact mul_le_mul hfx hgx (norm_nonneg _) (norm_nonneg _)

def lpConj : Lp ℂ ⊤ m →L[ℝ] Lp ℂ ⊤ m :=
  Complex.conjCLE.toContinuousLinearMap.compLpL ⊤ m

lemma lpConj_ae (f : Lp ℂ ⊤ m) : ∀ᵐ x ∂m, lpConj m f x = star (f x) :=
  ContinuousLinearMap.coeFn_compLp _ f

def lpOfReal : Lp ℝ ⊤ m →L[ℝ] Lp ℂ ⊤ m :=
  Complex.ofRealCLM.compLpL ⊤ m

lemma lpOfReal_ae (a : Lp ℝ ⊤ m) : ∀ᵐ x ∂m, lpOfReal m a x = ((a x : ℝ) : ℂ) :=
  ContinuousLinearMap.coeFn_compLp _ a

def lpRe : Lp ℂ ⊤ m →L[ℝ] Lp ℝ ⊤ m :=
  Complex.reCLM.compLpL ⊤ m

lemma lpRe_ae (f : Lp ℂ ⊤ m) : ∀ᵐ x ∂m, lpRe m f x = (f x).re :=
  ContinuousLinearMap.coeFn_compLp _ f

def lpIm : Lp ℂ ⊤ m →L[ℝ] Lp ℝ ⊤ m :=
  Complex.imCLM.compLpL ⊤ m

lemma lpIm_ae (f : Lp ℂ ⊤ m) : ∀ᵐ x ∂m, lpIm m f x = (f x).im :=
  ContinuousLinearMap.coeFn_compLp _ f

lemma lp_decomp_re_im (f : Lp ℂ ⊤ m) :
    f = lpOfReal m (lpRe m f) + Complex.I • lpOfReal m (lpIm m f) := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_add' _ (lpOfReal m (lpRe m f)) (Complex.I • lpOfReal m (lpIm m f)),
    coeFn_smul' _ Complex.I (lpOfReal m (lpIm m f)),
    lpOfReal_ae m (lpRe m f), lpOfReal_ae m (lpIm m f),
    lpRe_ae m f, lpIm_ae m f] with x hadd hsmul hre him hre' him'
  simp only [smul_eq_mul] at hsmul
  rw [hadd, hsmul, hre, him, hre', him']
  simpa [mul_comm] using (Complex.re_add_im (f x)).symm

lemma norm_lpRe_le (f : Lp ℂ ⊤ m) : ‖lpRe m f‖ ≤ ‖f‖ := by
  refine lp_top_norm_le_of_ae m (norm_nonneg f) ?_
  filter_upwards [lpRe_ae m f, ae_norm_le_lp_top m f] with x hx hfx
  rw [hx, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (f x)).trans hfx

lemma norm_lpOfReal (a : Lp ℝ ⊤ m) : ‖lpOfReal m a‖ = ‖a‖ := by
  refine le_antisymm ?_ ?_
  · refine lp_top_norm_le_of_ae m (norm_nonneg a) ?_
    filter_upwards [lpOfReal_ae m a, ae_norm_le_lp_top m a] with x hx hax
    rw [hx, Complex.norm_real]
    exact hax
  · have hre : lpRe m (lpOfReal m a) = a := by
      rw [Lp.ext_iff]
      filter_upwards [lpRe_ae m (lpOfReal m a), lpOfReal_ae m a] with x h1 h2
      rw [h1, h2, Complex.ofReal_re]
    simpa [hre] using norm_lpRe_le m (lpOfReal m a)

lemma norm_sq_le_mul_conj (f : Lp ℂ ⊤ m) : ‖f‖ ^ 2 ≤ ‖lpMul m (lpConj m f) f‖ := by
  by_cases hf0 : ‖f‖ = 0
  · simp [hf0]
  have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set δ := min (‖f‖ / 2) (ε / (2 * ‖f‖))
  have hδpos : 0 < δ := lt_min (half_pos hfpos) (div_pos hε (mul_pos two_pos hfpos))
  set c := ‖f‖ - δ
  have hc0 : 0 ≤ c := by have : δ ≤ ‖f‖ / 2 := min_le_left _ _; linarith
  have hclt : c < ‖f‖ := sub_lt_self _ hδpos
  have hnot : ¬ (∀ᵐ x ∂m, ‖f x‖ ≤ c) :=
    fun hle => not_lt_of_ge (lp_top_norm_le_of_ae m hc0 hle) hclt
  have hnot2 : ¬ (∀ᵐ x ∂m, ‖lpMul m (lpConj m f) f x‖ ≤ c ^ 2) := by
    intro hle
    apply hnot
    filter_upwards [hle, lpMul_ae m (lpConj m f) f, lpConj_ae m f] with x hx hm hc'
    rw [hm, hc', norm_mul, norm_star] at hx
    exact nonneg_le_nonneg_of_sq_le_sq hc0 (by simpa [sq] using hx)
  have hc2le : c ^ 2 ≤ ‖lpMul m (lpConj m f) f‖ := by
    by_contra hlt
    apply hnot2
    filter_upwards [ae_norm_le_lp_top m (lpMul m (lpConj m f) f)] with x hx
    exact hx.trans (le_of_not_ge hlt)
  have hδ2 : δ ≤ ε / (2 * ‖f‖) := min_le_right _ _
  have hmul : 2 * ‖f‖ * δ ≤ ε := by
    have := mul_le_mul_of_nonneg_left hδ2 (mul_pos two_pos hfpos).le
    rwa [mul_div_cancel₀ _ (mul_pos two_pos hfpos).ne'] at this
  have hsq : ‖f‖ ^ 2 < c ^ 2 + ε := by
    have : c ^ 2 = ‖f‖ ^ 2 - 2 * ‖f‖ * δ + δ ^ 2 := by simp only [c]; ring
    nlinarith [sq_pos_of_pos hδpos]
  linarith

lemma mem_A_of_ae_eq {A : Set (Lp ℝ ⊤ m)} {a b : Lp ℝ ⊤ m}
    (ha : a ∈ A) (hab : ∀ᵐ x ∂m, b x = a x) : b ∈ A :=
  (Lp.ext_iff.mpr hab).symm ▸ ha

lemma zero_mem_A {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A) :
    (0 : Lp ℝ ⊤ m) ∈ A := by
  rcases hA.2.1 with ⟨u, hu, _⟩
  simpa using hA.2.2.2.1 0 u hu

lemma neg_mem_A {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {a : Lp ℝ ⊤ m} (ha : a ∈ A) : -a ∈ A := by
  simpa using hA.2.2.2.1 (-1) a ha

lemma sub_mem_A {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {a b : Lp ℝ ⊤ m} (ha : a ∈ A) (hb : b ∈ A) : a - b ∈ A := by
  simpa [sub_eq_add_neg] using hA.2.2.1 a ha (-b) (neg_mem_A m hA hb)

lemma lpOne_mem_A [IsFiniteMeasure m] {A : Set (Lp ℝ ⊤ m)}
    (hA : IsClosedRealSubalgebra m A) : lpOne m ℝ ∈ A := by
  rcases hA.2.1 with ⟨u, hu, hu1⟩
  refine mem_A_of_ae_eq m hu ?_
  filter_upwards [lpOne_ae m ℝ, hu1] with x h1 h2
  rw [h1, h2]

lemma lpMul_mem_A {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {a b : Lp ℝ ⊤ m} (ha : a ∈ A) (hb : b ∈ A) : lpMul m a b ∈ A := by
  rcases hA.2.2.2.2 a ha b hb with ⟨h, hhA, hhae⟩
  refine mem_A_of_ae_eq m hhA ?_
  filter_upwards [lpMul_ae m a b, hhae] with x h1 h2
  rw [h1, h2]

lemma mem_complexify_iff {A : Set (Lp ℝ ⊤ m)} (f : Lp ℂ ⊤ m) :
    f ∈ complexify m A ↔ lpRe m f ∈ A ∧ lpIm m f ∈ A := by
  constructor
  · rintro ⟨a, ha, b, hb, hfab⟩
    have hre : lpRe m f = a := Lp.ext_iff.mpr (by
      filter_upwards [lpRe_ae m f, hfab] with x h1 h2; simp [h1, h2])
    have him : lpIm m f = b := Lp.ext_iff.mpr (by
      filter_upwards [lpIm_ae m f, hfab] with x h1 h2; simp [h1, h2])
    exact ⟨hre ▸ ha, him ▸ hb⟩
  · rintro ⟨hre, him⟩
    refine ⟨lpRe m f, hre, lpIm m f, him, ?_⟩
    filter_upwards [lpRe_ae m f, lpIm_ae m f] with x h1 h2
    rw [h1, h2]
    simpa [mul_comm] using (Complex.re_add_im (f x)).symm

lemma isClosed_complexify {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A) :
    IsClosed (complexify m A) := by
  have heq : complexify m A = (lpRe m) ⁻¹' A ∩ (lpIm m) ⁻¹' A := by
    ext f; exact mem_complexify_iff m f
  rw [heq]
  exact (hA.1.preimage (lpRe m).continuous).inter (hA.1.preimage (lpIm m).continuous)

lemma complexify_zero_mem {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A) :
    (0 : Lp ℂ ⊤ m) ∈ complexify m A := by
  rw [mem_complexify_iff m, map_zero, map_zero]
  exact ⟨zero_mem_A m hA, zero_mem_A m hA⟩

lemma complexify_one_mem [IsFiniteMeasure m] {A : Set (Lp ℝ ⊤ m)}
    (hA : IsClosedRealSubalgebra m A) : lpOne m ℂ ∈ complexify m A := by
  refine ⟨lpOne m ℝ, lpOne_mem_A m hA, 0, zero_mem_A m hA, ?_⟩
  filter_upwards [lpOne_ae m ℂ, lpOne_ae m ℝ, coeFn_zero' m ℝ ⊤] with x h1 h2 h0
  rw [h1, h2, h0]; simp

lemma complexify_add_mem {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {f g : Lp ℂ ⊤ m} (hf : f ∈ complexify m A) (hg : g ∈ complexify m A) :
    f + g ∈ complexify m A := by
  rw [mem_complexify_iff m] at hf hg ⊢
  rw [map_add, map_add]
  exact ⟨hA.2.2.1 _ hf.1 _ hg.1, hA.2.2.1 _ hf.2 _ hg.2⟩

lemma complexify_neg_mem {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {f : Lp ℂ ⊤ m} (hf : f ∈ complexify m A) : -f ∈ complexify m A := by
  rw [mem_complexify_iff m] at hf ⊢
  rw [map_neg, map_neg]
  exact ⟨neg_mem_A m hA hf.1, neg_mem_A m hA hf.2⟩

lemma complexify_sub_mem {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {f g : Lp ℂ ⊤ m} (hf : f ∈ complexify m A) (hg : g ∈ complexify m A) :
    f - g ∈ complexify m A := by
  simpa [sub_eq_add_neg] using complexify_add_mem m hA hf (complexify_neg_mem m hA hg)

lemma complexify_smul_mem {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    (c : ℂ) {f : Lp ℂ ⊤ m} (hf : f ∈ complexify m A) : c • f ∈ complexify m A := by
  rw [mem_complexify_iff m] at hf ⊢
  have hre : lpRe m (c • f) = c.re • lpRe m f - c.im • lpIm m f := Lp.ext_iff.mpr (by
    filter_upwards [lpRe_ae m (c • f), coeFn_smul' _ c f,
      coeFn_sub' _ (c.re • lpRe m f) (c.im • lpIm m f),
      coeFn_smul' _ c.re (lpRe m f), coeFn_smul' _ c.im (lpIm m f),
      lpRe_ae m f, lpIm_ae m f] with x h1 h2 h3 h4 h5 h6 h7
    simp only [smul_eq_mul] at h2 h4 h5
    rw [h1, h2, Complex.mul_re, h3, h4, h5, h6, h7])
  have him : lpIm m (c • f) = c.re • lpIm m f + c.im • lpRe m f := Lp.ext_iff.mpr (by
    filter_upwards [lpIm_ae m (c • f), coeFn_smul' _ c f,
      coeFn_add' _ (c.re • lpIm m f) (c.im • lpRe m f),
      coeFn_smul' _ c.re (lpIm m f), coeFn_smul' _ c.im (lpRe m f),
      lpRe_ae m f, lpIm_ae m f] with x h1 h2 h3 h4 h5 h6 h7
    simp only [smul_eq_mul] at h2 h4 h5
    rw [h1, h2, Complex.mul_im, h3, h4, h5, h6, h7])
  rw [hre, him]
  exact ⟨sub_mem_A m hA (hA.2.2.2.1 _ _ hf.1) (hA.2.2.2.1 _ _ hf.2),
    hA.2.2.1 _ (hA.2.2.2.1 _ _ hf.2) _ (hA.2.2.2.1 _ _ hf.1)⟩

lemma complexify_mul_mem {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {f g : Lp ℂ ⊤ m} (hf : f ∈ complexify m A) (hg : g ∈ complexify m A) :
    lpMul m f g ∈ complexify m A := by
  rw [mem_complexify_iff m] at hf hg ⊢
  have hre : lpRe m (lpMul m f g) =
      lpMul m (lpRe m f) (lpRe m g) - lpMul m (lpIm m f) (lpIm m g) := Lp.ext_iff.mpr (by
    filter_upwards [lpRe_ae m (lpMul m f g), lpMul_ae m f g,
      coeFn_sub' _ (lpMul m (lpRe m f) (lpRe m g)) (lpMul m (lpIm m f) (lpIm m g)),
      lpMul_ae m (lpRe m f) (lpRe m g), lpMul_ae m (lpIm m f) (lpIm m g),
      lpRe_ae m f, lpIm_ae m f, lpRe_ae m g, lpIm_ae m g] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, h2, Complex.mul_re, h3, h4, h5, h6, h7, h8, h9])
  have him : lpIm m (lpMul m f g) =
      lpMul m (lpRe m f) (lpIm m g) + lpMul m (lpIm m f) (lpRe m g) := Lp.ext_iff.mpr (by
    filter_upwards [lpIm_ae m (lpMul m f g), lpMul_ae m f g,
      coeFn_add' _ (lpMul m (lpRe m f) (lpIm m g)) (lpMul m (lpIm m f) (lpRe m g)),
      lpMul_ae m (lpRe m f) (lpIm m g), lpMul_ae m (lpIm m f) (lpRe m g),
      lpRe_ae m f, lpIm_ae m f, lpRe_ae m g, lpIm_ae m g] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, h2, Complex.mul_im, h3, h4, h5, h6, h7, h8, h9])
  rw [hre, him]
  exact ⟨sub_mem_A m hA (lpMul_mem_A m hA hf.1 hg.1) (lpMul_mem_A m hA hf.2 hg.2),
    hA.2.2.1 _ (lpMul_mem_A m hA hf.1 hg.2) _ (lpMul_mem_A m hA hf.2 hg.1)⟩

lemma complexify_conj_mem {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {f : Lp ℂ ⊤ m} (hf : f ∈ complexify m A) : lpConj m f ∈ complexify m A := by
  rw [mem_complexify_iff m] at hf ⊢
  have hre : lpRe m (lpConj m f) = lpRe m f := Lp.ext_iff.mpr (by
    filter_upwards [lpRe_ae m (lpConj m f), lpConj_ae m f, lpRe_ae m f] with x h1 h2 h3
    simp [h1, h2, h3])
  have him : lpIm m (lpConj m f) = -lpIm m f := Lp.ext_iff.mpr (by
    filter_upwards [lpIm_ae m (lpConj m f), lpConj_ae m f, lpIm_ae m f,
      coeFn_neg' _ (lpIm m f)] with x h1 h2 h3 h4
    rw [h1, h2, h4, h3]; simp)
  rw [hre, him]
  exact ⟨hf.1, neg_mem_A m hA hf.2⟩

lemma lpOfReal_mem_complexify {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {a : Lp ℝ ⊤ m} (ha : a ∈ A) : lpOfReal m a ∈ complexify m A := by
  refine ⟨a, ha, 0, zero_mem_A m hA, ?_⟩
  filter_upwards [lpOfReal_ae m a, coeFn_zero' m ℝ ⊤] with x h1 h0
  rw [h1, h0]; simp

end LpTopOps

/-! ### Commutative unital C*-algebra structure on `complexify m A` -/

structure CAlg {X : Type*} [MeasurableSpace X] (m : Measure X) (A : Set (Lp ℝ ⊤ m)) where
  val : complexify m A

namespace CAlg

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {A : Set (Lp ℝ ⊤ m)}

lemma ext_val {x y : CAlg m A} (h : x.val.1 = y.val.1) : x = y := by
  cases x; cases y; congr; exact Subtype.ext h

lemma ext_ae {x y : CAlg m A} (h : ∀ᵐ z ∂m, x.val.1 z = y.val.1 z) : x = y :=
  ext_val (Lp.ext_iff.mpr h)

section Instances

variable [IsProbabilityMeasure m] [hAF : Fact (IsClosedRealSubalgebra m A)]

instance : Zero (CAlg m A) := ⟨⟨⟨0, complexify_zero_mem m hAF.out⟩⟩⟩
instance : One (CAlg m A) := ⟨⟨⟨lpOne m ℂ, complexify_one_mem m hAF.out⟩⟩⟩
instance : Add (CAlg m A) :=
  ⟨fun x y => ⟨⟨x.val.1 + y.val.1, complexify_add_mem m hAF.out x.val.2 y.val.2⟩⟩⟩
instance : Neg (CAlg m A) :=
  ⟨fun x => ⟨⟨-x.val.1, complexify_neg_mem m hAF.out x.val.2⟩⟩⟩
instance : Sub (CAlg m A) :=
  ⟨fun x y => ⟨⟨x.val.1 - y.val.1, complexify_sub_mem m hAF.out x.val.2 y.val.2⟩⟩⟩
instance : Mul (CAlg m A) :=
  ⟨fun x y => ⟨⟨lpMul m x.val.1 y.val.1, complexify_mul_mem m hAF.out x.val.2 y.val.2⟩⟩⟩
instance : SMul ℂ (CAlg m A) :=
  ⟨fun c x => ⟨⟨c • x.val.1, complexify_smul_mem m hAF.out c x.val.2⟩⟩⟩
instance : SMul ℕ (CAlg m A) :=
  ⟨fun n x => ⟨⟨n • x.val.1, by
    simpa [Nat.cast_smul_eq_nsmul ℂ] using complexify_smul_mem m hAF.out (n : ℂ) x.val.2⟩⟩⟩
instance : SMul ℤ (CAlg m A) :=
  ⟨fun n x => ⟨⟨n • x.val.1, by
    simpa [Int.cast_smul_eq_zsmul ℂ] using complexify_smul_mem m hAF.out (n : ℂ) x.val.2⟩⟩⟩
instance : Star (CAlg m A) :=
  ⟨fun x => ⟨⟨lpConj m x.val.1, complexify_conj_mem m hAF.out x.val.2⟩⟩⟩
instance : Norm (CAlg m A) := ⟨fun x => ‖x.val.1‖⟩

lemma one_val : (1 : CAlg m A).val.1 = lpOne m ℂ := rfl

instance : CommRing (CAlg m A) where
  add_assoc _ _ _ := ext_val (add_assoc _ _ _)
  zero_add _ := ext_val (zero_add _)
  add_zero _ := ext_val (add_zero _)
  add_comm _ _ := ext_val (add_comm _ _)
  neg_add_cancel _ := ext_val (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext_val (sub_eq_add_neg _ _)
  nsmul n x := n • x
  nsmul_zero _ := ext_val (zero_smul _ _)
  nsmul_succ n x := ext_val (succ_nsmul x.val.1 n)
  zsmul n x := n • x
  zsmul_zero' x := ext_val (zero_smul _ x.val.1)
  zsmul_succ' n x := ext_val (SubNegMonoid.zsmul_succ' n x.val.1)
  zsmul_neg' n x := ext_val (SubNegMonoid.zsmul_neg' n x.val.1)
  mul_assoc x y z := ext_ae (by
    change ∀ᵐ t ∂m, _ = _
    dsimp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSMul.hSMul, SMul.smul, Star.star, One.one, Zero.zero]
    filter_upwards [lpMul_ae m (lpMul m x.val.1 y.val.1) z.val.1, lpMul_ae m x.val.1 y.val.1,
      lpMul_ae m x.val.1 (lpMul m y.val.1 z.val.1), lpMul_ae m y.val.1 z.val.1]
      with t h1 h2 h3 h4
    rw [h1, h2, h3, h4, mul_assoc])
  one_mul x := ext_ae (by
    filter_upwards [lpMul_ae m (lpOne m ℂ) x.val.1, lpOne_ae m ℂ] with t h1 h2
    exact h1.trans (by rw [h2, one_mul]))
  mul_one x := ext_ae (by
    filter_upwards [lpMul_ae m x.val.1 (lpOne m ℂ), lpOne_ae m ℂ] with t h1 h2
    exact h1.trans (by rw [h2, mul_one]))
  mul_comm x y := ext_ae (by
    filter_upwards [lpMul_ae m x.val.1 y.val.1, lpMul_ae m y.val.1 x.val.1] with t h1 h2
    exact h1.trans ((mul_comm _ _).trans h2.symm))
  left_distrib x y z := ext_ae (by
    filter_upwards [lpMul_ae m x.val.1 (y.val.1 + z.val.1), coeFn_add' _ y.val.1 z.val.1,
      coeFn_add' _ (lpMul m x.val.1 y.val.1) (lpMul m x.val.1 z.val.1),
      lpMul_ae m x.val.1 y.val.1, lpMul_ae m x.val.1 z.val.1] with t h1 h2 h3 h4 h5
    exact h1.trans ((by rw [h2, mul_add, ← h4, ← h5] : _ = _).trans h3.symm))
  right_distrib x y z := ext_ae (by
    filter_upwards [lpMul_ae m (x.val.1 + y.val.1) z.val.1, coeFn_add' _ x.val.1 y.val.1,
      coeFn_add' _ (lpMul m x.val.1 z.val.1) (lpMul m y.val.1 z.val.1),
      lpMul_ae m x.val.1 z.val.1, lpMul_ae m y.val.1 z.val.1] with t h1 h2 h3 h4 h5
    exact h1.trans ((by rw [h2, add_mul, ← h4, ← h5] : _ = _).trans h3.symm))
  zero_mul x := ext_ae (by
    filter_upwards [lpMul_ae m 0 x.val.1, coeFn_zero' m ℂ ⊤] with t h1 h2
    exact h1.trans ((by rw [h2, zero_mul] : _ = (0 : ℂ)).trans h2.symm))
  mul_zero x := ext_ae (by
    filter_upwards [lpMul_ae m x.val.1 0, coeFn_zero' m ℂ ⊤] with t h1 h2
    exact h1.trans ((by rw [h2, mul_zero] : _ = (0 : ℂ)).trans h2.symm))

instance : NormedCommRing (CAlg m A) :=
  { (inferInstance : CommRing (CAlg m A)),
    MetricSpace.induced (fun x : CAlg m A => x.val.1) (fun _ _ => ext_val) inferInstance with
    norm := fun x => ‖x.val.1‖
    dist_eq := fun x y => (dist_eq_norm x.val.1 y.val.1).trans (by
      change ‖x.val.1 - y.val.1‖ = ‖-x.val.1 + y.val.1‖; rw [← sub_eq_neg_add, norm_sub_rev])
    norm_mul_le := fun x y => norm_lpMul_le m x.val.1 y.val.1 }

instance : Module ℂ (CAlg m A) where
  one_smul x := ext_val (one_smul ℂ x.val.1)
  mul_smul c d x := ext_val (mul_smul c d x.val.1)
  smul_zero c := ext_val (smul_zero c)
  smul_add c x y := ext_val (smul_add c x.val.1 y.val.1)
  add_smul c d x := ext_val (add_smul c d x.val.1)
  zero_smul x := ext_val (zero_smul ℂ x.val.1)

instance : Algebra ℂ (CAlg m A) :=
  Algebra.ofModule
    (fun c x y => ext_ae (by
      filter_upwards [lpMul_ae m (c • x.val.1) y.val.1, coeFn_smul' _ c x.val.1,
        coeFn_smul' _ c (lpMul m x.val.1 y.val.1), lpMul_ae m x.val.1 y.val.1]
        with t h1 h2 h3 h4
      exact h1.trans ((by rw [h2, smul_eq_mul, mul_assoc, ← h4, ← smul_eq_mul] : _ = _).trans h3.symm)))
    (fun c x y => ext_ae (by
      filter_upwards [lpMul_ae m x.val.1 (c • y.val.1), coeFn_smul' _ c y.val.1,
        coeFn_smul' _ c (lpMul m x.val.1 y.val.1), lpMul_ae m x.val.1 y.val.1]
        with t h1 h2 h3 h4
      exact h1.trans ((by rw [h2, smul_eq_mul, mul_left_comm, ← h4, ← smul_eq_mul] : _ = _).trans h3.symm)))

instance : NormedAlgebra ℂ (CAlg m A) where
  norm_smul_le c x := (norm_smul c x.val.1).le

instance : CompleteSpace (CAlg m A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcu : CauchySeq (fun n => (u n).val.1) :=
    Metric.cauchySeq_iff.mpr fun ε hε => Metric.cauchySeq_iff.mp hu ε hε
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcu
  have hfmem : f ∈ complexify m A :=
    (isClosed_complexify m hAF.out).mem_of_tendsto hf (Eventually.of_forall fun n => (u n).val.2)
  exact ⟨⟨⟨f, hfmem⟩⟩, Metric.tendsto_atTop.mpr fun ε hε => Metric.tendsto_atTop.mp hf ε hε⟩

instance : StarRing (CAlg m A) where
  star_involutive x := ext_ae (by
    change ∀ᵐ t ∂m, _ = _
    dsimp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSMul.hSMul, SMul.smul, Star.star, One.one, Zero.zero]
    filter_upwards [lpConj_ae m (lpConj m x.val.1), lpConj_ae m x.val.1] with t h1 h2
    rw [h1, h2, star_star])
  star_mul x y := ext_ae (by
    change ∀ᵐ t ∂m, _ = _
    dsimp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSMul.hSMul, SMul.smul, Star.star, One.one, Zero.zero]
    filter_upwards [lpConj_ae m (lpMul m x.val.1 y.val.1), lpMul_ae m x.val.1 y.val.1,
      lpMul_ae m (lpConj m y.val.1) (lpConj m x.val.1),
      lpConj_ae m y.val.1, lpConj_ae m x.val.1] with t h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, star_mul])
  star_add x y := ext_val (map_add (lpConj m) x.val.1 y.val.1)

instance : StarModule ℂ (CAlg m A) where
  star_smul c x := ext_ae (by
    filter_upwards [lpConj_ae m (c • x.val.1), coeFn_smul' _ c x.val.1,
      coeFn_smul' _ (star c) (lpConj m x.val.1), lpConj_ae m x.val.1] with t h1 h2 h3 h4
    exact h1.trans ((by rw [h2, smul_eq_mul, star_mul, mul_comm, ← h4, ← smul_eq_mul] : _ = _).trans h3.symm))

instance : CStarRing (CAlg m A) where
  norm_mul_self_le x := by
    have h := norm_sq_le_mul_conj m x.val.1
    rw [sq] at h; exact h

instance : CommCStarAlgebra (CAlg m A) := {}

lemma continuous_val : Continuous (fun x : CAlg m A => x.val) :=
  Isometry.continuous (fun _ _ => rfl)

lemma spec_toFun_mem (φ : GelfandSpectrum m A) :
    ({ toFun := fun x : CAlg m A => φ.1 x.val
       map_add' := fun x y => φ.2.2.2.1 x.val y.val _ rfl
       map_smul' := fun c x => φ.2.2.2.2.1 c x.val _ rfl
       cont := φ.2.1.comp continuous_val } : StrongDual ℂ (CAlg m A)) ∈
      WeakDual.characterSpace ℂ (CAlg m A) := by
  rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
  refine ⟨?_, fun x y => φ.2.2.2.2.2 x.val y.val _ (lpMul_ae m x.val.1 y.val.1)⟩
  rcases φ.2.2.1 with ⟨f, hf⟩
  have hid : φ.1 (1 : CAlg m A).val * φ.1 f = φ.1 f :=
    (φ.2.2.2.2.2 (1 : CAlg m A).val f f (by
      filter_upwards [lpOne_ae m ℂ] with t ht
      change f.1 t = lpOne m ℂ t * f.1 t; rw [ht, one_mul])).symm
  exact mul_right_cancel₀ hf (hid.trans (one_mul _).symm)

lemma spec_invFun_mem (ψ : WeakDual.characterSpace ℂ (CAlg m A)) :
    IsGelfandCharacter m A (fun f => ψ.1 ⟨f⟩) := by
  have hmk_cont : Continuous (fun f : complexify m A => (⟨f⟩ : CAlg m A)) :=
    Isometry.continuous fun _ _ => rfl
  have h1 : ψ (1 : CAlg m A) = 1 := map_one ψ
  refine ⟨ψ.1.cont.comp hmk_cont,
    ⟨(1 : CAlg m A).val, fun h0 => one_ne_zero (h1.symm.trans h0)⟩, ?_, ?_, ?_⟩
  · intro f g s hs
    exact (congr_arg ψ.1 (ext_val (x := ⟨s⟩) (y := ⟨f⟩ + ⟨g⟩) hs)).trans (ψ.1.map_add ⟨f⟩ ⟨g⟩)
  · intro c f s hs
    exact (congr_arg ψ.1 (ext_val (x := ⟨s⟩) (y := c • ⟨f⟩) hs)).trans (ψ.1.map_smul c ⟨f⟩)
  · intro f g p hp
    have hmul : ψ (⟨f⟩ * ⟨g⟩) = ψ ⟨f⟩ * ψ ⟨g⟩ := map_mul ψ ⟨f⟩ ⟨g⟩
    have heq : (⟨p⟩ : CAlg m A) = ⟨f⟩ * ⟨g⟩ := ext_ae (by
      filter_upwards [hp, lpMul_ae m f.1 g.1] with t t1 t2
      exact t1.trans t2.symm)
    exact (congr_arg ψ.1 heq).trans hmul

def specHomeo : GelfandSpectrum m A ≃ₜ WeakDual.characterSpace ℂ (CAlg m A) where
  toFun φ :=
    ⟨{ toFun := fun x => φ.1 x.val
       map_add' := fun x y => φ.2.2.2.1 x.val y.val _ rfl
       map_smul' := fun c x => φ.2.2.2.2.1 c x.val _ rfl
       cont := φ.2.1.comp continuous_val }, spec_toFun_mem φ⟩
  invFun ψ := ⟨fun f => ψ.1 ⟨f⟩, spec_invFun_mem ψ⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  continuous_toFun := Continuous.subtype_mk
    (WeakDual.continuous_of_continuous_eval fun x =>
      (continuous_apply x.val).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun f =>
      (WeakDual.eval_continuous (𝕜 := ℂ) (E := CAlg m A) ⟨f⟩).comp continuous_subtype_val) _

end Instances

/-- Real Gelfand duality record for a closed unital subalgebra `A ⊆ Lp ℝ ⊤ m`. -/
structure RealGelfandData (m : Measure X) [IsProbabilityMeasure m] (A : Set (Lp ℝ ⊤ m)) where
  compactS : CompactSpace (GelfandSpectrum m A)
  t2S : T2Space (GelfandSpectrum m A)
  toFun : {a : Lp ℝ ⊤ m // a ∈ A} → C(GelfandSpectrum m A, ℝ)
  invFun : C(GelfandSpectrum m A, ℝ) → {a : Lp ℝ ⊤ m // a ∈ A}
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ u, toFun (invFun u) = u
  norm_eq : ∀ a, ‖toFun a‖ = ‖a.1‖
  map_add : ∀ (a b : {z : Lp ℝ ⊤ m // z ∈ A}) (hab : a.1 + b.1 ∈ A),
    toFun ⟨a.1 + b.1, hab⟩ = toFun a + toFun b
  map_smul : ∀ (c : ℝ) (a : {z : Lp ℝ ⊤ m // z ∈ A}) (hca : c • a.1 ∈ A),
    toFun ⟨c • a.1, hca⟩ = c • toFun a
  map_mul : ∀ (a b : {z : Lp ℝ ⊤ m // z ∈ A}) (hab : lpMul m a.1 b.1 ∈ A),
    toFun ⟨lpMul m a.1 b.1, hab⟩ = toFun a * toFun b
  map_one : ∀ (h1 : lpOne m ℝ ∈ A), toFun ⟨lpOne m ℝ, h1⟩ = 1
  eval_eq : ∀ (a : {z : Lp ℝ ⊤ m // z ∈ A}) (f : complexify m A),
    (∀ᵐ x ∂m, f.1 x = ((a.1 x : ℝ) : ℂ)) →
      ∀ φ : GelfandSpectrum m A, ((toFun a φ : ℝ) : ℂ) = φ.1 f
  nonneg_iff : ∀ a : {z : Lp ℝ ⊤ m // z ∈ A},
    (∀ φ, 0 ≤ toFun a φ) ↔ (∀ᵐ x ∂m, 0 ≤ a.1 x)

lemma exists_realGelfand [IsProbabilityMeasure m] (hA : IsClosedRealSubalgebra m A) :
    Nonempty (RealGelfandData m A) := by
  refine ⟨?_⟩
  have : Fact (IsClosedRealSubalgebra m A) := ⟨hA⟩
  let sh : GelfandSpectrum m A ≃ₜ WeakDual.characterSpace ℂ (CAlg m A) := specHomeo (X := X) (m := m) (A := A)
  have hcomp : CompactSpace (GelfandSpectrum m A) := sh.symm.compactSpace
  have ht2 : T2Space (GelfandSpectrum m A) := inferInstance
  let gst := gelfandStarTransform (CAlg m A)
  have hgst_apply : ∀ (x : CAlg m A) (φ : GelfandSpectrum m A),
      gst x (sh φ) = φ.1 x.val := fun x φ => by
    simp [gst, sh, specHomeo]; rfl
  let embR : {a : Lp ℝ ⊤ m // a ∈ A} → CAlg m A :=
    fun a => ⟨⟨lpOfReal m a.1, lpOfReal_mem_complexify m hA a.2⟩⟩
  have hembR_star : ∀ a, star (embR a) = embR a := fun a => ext_ae (by
    filter_upwards [lpConj_ae m (lpOfReal m a.1), lpOfReal_ae m a.1] with t h1 h2
    change lpConj m (lpOfReal m a.1) t = lpOfReal m a.1 t
    rw [h1, h2, Complex.star_def, Complex.conj_ofReal])
  have hembR_im : ∀ a (φ : GelfandSpectrum m A), (φ.1 (embR a).val).im = 0 := by
    intro a φ
    have hs : star (gst (embR a) (sh φ)) = gst (embR a) (sh φ) := by
      change (star (gst (embR a))) (sh φ) = _
      rw [← map_star, hembR_star]
    rw [hgst_apply] at hs
    exact Complex.conj_eq_iff_im.mp hs
  let toCR : {a : Lp ℝ ⊤ m // a ∈ A} → C(GelfandSpectrum m A, ℝ) := fun a =>
    ⟨fun φ => (φ.1 (embR a).val).re,
     Complex.continuous_re.comp ((continuous_apply (embR a).val).comp continuous_subtype_val)⟩
  have htoCR_coe : ∀ a (φ : GelfandSpectrum m A),
      ((toCR a φ : ℝ) : ℂ) = φ.1 (embR a).val := by
    intro a φ
    apply Complex.ext <;> simp [toCR, hembR_im a φ]
  have htoCR_norm : ∀ a, ‖toCR a‖ = ‖a.1‖ := by
    intro a
    have := hcomp
    have h1 : ‖toCR a‖ = ‖gst (embR a)‖ := by
      rw [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.norm_eq_iSup_norm]
      refine (iSup_congr fun φ => ?_).trans (sh.toEquiv.iSup_comp (g := fun ψ => ‖gst (embR a) ψ‖))
      have h1' : ‖toCR a φ‖ = ‖((toCR a φ : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
      rw [h1', htoCR_coe a φ, ← hgst_apply]; rfl
    rw [h1, StarAlgEquiv.norm_map]
    exact norm_lpOfReal m a.1
  let fromCR : C(GelfandSpectrum m A, ℝ) → {a : Lp ℝ ⊤ m // a ∈ A} := fun u =>
    let uC : C(WeakDual.characterSpace ℂ (CAlg m A), ℂ) :=
      ⟨fun ψ => ((u (sh.symm ψ) : ℝ) : ℂ),
       Complex.continuous_ofReal.comp (u.continuous.comp sh.symm.continuous)⟩
    let x := gst.symm uC
    ⟨lpRe m x.val.1, ((mem_complexify_iff m x.val.1).mp x.val.2).1⟩
  have hleft : ∀ a, fromCR (toCR a) = a := by
    intro a
    apply Subtype.ext
    dsimp only [fromCR]
    set uC : C(WeakDual.characterSpace ℂ (CAlg m A), ℂ) :=
      ⟨fun ψ => ((toCR a (sh.symm ψ) : ℝ) : ℂ),
       Complex.continuous_ofReal.comp ((toCR a).continuous.comp sh.symm.continuous)⟩
    have huC : uC = gst (embR a) := by
      ext ψ
      obtain ⟨φ, rfl⟩ := sh.surjective ψ
      simp [uC, htoCR_coe, hgst_apply]
    rw [huC, StarAlgEquiv.symm_apply_apply, Lp.ext_iff]
    filter_upwards [lpRe_ae m (lpOfReal m a.1), lpOfReal_ae m a.1] with t h1 h2
    rw [h1, h2]; simp
  have hright : ∀ u, toCR (fromCR u) = u := by
    intro u
    dsimp only [fromCR]
    set uC : C(WeakDual.characterSpace ℂ (CAlg m A), ℂ) :=
      ⟨fun ψ => ((u (sh.symm ψ) : ℝ) : ℂ),
       Complex.continuous_ofReal.comp (u.continuous.comp sh.symm.continuous)⟩
    have hsuC : star uC = uC := by ext ψ; simp [uC]
    have hsx : star (gst.symm uC) = gst.symm uC := by rw [← map_star, hsuC]
    have hemb_eq : embR ⟨lpRe m (gst.symm uC).val.1,
        ((mem_complexify_iff m _).mp (gst.symm uC).val.2).1⟩ = gst.symm uC := ext_ae (by
      have hconj : ∀ᵐ t ∂m, lpConj m (gst.symm uC).val.1 t = (gst.symm uC).val.1 t :=
        Lp.ext_iff.mp (congr_arg (fun z : CAlg m A => z.val.1) hsx)
      filter_upwards [lpOfReal_ae m (lpRe m (gst.symm uC).val.1),
        lpRe_ae m (gst.symm uC).val.1, lpConj_ae m (gst.symm uC).val.1, hconj]
        with t h1 h2 h3 h4
      rw [h3] at h4
      have him0 : ((gst.symm uC).val.1 t).im = 0 := Complex.conj_eq_iff_im.mp h4
      change lpOfReal m (lpRe m (gst.symm uC).val.1) t = (gst.symm uC).val.1 t
      rw [h1, h2]; apply Complex.ext <;> simp [him0])
    ext φ
    have h := htoCR_coe ⟨lpRe m (gst.symm uC).val.1,
      ((mem_complexify_iff m _).mp (gst.symm uC).val.2).1⟩ φ
    rw [hemb_eq, ← hgst_apply, StarAlgEquiv.apply_symm_apply] at h
    simpa [uC] using congr_arg Complex.re h
  have hinj : Function.Injective toCR := Function.LeftInverse.injective hleft
  have hadd : ∀ (a b : {z : Lp ℝ ⊤ m // z ∈ A}) (hab : a.1 + b.1 ∈ A),
      toCR ⟨a.1 + b.1, hab⟩ = toCR a + toCR b := fun a b hab => by
    ext φ; apply Complex.ofReal_injective
    simp only [ContinuousMap.add_apply, Complex.ofReal_add, htoCR_coe]
    exact φ.2.2.2.1 _ _ _ (map_add (lpOfReal m) a.1 b.1)
  have hsmul : ∀ (c : ℝ) (a : {z : Lp ℝ ⊤ m // z ∈ A}) (hca : c • a.1 ∈ A),
      toCR ⟨c • a.1, hca⟩ = c • toCR a := fun c a hca => by
    ext φ; apply Complex.ofReal_injective
    simp only [ContinuousMap.smul_apply, smul_eq_mul, Complex.ofReal_mul, htoCR_coe]
    refine φ.2.2.2.2.1 (c : ℂ) _ _ (Lp.ext_iff.mpr ?_)
    filter_upwards [lpOfReal_ae m (c • a.1), coeFn_smul' _ c a.1,
      coeFn_smul' _ (c : ℂ) (lpOfReal m a.1), lpOfReal_ae m a.1] with t h1 h2 h3 h4
    rw [h1, h2, h3, h4]; simp
  have hmul : ∀ (a b : {z : Lp ℝ ⊤ m // z ∈ A}) (hab : lpMul m a.1 b.1 ∈ A),
      toCR ⟨lpMul m a.1 b.1, hab⟩ = toCR a * toCR b := fun a b hab => by
    ext φ; apply Complex.ofReal_injective
    simp only [ContinuousMap.mul_apply, Complex.ofReal_mul, htoCR_coe]
    refine φ.2.2.2.2.2 _ _ _ ?_
    filter_upwards [lpOfReal_ae m (lpMul m a.1 b.1), lpMul_ae m a.1 b.1,
      lpOfReal_ae m a.1, lpOfReal_ae m b.1] with t h1 h2 h3 h4
    rw [h1, h2, h3, h4]; simp
  have hone : ∀ (h1 : lpOne m ℝ ∈ A), toCR ⟨lpOne m ℝ, h1⟩ = 1 := fun h1 => by
    ext φ; apply Complex.ofReal_injective
    rw [htoCR_coe, ContinuousMap.one_apply, Complex.ofReal_one, ← hgst_apply]
    have heq : embR ⟨lpOne m ℝ, h1⟩ = 1 := ext_ae (by
      filter_upwards [lpOfReal_ae m (lpOne m ℝ), lpOne_ae m ℝ, lpOne_ae m ℂ] with t k1 k2 k3
      change lpOfReal m (lpOne m ℝ) t = lpOne m ℂ t
      rw [k1, k2, k3, Complex.ofReal_one])
    rw [heq, map_one, ContinuousMap.one_apply]
  have heval : ∀ (a : {z : Lp ℝ ⊤ m // z ∈ A}) (f : complexify m A),
      (∀ᵐ x ∂m, f.1 x = ((a.1 x : ℝ) : ℂ)) →
        ∀ φ : GelfandSpectrum m A, ((toCR a φ : ℝ) : ℂ) = φ.1 f := fun a f hf φ => by
    have hfeq : f = (embR a).val := Subtype.ext (Lp.ext_iff.mpr (by
      filter_upwards [hf, lpOfReal_ae m a.1] with t k1 k2; rw [k1, k2]))
    rw [hfeq]; exact htoCR_coe a φ
  have hnn : ∀ a : {z : Lp ℝ ⊤ m // z ∈ A},
      (∀ φ, 0 ≤ toCR a φ) ↔ (∀ᵐ x ∂m, 0 ≤ a.1 x) := by
    intro a; constructor
    · intro hpos
      let v : C(GelfandSpectrum m A, ℝ) :=
        ⟨fun φ => Real.sqrt (toCR a φ), Real.continuous_sqrt.comp (toCR a).continuous⟩
      let b := fromCR v
      have hsq : toCR ⟨lpMul m b.1 b.1, lpMul_mem_A m hA b.2 b.2⟩ = toCR a := by
        rw [hmul, hright]
        ext φ; exact Real.mul_self_sqrt (hpos φ)
      have hab : lpMul m b.1 b.1 = a.1 := congr_arg Subtype.val (hinj hsq)
      filter_upwards [Lp.ext_iff.mp hab, lpMul_ae m b.1 b.1] with t k1 k2
      rw [← k1, k2]; exact mul_self_nonneg _
    · intro hpos φ
      have := hcomp
      set c := ‖a.1‖
      have hc : 0 ≤ c := norm_nonneg _
      have hd_mem : a.1 + (-(c / 2)) • lpOne m ℝ ∈ A :=
        hA.2.2.1 _ a.2 _ (hA.2.2.2.1 (-(c / 2)) _ (lpOne_mem_A m hA))
      let d : {z : Lp ℝ ⊤ m // z ∈ A} := ⟨a.1 + (-(c / 2)) • lpOne m ℝ, hd_mem⟩
      have hd_norm : ‖d.1‖ ≤ c / 2 := by
        refine lp_top_norm_le_of_ae m (by linarith) ?_
        filter_upwards [hpos, ae_norm_le_lp_top m a.1,
          coeFn_add' _ a.1 ((-(c / 2)) • lpOne m ℝ),
          coeFn_smul' _ (-(c / 2)) (lpOne m ℝ), lpOne_ae m ℝ] with t ht1 ht2 h1 h2 h3
        simp only [d, h1, h2, h3, smul_eq_mul, mul_one,
          Real.norm_eq_abs]
        rw [Real.norm_eq_abs, abs_of_nonneg ht1] at ht2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hφ : |toCR d φ| ≤ c / 2 :=
        ((ContinuousMap.norm_coe_le_norm (toCR d) φ).trans (htoCR_norm d).le).trans hd_norm
      have hdφ : toCR d φ = toCR a φ - c / 2 := by
        have h1 := hadd a ⟨(-(c / 2)) • lpOne m ℝ,
          hA.2.2.2.1 _ _ (lpOne_mem_A m hA)⟩ hd_mem
        have h2 := hsmul (-(c / 2)) ⟨lpOne m ℝ, lpOne_mem_A m hA⟩
          (hA.2.2.2.1 _ _ (lpOne_mem_A m hA))
        change toCR ⟨a.1 + _, hd_mem⟩ φ = _
        rw [h1, ContinuousMap.add_apply, h2, hone (lpOne_mem_A m hA)]
        simp [sub_eq_add_neg]
      rw [hdφ, abs_le] at hφ
      linarith
  exact ⟨hcomp, ht2, toCR, fromCR, hleft, hright, htoCR_norm,
    hadd, hsmul, hmul, hone, heval, hnn⟩

namespace RealGelfandData

variable [IsProbabilityMeasure m] (G : RealGelfandData m A)

lemma injective : Function.Injective G.toFun :=
  Function.LeftInverse.injective G.left_inv

lemma invFun_add (hA : IsClosedRealSubalgebra m A) (u v : C(GelfandSpectrum m A, ℝ)) :
    (G.invFun (u + v)).1 = (G.invFun u).1 + (G.invFun v).1 := by
  have hab := hA.2.2.1 _ (G.invFun u).2 _ (G.invFun v).2
  have h : G.toFun (G.invFun (u + v)) = G.toFun ⟨(G.invFun u).1 + (G.invFun v).1, hab⟩ := by
    rw [G.right_inv, G.map_add, G.right_inv, G.right_inv]
  exact congr_arg Subtype.val (G.injective h)

lemma invFun_smul (hA : IsClosedRealSubalgebra m A) (c : ℝ) (u : C(GelfandSpectrum m A, ℝ)) :
    (G.invFun (c • u)).1 = c • (G.invFun u).1 := by
  have hca := hA.2.2.2.1 c _ (G.invFun u).2
  have h : G.toFun (G.invFun (c • u)) = G.toFun ⟨c • (G.invFun u).1, hca⟩ := by
    rw [G.right_inv, G.map_smul, G.right_inv]
  exact congr_arg Subtype.val (G.injective h)

lemma integral_eq (hA : IsClosedRealSubalgebra m A)
    {μ : Measure (GelfandSpectrum m A)} (hμ : IsInducedGelfandMeasure m A μ)
    (a : {z : Lp ℝ ⊤ m // z ∈ A}) :
    ∫ φ, G.toFun a φ ∂μ = ∫ x, a.1 x ∂m := by
  let fa : complexify m A := ⟨lpOfReal m a.1, lpOfReal_mem_complexify m hA a.2⟩
  have h := congr_arg Complex.re (hμ.2.2 fa)
  have heq : ∀ φ, φ.1 fa = ((G.toFun a φ : ℝ) : ℂ) :=
    fun φ => (G.eval_eq a fa (lpOfReal_ae m a.1) φ).symm
  simp_rw [heq] at h
  rw [integral_complex_ofReal, Complex.ofReal_re,
    integral_congr_ae (lpOfReal_ae m a.1), integral_complex_ofReal, Complex.ofReal_re] at h
  exact h

end RealGelfandData

def realGelfand [IsProbabilityMeasure m] (hA : IsClosedRealSubalgebra m A) :
    RealGelfandData m A :=
  (exists_realGelfand (m := m) hA).some

end CAlg

/-- Part 1 of `main`: existence and uniqueness of the induced regular Borel probability measure. -/
theorem existsUnique_inducedGelfandMeasure {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsProbabilityMeasure m] {A : Set (Lp ℝ ⊤ m)}
    (hA : IsClosedRealSubalgebra m A) :
    ∃! μ : Measure (GelfandSpectrum m A), IsInducedGelfandMeasure m A μ := by
  let G := CAlg.realGelfand (m := m) hA
  have := G.compactS
  have := G.t2S
  let Λ : CompactlySupportedContinuousMap (GelfandSpectrum m A) ℝ →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀
      { toFun := fun u => ∫ x : X, (G.invFun u.toContinuousMap).1 x ∂m
        map_add' := fun u v => by
          change ∫ x, (G.invFun (u.toContinuousMap + v.toContinuousMap)).1 x ∂m = _
          rw [G.invFun_add hA, integral_congr_ae (coeFn_add' m _ _),
            integral_add (lp_integrable m _) (lp_integrable m _)]
        map_smul' := fun c u => by
          change ∫ x, (G.invFun (c • u.toContinuousMap)).1 x ∂m = _
          rw [G.invFun_smul hA, integral_congr_ae (coeFn_smul' m c _)]
          simp [integral_const_mul] }
      (fun u hu => integral_nonneg_of_ae
        ((G.nonneg_iff (G.invFun u.toContinuousMap)).mp (by
          rw [G.right_inv]; exact fun φ => hu φ)))
  let μ : Measure (GelfandSpectrum m A) := RealRMK.rieszMeasure Λ
  have hreg : μ.Regular := inferInstance
  have hint_real : ∀ u : C(GelfandSpectrum m A, ℝ),
      ∫ φ, u φ ∂μ = ∫ x, (G.invFun u).1 x ∂m := fun u => by
    let uc : CompactlySupportedContinuousMap (GelfandSpectrum m A) ℝ :=
      ⟨u, HasCompactSupport.of_compactSpace u⟩
    exact RealRMK.integral_rieszMeasure (Λ := Λ) uc
  have hprob : IsProbabilityMeasure μ := by
    constructor
    have h1 := hint_real 1
    have hsym1 : G.invFun 1 = ⟨lpOne m ℝ, lpOne_mem_A m hA⟩ :=
      G.injective (by rw [G.right_inv, G.map_one (lpOne_mem_A m hA)])
    rw [hsym1, integral_congr_ae (lpOne_ae m ℝ)] at h1
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one,
      probReal_univ] at h1
    exact (ENNReal.toReal_eq_one_iff (μ Set.univ)).mp h1
  have := hprob
  have hind : IsInducedGelfandMeasure m A μ := by
    refine ⟨hprob, hreg, fun f => ?_⟩
    rcases (mem_complexify_iff m f.1).mp f.2 with ⟨hre, him⟩
    let a : {z : Lp ℝ ⊤ m // z ∈ A} := ⟨lpRe m f.1, hre⟩
    let b : {z : Lp ℝ ⊤ m // z ∈ A} := ⟨lpIm m f.1, him⟩
    let fa : complexify m A := ⟨lpOfReal m a.1, lpOfReal_mem_complexify m hA a.2⟩
    let fb : complexify m A := ⟨lpOfReal m b.1, lpOfReal_mem_complexify m hA b.2⟩
    let ifb : complexify m A := ⟨Complex.I • fb.1, complexify_smul_mem m hA Complex.I fb.2⟩
    have hf_decomp : ∀ φ : GelfandSpectrum m A,
        φ.1 f = ((G.toFun a φ : ℝ) : ℂ) + Complex.I * ((G.toFun b φ : ℝ) : ℂ) := fun φ => by
      rw [φ.2.2.2.1 fa ifb f (lp_decomp_re_im m f.1),
        φ.2.2.2.2.1 Complex.I fb ifb rfl,
        ← G.eval_eq a fa (lpOfReal_ae m a.1) φ,
        ← G.eval_eq b fb (lpOfReal_ae m b.1) φ]
    simp_rw [hf_decomp]
    have hi1 : Integrable (fun φ => ((G.toFun a φ : ℝ) : ℂ)) μ :=
      ((G.toFun a).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).ofReal
    have hi2 : Integrable (fun φ => ((G.toFun b φ : ℝ) : ℂ)) μ :=
      ((G.toFun b).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).ofReal
    rw [integral_add hi1 (hi2.const_mul Complex.I), integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal,
      hint_real (G.toFun a), hint_real (G.toFun b),
      G.left_inv, G.left_inv]
    have hia : Integrable (fun x => ((a.1 x : ℝ) : ℂ)) m :=
      (lp_integrable _ a.1).ofReal
    have hib : Integrable (fun x => ((b.1 x : ℝ) : ℂ)) m :=
      (lp_integrable _ b.1).ofReal
    have hae : ∀ᵐ x ∂m, f.1 x = ((a.1 x : ℝ) : ℂ) + Complex.I * ((b.1 x : ℝ) : ℂ) := by
      filter_upwards [lpRe_ae m f.1, lpIm_ae m f.1] with x h1 h2
      change f.1 x = ((lpRe m f.1 x : ℝ) : ℂ) + Complex.I * ((lpIm m f.1 x : ℝ) : ℂ)
      rw [h1, h2]
      simpa [mul_comm] using (Complex.re_add_im (f.1 x)).symm
    rw [integral_congr_ae hae, integral_add hia (hib.const_mul Complex.I),
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
  refine ⟨μ, hind, fun ν hν => ?_⟩
  rcases hν with ⟨hνp, hνr, hνi⟩
  have := hνp
  have := hνr
  refine Measure.ext_of_integral_eq_on_compactlySupported fun u => ?_
  have h := G.integral_eq hA ⟨hνp, hνr, hνi⟩ (G.invFun u.toContinuousMap)
  rw [G.right_inv] at h
  exact h.trans (hint_real u.toContinuousMap).symm


/-! ### Section 2: `L^∞` Banach-algebra isomorphism iff weak-* density (`main.2` & `main.5`) -/

section LinftyCharacterization

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]

def lpInd (E : Set X) (hE : MeasurableSet E) : Lp ℝ ⊤ m :=
  indicatorConstLp ⊤ hE (measure_ne_top m E) (1 : ℝ)

lemma lpInd_ae (E : Set X) (hE : MeasurableSet E) :
    ∀ᵐ x ∂m, lpInd m E hE x = E.indicator (fun _ => (1 : ℝ)) x :=
  indicatorConstLp_coeFn

def lpAbs (f : Lp ℝ ⊤ m) : Lp ℝ ⊤ m :=
  (memLp_top_of_bound (Lp.aestronglyMeasurable f).norm ‖f‖ (by
    filter_upwards [ae_norm_le_lp_top m f] with x hx
    simpa using hx)).toLp (fun x => |f x|)

omit [IsProbabilityMeasure m] in
lemma lpAbs_ae (f : Lp ℝ ⊤ m) : ∀ᵐ x ∂m, lpAbs m f x = |f x| :=
  MemLp.coeFn_toLp _

lemma lpAbs_mem_A {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {a : Lp ℝ ⊤ m} (ha : a ∈ A) : lpAbs m a ∈ A := by
  let G := CAlg.realGelfand (m := m) hA
  let u : C(GelfandSpectrum m A, ℝ) :=
    ⟨fun φ => |G.toFun ⟨a, ha⟩ φ|, continuous_abs.comp (G.toFun ⟨a, ha⟩).continuous⟩
  let b := G.invFun u
  have hb_nn : ∀ᵐ x ∂m, 0 ≤ b.1 x :=
    (G.nonneg_iff b).mp (by rw [G.right_inv]; exact fun _ => abs_nonneg _)
  have hb_sq : lpMul m b.1 b.1 = lpMul m a a := by
    have h1 : G.toFun ⟨lpMul m b.1 b.1, lpMul_mem_A m hA b.2 b.2⟩ =
        G.toFun ⟨lpMul m a a, lpMul_mem_A m hA ha ha⟩ := by
      rw [G.map_mul b b, G.map_mul ⟨a, ha⟩ ⟨a, ha⟩, G.right_inv]
      ext φ; change |G.toFun ⟨a, ha⟩ φ| * |G.toFun ⟨a, ha⟩ φ| = _; exact abs_mul_abs_self _
    exact congr_arg Subtype.val (G.injective h1)
  refine mem_A_of_ae_eq m b.2 ?_
  filter_upwards [lpAbs_ae m a, hb_nn, Lp.ext_iff.mp hb_sq,
    lpMul_ae m b.1 b.1, lpMul_ae m a a] with x h1 h2 h3 h4 h5
  rw [h1]; rw [h4, h5] at h3
  have h6 : |b.1 x| = |a x| := by rwa [← sq, ← sq, sq_eq_sq_iff_abs_eq_abs] at h3
  rw [abs_of_nonneg h2] at h6
  exact h6.symm

lemma lpClamp01_mem_A {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {a : Lp ℝ ⊤ m} (ha : a ∈ A) :
    ∃ c ∈ A, ∀ᵐ x ∂m, c x = max 0 (min 1 (a x)) := by
  let u := lpOne m ℝ
  have hu : u ∈ A := lpOne_mem_A m hA
  let d : Lp ℝ ⊤ m := (1 / 2 : ℝ) • (u + a - lpAbs m (u - a))
  have hd : d ∈ A := hA.2.2.2.1 (1 / 2) _
    (sub_mem_A m hA (hA.2.2.1 _ hu _ ha) (lpAbs_mem_A m hA (sub_mem_A m hA hu ha)))
  let c : Lp ℝ ⊤ m := (1 / 2 : ℝ) • (d + lpAbs m d)
  have hc : c ∈ A := hA.2.2.2.1 (1 / 2) _ (hA.2.2.1 _ hd _ (lpAbs_mem_A m hA hd))
  refine ⟨c, hc, ?_⟩
  have hd_ae : ∀ᵐ x ∂m, d x = min 1 (a x) := by
    filter_upwards [coeFn_smul' _ (1 / 2 : ℝ) (u + a - lpAbs m (u - a)),
      coeFn_sub' _ (u + a) (lpAbs m (u - a)), coeFn_add' _ u a,
      lpAbs_ae m (u - a), coeFn_sub' _ u a, lpOne_ae m ℝ] with x h1 h2 h3 h4 h5 h6
    simp only [d, u, h1, h2, h3, h4, h5, h6,
      smul_eq_mul]
    rcases le_total 1 (a x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  filter_upwards [coeFn_smul' _ (1 / 2 : ℝ) (d + lpAbs m d),
    coeFn_add' _ d (lpAbs m d), lpAbs_ae m d, hd_ae] with x h1 h2 h3 h4
  rw [h1, smul_eq_mul, h2, h3, h4]
  rcases le_total 0 (min 1 (a x)) with h | h
  · rw [max_eq_right h, abs_of_nonneg h]; ring
  · rw [max_eq_left h, abs_of_nonpos h]; ring

lemma exists_topToL2 (f : Lp ℝ ⊤ m) : ∃ h : Lp ℝ 2 m, ∀ᵐ x ∂m, h x = f x :=
  ⟨((Lp.memLp f).mono_exponent (by simp)).toLp f, MemLp.coeFn_toLp _⟩

def topToL2 (f : Lp ℝ ⊤ m) : Lp ℝ 2 m := (exists_topToL2 m f).choose

lemma topToL2_ae (f : Lp ℝ ⊤ m) : ∀ᵐ x ∂m, topToL2 m f x = f x :=
  (exists_topToL2 m f).choose_spec

lemma topToL2_add (f g : Lp ℝ ⊤ m) : topToL2 m (f + g) = topToL2 m f + topToL2 m g :=
  Lp.ext_iff.mpr (by
    filter_upwards [topToL2_ae m (f + g), coeFn_add' _ f g,
      coeFn_add' _ (topToL2 m f) (topToL2 m g), topToL2_ae m f, topToL2_ae m g]
      with y h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5])

lemma topToL2_sub (f g : Lp ℝ ⊤ m) : topToL2 m (f - g) = topToL2 m f - topToL2 m g :=
  Lp.ext_iff.mpr (by
    filter_upwards [topToL2_ae m (f - g), coeFn_sub' _ f g,
      coeFn_sub' _ (topToL2 m f) (topToL2 m g), topToL2_ae m f, topToL2_ae m g]
      with y h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5])

lemma topToL2_smul (c : ℝ) (f : Lp ℝ ⊤ m) : topToL2 m (c • f) = c • topToL2 m f :=
  Lp.ext_iff.mpr (by
    filter_upwards [topToL2_ae m (c • f), coeFn_smul' _ c f,
      coeFn_smul' _ c (topToL2 m f), topToL2_ae m f] with y h1 h2 h3 h4
    rw [h1, h2, h3, h4])

lemma topToL2_injective : Function.Injective (topToL2 m) := fun f g hfg =>
  Lp.ext_iff.mpr (by
    filter_upwards [topToL2_ae m f, topToL2_ae m g, Lp.ext_iff.mp hfg] with y h1 h2 h3
    rw [← h1, ← h2, h3])

omit [IsProbabilityMeasure m] in
lemma l2_norm_sq_eq_integral (f : Lp ℝ 2 m) : ‖f‖ ^ 2 = ∫ y, f y * f y ∂m := by
  have h := L2.inner_def (α := X) (E := ℝ) (𝕜 := ℝ) (μ := m) f f
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]; exact integral_congr_ae (Eventually.of_forall fun y => by simp [sq])

lemma dense_topToL2_of_weakStarDense {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    (hwd : IsWeakStarDense m A) : Dense (topToL2 m '' A) := by
  let M : Submodule ℝ (Lp ℝ 2 m) :=
    { carrier := topToL2 m '' A
      zero_mem' := ⟨0, zero_mem_A m hA, Lp.ext_iff.mpr (by
        filter_upwards [topToL2_ae m 0, coeFn_zero' m ℝ ⊤, coeFn_zero' m ℝ 2]
          with x h1 h2 h3; rw [h1, h2, h3])⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, hA.2.2.1 a ha b hb, topToL2_add m a b⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, rfl⟩
        exact ⟨c • a, hA.2.2.2.1 c a ha, topToL2_smul m c a⟩ }
  change Dense (M : Set (Lp ℝ 2 m))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  suffices h : M.topologicalClosureᗮ = ⊥ by
    have ho := Submodule.orthogonal_orthogonal M.topologicalClosure
    rw [h, Submodule.bot_orthogonal_eq_top] at ho
    exact ho.symm
  rw [Submodule.eq_bot_iff]
  intro w hw
  have hmem1 : MemLp w 1 m := (Lp.memLp w).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let g : Lp ℝ 1 m := hmem1.toLp w
  have hg0 : g = 0 := by
    apply hwd
    intro a ha
    have hmemM : topToL2 m a ∈ M.topologicalClosure :=
      Submodule.le_topologicalClosure M ⟨a, ha, rfl⟩
    have horth : inner ℝ (topToL2 m a) w = 0 :=
      real_inner_comm w (topToL2 m a) ▸ (Submodule.mem_orthogonal' _ _).mp hw _ hmemM
    rw [L2.inner_def] at horth
    rw [← horth]
    refine integral_congr_ae ?_
    filter_upwards [topToL2_ae m a, MemLp.coeFn_toLp hmem1] with x h1 h2
    simp [g, h1, h2, mul_comm]
  rw [Lp.ext_iff]
  filter_upwards [MemLp.coeFn_toLp hmem1, Lp.ext_iff.mp hg0,
    coeFn_zero' m ℝ 1, coeFn_zero' m ℝ 2] with x h1 h2 h3 h4
  rw [← h1, h2, h3, h4]

lemma ae_le_of_forall_setIntegral_le {f : X → ℝ} (hf : Integrable f m) {C : ℝ}
    (hbound : ∀ E : Set X, MeasurableSet E → ∫ y in E, f y ∂m ≤ C * m.real E) :
    ∀ᵐ y ∂m, f y ≤ C := by
  have hnull : ∀ k : ℕ, m {y | C + 1 / ((k : ℝ) + 1) ≤ f y} = 0 := fun k => by
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let fm := hf.aestronglyMeasurable.mk f
    have hfm_ae : f =ᵐ[m] fm := hf.aestronglyMeasurable.ae_eq_mk
    let E : Set X := {y | C + δ ≤ fm y}
    have hEm : MeasurableSet E :=
      measurableSet_le measurable_const hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hle1 : (C + δ) * m.real E ≤ ∫ y in E, f y ∂m := by
      rw [setIntegral_congr_ae hEm (hfm_ae.mono fun _ hy _ => hy)]
      have hconst : (C + δ) * m.real E = ∫ _ in E, (C + δ) ∂m := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top m E))
        (hf.congr hfm_ae).integrableOn hEm (fun _ hy => hy)
    have hle2 : ∫ y in E, f y ∂m ≤ C * m.real E := hbound E hEm
    have hmr0 : m.real E = 0 := le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hδ) ENNReal.toReal_nonneg
    have hmE0 : m E = 0 :=
      ((ENNReal.toReal_eq_zero_iff (m E)).mp hmr0).resolve_right (measure_ne_top m E)
    refine measure_mono_null ?_ (measure_union_null hmE0 (ae_iff.mp hfm_ae))
    intro y hy
    by_cases heq : f y = fm y
    · exact Or.inl (show C + δ ≤ fm y by rwa [← heq])
    · exact Or.inr heq
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null hnull)
  intro y hy
  have hlt : C < f y := lt_of_not_ge hy
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  refine mem_iUnion.mpr ⟨k, ?_⟩
  change C + 1 / ((k : ℝ) + 1) ≤ f y
  linarith

lemma ae_abs_le_of_forall_setIntegral_le {f : X → ℝ} (hf : Integrable f m) {C : ℝ}
    (hbound : ∀ E : Set X, MeasurableSet E → |∫ y in E, f y ∂m| ≤ C * m.real E) :
    ∀ᵐ y ∂m, |f y| ≤ C := by
  have h1 := ae_le_of_forall_setIntegral_le m hf fun E hE => (le_abs_self _).trans (hbound E hE)
  have h2 := ae_le_of_forall_setIntegral_le m hf.neg fun E hE => by
    change ∫ y in E, -f y ∂m ≤ C * m.real E
    rw [integral_neg]; exact (neg_le_abs _).trans (hbound E hE)
  filter_upwards [h1, h2] with y hy1 hy2
  have hy2' : -f y ≤ C := hy2
  exact abs_le.mpr ⟨by linarith, hy1⟩

lemma clamp_sq_sub_ind_le (t : ℝ) (b : Bool) :
    let c := max (0 : ℝ) (min 1 t)
    |c * c - (if b then 1 else 0)| ≤ 2 * |(if b then 1 else 0) - t| := by
  intro c
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg hc0]
    have hcl : c ≤ |t| := by
      rcases le_total 0 (min 1 t) with h | h
      · exact (max_eq_right h).trans_le ((min_le_right _ _).trans (le_abs_self _))
      · exact (max_eq_left h).trans_le (abs_nonneg _)
    nlinarith [abs_nonneg t]
  · simp only [↓reduceIte]
    have hcl : |c - 1| ≤ |1 - t| := by
      simp only [c]
      rcases le_total 1 t with h | h
      · simp [min_eq_left h]
      · rcases le_total 0 t with h' | h'
        · rw [min_eq_right h, max_eq_right h', abs_sub_comm]
        · rw [min_eq_right h, max_eq_left h', abs_of_nonpos (by linarith),
            abs_of_nonneg (by linarith)]; linarith
    have hfac : |c * c - 1| = |c - 1| * |c + 1| := by rw [← abs_mul]; congr 1; ring
    rw [hfac]
    have h2 : |c + 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (c - 1)]

/-- Backward direction of `main.2`, also recording integral preservation. -/
lemma l2_unitary_of_weakStarDense {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {μ : Measure (GelfandSpectrum m A)} (hμ : IsInducedGelfandMeasure m A μ)
    (hwd : IsWeakStarDense m A) :
    have := hμ.1; have := hμ.2.1; have := (CAlg.realGelfand (m := m) hA).compactS
    ∃ U : Lp ℝ 2 m ≃ₗᵢ[ℝ] Lp ℝ 2 μ,
      (∀ (a : Lp ℝ ⊤ m) (ha : a ∈ A),
        U (topToL2 m a) =
          ContinuousMap.toLp 2 μ ℝ ((CAlg.realGelfand (m := m) hA).toFun ⟨a, ha⟩)) ∧
      (∀ (f : Lp ℝ 2 m) (b : {z : Lp ℝ ⊤ m // z ∈ A}),
        ∫ φ, U f φ * (CAlg.realGelfand (m := m) hA).toFun b φ ∂μ =
          ∫ x, f x * b.1 x ∂m) := by
  have := hμ.1; have := hμ.2.1
  let G := CAlg.realGelfand (m := m) hA
  have := G.compactS; have := G.t2S
  let M : Submodule ℝ (Lp ℝ 2 m) :=
    { carrier := topToL2 m '' A
      zero_mem' := ⟨0, zero_mem_A m hA, Lp.ext_iff.mpr (by
        filter_upwards [topToL2_ae m 0, coeFn_zero' m ℝ ⊤, coeFn_zero' m ℝ 2]
          with x h1 h2 h3; rw [h1, h2, h3])⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, hA.2.2.1 a ha b hb, topToL2_add m a b⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, rfl⟩
        exact ⟨c • a, hA.2.2.2.1 c a ha, topToL2_smul m c a⟩ }
  have hM_dense : Dense (M : Set (Lp ℝ 2 m)) := dense_topToL2_of_weakStarDense m hA hwd
  let pickA : M → {a : Lp ℝ ⊤ m // a ∈ A} := fun z => ⟨z.2.choose, z.2.choose_spec.1⟩
  have hpickA : ∀ z : M, topToL2 m (pickA z).1 = z.1 := fun z => z.2.choose_spec.2
  have hpickA_eq : ∀ (a : Lp ℝ ⊤ m) (ha : a ∈ A),
      pickA ⟨topToL2 m a, ⟨a, ha, rfl⟩⟩ = ⟨a, ha⟩ := fun a ha =>
    Subtype.ext (topToL2_injective m (hpickA ⟨topToL2 m a, ⟨a, ha, rfl⟩⟩))
  let toL2S : C(GelfandSpectrum m A, ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  have hT0_norm : ∀ a : {a : Lp ℝ ⊤ m // a ∈ A},
      ‖toL2S (G.toFun a)‖ = ‖topToL2 m a.1‖ := fun a => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [l2_norm_sq_eq_integral μ, l2_norm_sq_eq_integral m]
    have ha2 := lpMul_mem_A m hA a.2 a.2
    have hlhs : ∫ φ, toL2S (G.toFun a) φ * toL2S (G.toFun a) φ ∂μ =
        ∫ φ, G.toFun ⟨lpMul m a.1 a.1, ha2⟩ φ ∂μ := by
      rw [G.map_mul a a]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (G.toFun a)] with φ hφ
      dsimp only [toL2S]; rw [hφ]; rfl
    have hrhs : ∫ x, topToL2 m a.1 x * topToL2 m a.1 x ∂m = ∫ x, lpMul m a.1 a.1 x ∂m := by
      refine integral_congr_ae ?_
      filter_upwards [topToL2_ae m a.1, lpMul_ae m a.1 a.1] with x h1 h2; rw [h1, h2]
    rw [hlhs, hrhs, G.integral_eq hA hμ]
  let T0 : M →ₗᵢ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun z => toL2S (G.toFun (pickA z))
      map_add' := fun z w => by
        have hab := hA.2.2.1 _ (pickA z).2 _ (pickA w).2
        have heq : pickA (z + w) = ⟨(pickA z).1 + (pickA w).1, hab⟩ :=
          Subtype.ext (topToL2_injective m (by rw [hpickA, topToL2_add, hpickA, hpickA]; rfl))
        rw [heq, G.map_add, map_add]
      map_smul' := fun c z => by
        have hca := hA.2.2.2.1 c _ (pickA z).2
        have heq : pickA (c • z) = ⟨c • (pickA z).1, hca⟩ :=
          Subtype.ext (topToL2_injective m (by rw [hpickA, topToL2_smul, hpickA]; rfl))
        rw [heq, G.map_smul, map_smul]; rfl
      norm_map' := fun z => by
        change ‖toL2S (G.toFun (pickA z))‖ = ‖z.1‖
        rw [hT0_norm, hpickA] }
  let T0clm : M →L[ℝ] Lp ℝ 2 μ := T0.toLinearMap.mkContinuous 1
    (fun z => by rw [one_mul]; exact (T0.norm_map z).le)
  have hsub_dense : DenseRange (M.subtypeL : M →L[ℝ] Lp ℝ 2 m) := by
    simpa [Submodule.range_subtype] using hM_dense
  have hsub_unif : IsUniformInducing (M.subtypeL : M →L[ℝ] Lp ℝ 2 m) :=
    (show Isometry (M.subtypeL : M →L[ℝ] Lp ℝ 2 m) from fun _ _ => rfl).isUniformInducing
  let U0clm : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 μ := T0clm.extend M.subtypeL
  have hU0clm_apply : ∀ z : M, U0clm z.1 = T0 z := fun z =>
    T0clm.extend_eq hsub_dense hsub_unif z
  let U0 : Lp ℝ 2 m →ₗᵢ[ℝ] Lp ℝ 2 μ :=
    { U0clm.toLinearMap with
      norm_map' := fun x => by
        refine DenseRange.induction_on hsub_dense x
          (isClosed_eq (continuous_norm.comp U0clm.continuous) continuous_norm)
          (fun z => by change ‖U0clm z.1‖ = ‖z.1‖; rw [hU0clm_apply z]; exact T0.norm_map z) }
  have hU0_on_A : ∀ (a : Lp ℝ ⊤ m) (ha : a ∈ A),
      U0 (topToL2 m a) = toL2S (G.toFun ⟨a, ha⟩) := fun a ha => by
    change U0clm (topToL2 m a) = toL2S (G.toFun ⟨a, ha⟩)
    rw [hU0clm_apply ⟨topToL2 m a, ⟨a, ha, rfl⟩⟩]
    simp [T0, hpickA_eq a ha]
  have hU0_surj : Function.Surjective U0 := by
    have hclosed : IsClosed (Set.range U0) :=
      U0.isometry.isUniformInducing.isComplete_range.isClosed
    have hdense_range : Dense (Set.range U0) := by
      refine (ContinuousMap.toLp_denseRange (α := GelfandSpectrum m A) (p := 2) ℝ μ ℝ (by norm_num)).mono ?_
      rintro _ ⟨u, rfl⟩
      exact ⟨topToL2 m (G.invFun u).1, by
        rw [hU0_on_A (G.invFun u).1 (G.invFun u).2, G.right_inv]⟩
    rw [← Set.range_eq_univ]
    exact hclosed.closure_eq.symm.trans hdense_range.closure_eq
  let U : Lp ℝ 2 m ≃ₗᵢ[ℝ] Lp ℝ 2 μ := LinearIsometryEquiv.ofSurjective U0 hU0_surj
  have hU_on_A : ∀ (a : Lp ℝ ⊤ m) (ha : a ∈ A),
      U (topToL2 m a) = toL2S (G.toFun ⟨a, ha⟩) := hU0_on_A
  have htriple : ∀ (f : Lp ℝ 2 m) (b : {z : Lp ℝ ⊤ m // z ∈ A}),
      ∫ φ, U f φ * G.toFun b φ ∂μ = ∫ x, f x * b.1 x ∂m := fun f b => by
    have h1 := U.inner_map_map f (topToL2 m b.1)
    rw [hU_on_A b.1 b.2, L2.inner_def, L2.inner_def] at h1
    have hlhs : ∫ φ, inner ℝ (U f φ) (toL2S (G.toFun b) φ) ∂μ =
        ∫ φ, U f φ * G.toFun b φ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (G.toFun b)] with φ hφ
      dsimp only [toL2S]; rw [hφ]; exact mul_comm _ _
    have hrhs : ∫ x, inner ℝ (f x) (topToL2 m b.1 x) ∂m = ∫ x, f x * b.1 x ∂m := by
      refine integral_congr_ae ?_
      filter_upwards [topToL2_ae m b.1] with x hx; change topToL2 m b.1 x * f x = _; rw [hx, mul_comm]
    rwa [hlhs, hrhs] at h1
  exact ⟨U, hU_on_A, htriple⟩

lemma l2_set_integral_approx {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] (w q : Lp ℝ 2 ν) (E : Set Y) (hE : MeasurableSet E) (C δ : ℝ)
    (hC : 0 ≤ C)
    (hdist : ‖q - indicatorConstLp 2 hE (measure_ne_top ν E) (1 : ℝ)‖ ≤ 2 * δ)
    (hest : |∫ y, w y * q y ∂ν| ≤ C * ∫ y, q y ∂ν) :
    |∫ y in E, w y ∂ν| ≤ C * ν.real E + (‖w‖ + C) * (2 * δ) := by
  let indE : Lp ℝ 2 ν := indicatorConstLp 2 hE (measure_ne_top ν E) (1 : ℝ)
  have hd1 : |(∫ y in E, w y ∂ν) - (∫ y, w y * q y ∂ν)| ≤ ‖w‖ * (2 * δ) := by
    have h1 : ∫ y in E, w y ∂ν = ∫ y, w y * indE y ∂ν := by
      rw [← integral_indicator hE]; refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE)
        (hμs := measure_ne_top ν E) (c := (1 : ℝ))] with y hy
      rw [hy]; by_cases h : y ∈ E <;> simp [h]
    have heq : (∫ y, w y * indE y ∂ν) - (∫ y, w y * q y ∂ν) = inner ℝ w (indE - q) := by
      have hi1 := L2.integrable_inner (𝕜 := ℝ) w indE
      have hi2 := L2.integrable_inner (𝕜 := ℝ) w q
      have hsub := integral_sub hi1 hi2
      rw [L2.inner_def]
      refine (Eq.trans ?_ hsub.symm).trans (integral_congr_ae ?_)
      · congr 1
        · exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
        · exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
      · filter_upwards [coeFn_sub' ν indE q] with y hy
        change inner ℝ (w y) (indE y) - inner ℝ (w y) (q y) = inner ℝ (w y) ((indE - q) y)
        rw [hy]; simp [sub_mul]
    rw [h1, heq, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hdist) (norm_nonneg w))
  have hd2 : |(∫ y, q y ∂ν) - ν.real E| ≤ 2 * δ := by
    let oneL2 : Lp ℝ 2 ν := topToL2 ν (lpOne ν ℝ)
    have hone : ‖oneL2‖ ≤ 1 := by
      have hsq : ‖oneL2‖ ^ 2 = 1 := by
        rw [l2_norm_sq_eq_integral ν]
        have : ∫ y, oneL2 y * oneL2 y ∂ν = ∫ _ : Y, (1 : ℝ) ∂ν :=
          integral_congr_ae (by
            filter_upwards [topToL2_ae ν (lpOne ν ℝ), lpOne_ae ν ℝ] with y k1 k2
            dsimp only [oneL2]; rw [k1, k2, mul_one])
        rw [this, integral_const, smul_eq_mul, mul_one]; simp
      nlinarith [norm_nonneg oneL2]
    have heq : (∫ y, q y ∂ν) - ν.real E = inner ℝ oneL2 (q - indE) := by
      rw [L2.inner_def]
      have hE1 : ν.real E = ∫ y, indE y ∂ν := by
        rw [integral_congr_ae (indicatorConstLp_coeFn (p := 2) (hs := hE)
          (hμs := measure_ne_top ν E) (c := (1 : ℝ))), integral_indicator_const _ hE]; simp
      rw [hE1, ← integral_sub ((Lp.memLp q).integrable one_le_two)
        ((Lp.memLp indE).integrable one_le_two)]
      refine integral_congr_ae ?_
      filter_upwards [topToL2_ae ν (lpOne ν ℝ), lpOne_ae ν ℝ, coeFn_sub' ν q indE]
        with y k1 k2 k3
      dsimp only [oneL2] at k1 ⊢; rw [k1, k2, k3]; simp
    rw [heq, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul hone hdist (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have a1 := abs_le.mp hd1; have a2 := abs_le.mp hd2; have a3 := abs_le.mp hest
  have hCd2 : C * ((∫ y, q y ∂ν) - ν.real E) ≤ C * (2 * δ) :=
    mul_le_mul_of_nonneg_left a2.2 hC
  exact abs_le.mpr ⟨by nlinarith [norm_nonneg w], by nlinarith [norm_nonneg w]⟩

lemma l2_unitary_linfty_bounds {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {μ : Measure (GelfandSpectrum m A)} [IsProbabilityMeasure μ]
    (hμ : IsInducedGelfandMeasure m A μ)
    (hwd : IsWeakStarDense m A)
    (hcomp : CompactSpace (GelfandSpectrum m A))
    (U : Lp ℝ 2 m ≃ₗᵢ[ℝ] Lp ℝ 2 μ)
    (hU_on_A : ∀ (a : Lp ℝ ⊤ m) (ha : a ∈ A),
      U (topToL2 m a) =
        ContinuousMap.toLp 2 μ ℝ ((CAlg.realGelfand (m := m) hA).toFun ⟨a, ha⟩))
    (htriple : ∀ (f : Lp ℝ 2 m) (b : {z : Lp ℝ ⊤ m // z ∈ A}),
      ∫ φ, U f φ * (CAlg.realGelfand (m := m) hA).toFun b φ ∂μ = ∫ x, f x * b.1 x ∂m) :
    (∀ f : Lp ℝ ⊤ m, ∀ᵐ φ ∂μ, |U (topToL2 m f) φ| ≤ ‖f‖) ∧
    (∀ g : Lp ℝ ⊤ μ, ∀ᵐ x ∂m, |U.symm (topToL2 μ g) x| ≤ ‖g‖) := by
  have := hμ.1; have := hμ.2.1
  let G := CAlg.realGelfand (m := m) hA
  have := G.compactS; have := G.t2S
  let toL2S : C(GelfandSpectrum m A, ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  have hU_bound : ∀ f : Lp ℝ ⊤ m, ∀ᵐ φ ∂μ, |U (topToL2 m f) φ| ≤ ‖f‖ := fun f => by
    refine ae_abs_le_of_forall_setIntegral_le μ
      ((Lp.memLp (U (topToL2 m f))).integrable one_le_two) fun E hE => ?_
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    let indE : Lp ℝ 2 μ := indicatorConstLp 2 hE (measure_ne_top μ E) (1 : ℝ)
    set Mf := ‖U (topToL2 m f)‖ + ‖f‖ + 1
    have hMf : 0 < Mf := by positivity
    set δ := ε / (4 * Mf)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hdenseC := Metric.denseRange_iff.mp (ContinuousMap.toLp_denseRange (α := GelfandSpectrum m A) (p := 2) ℝ μ ℝ (by norm_num))
    obtain ⟨u0, hu0⟩ := hdenseC indE δ hδ
    rw [dist_eq_norm] at hu0
    let u : C(GelfandSpectrum m A, ℝ) :=
      ⟨fun φ => max 0 (min 1 (u0 φ)),
       continuous_const.max (continuous_const.min u0.continuous)⟩
    let b := G.invFun u
    let b2 : {z : Lp ℝ ⊤ m // z ∈ A} := ⟨lpMul m b.1 b.1, lpMul_mem_A m hA b.2 b.2⟩
    have hΓb2 : G.toFun b2 = u * u := by rw [G.map_mul, G.right_inv]
    have hdist : ‖toL2S (u * u) - indE‖ ≤ 2 * δ := by
      have hnorm : ‖toL2S (u * u) - indE‖ ≤ ‖(2 : ℝ) • (indE - toL2S u0)‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae ?_)
        filter_upwards [coeFn_sub' _ (toL2S (u * u)) indE,
          coeFn_smul' _ (2 : ℝ) (indE - toL2S u0), coeFn_sub' _ indE (toL2S u0),
          ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (u * u), ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) u0,
          indicatorConstLp_coeFn (p := 2) (hs := hE)
            (hμs := measure_ne_top μ E) (c := (1 : ℝ))] with φ k1 k2 k3 k4 k5 k6
        dsimp only [toL2S] at k1 k2 k3
        rw [k1, k2, k3, k4, k5, smul_eq_mul]
        dsimp only [indE]
        rw [k6, ContinuousMap.mul_apply]
        dsimp only [u, ContinuousMap.coe_mk]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        classical
        by_cases h : φ ∈ E
        · simpa [indicator_of_mem h] using clamp_sq_sub_ind_le (u0 φ) true
        · simpa [indicator_of_notMem h] using clamp_sq_sub_ind_le (u0 φ) false
      rw [norm_smul, Real.norm_ofNat] at hnorm
      linarith
    have hest : |∫ φ, U (topToL2 m f) φ * toL2S (u * u) φ ∂μ| ≤
        ‖f‖ * ∫ φ, toL2S (u * u) φ ∂μ := by
      have hl : ∫ φ, U (topToL2 m f) φ * toL2S (u * u) φ ∂μ =
          ∫ φ, U (topToL2 m f) φ * G.toFun b2 φ ∂μ := by
        rw [hΓb2]; refine integral_congr_ae ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (u * u)] with φ hφ; dsimp only [toL2S]; rw [hφ]
      have hr : ∫ φ, toL2S (u * u) φ ∂μ = ∫ x, b2.1 x ∂m := by
        rw [← G.integral_eq hA hμ b2, hΓb2]
        exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (u * u))
      rw [hl, hr, htriple]
      have hb2_nn : ∀ᵐ x ∂m, 0 ≤ b2.1 x := by
        filter_upwards [lpMul_ae m b.1 b.1] with x hx; rw [hx]; exact mul_self_nonneg _
      have hint1 : Integrable (fun x => ‖topToL2 m f x * b2.1 x‖) m :=
        (lp_integrable _ (lpMul m f b2.1)).norm.congr (by
          filter_upwards [lpMul_ae m f b2.1, topToL2_ae m f] with x k1 k2; rw [k1, k2])
      calc |∫ x, topToL2 m f x * b2.1 x ∂m|
          ≤ ∫ x, ‖topToL2 m f x * b2.1 x‖ ∂m := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖f‖ * b2.1 x ∂m := integral_mono_ae hint1
            ((lp_integrable _ b2.1).const_mul ‖f‖) (by
              filter_upwards [topToL2_ae m f, ae_norm_le_lp_top m f, hb2_nn] with x k1 k2 k3
              rw [k1, norm_mul, Real.norm_of_nonneg k3]
              exact mul_le_mul_of_nonneg_right k2 k3)
        _ = ‖f‖ * ∫ x, b2.1 x ∂m := integral_const_mul _ _
    have h1 := l2_set_integral_approx μ (U (topToL2 m f)) (toL2S (u * u)) E hE ‖f‖ δ
      (norm_nonneg f) hdist hest
    have h2 : (‖U (topToL2 m f)‖ + ‖f‖) * (2 * δ) < Mf * (2 * δ) :=
      mul_lt_mul_of_pos_right (by simp [Mf]) (by positivity)
    have h3 : Mf * (2 * δ) = ε / 2 := by simp only [δ]; field_simp [hMf.ne']; ring
    linarith
  have hUsym_bound : ∀ g : Lp ℝ ⊤ μ, ∀ᵐ x ∂m, |U.symm (topToL2 μ g) x| ≤ ‖g‖ := fun g => by
    refine ae_abs_le_of_forall_setIntegral_le m
      ((Lp.memLp (U.symm (topToL2 μ g))).integrable one_le_two) fun E hE => ?_
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    let indE : Lp ℝ 2 m := indicatorConstLp 2 hE (measure_ne_top m E) (1 : ℝ)
    set Mg := ‖U.symm (topToL2 μ g)‖ + ‖g‖ + 1
    have hMg : 0 < Mg := by positivity
    set δ := ε / (4 * Mg)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨_, hball, a0, ha0, rfl⟩ :=
      Metric.dense_iff.mp (dense_topToL2_of_weakStarDense m hA hwd) indE δ hδ
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hball
    obtain ⟨c, hcA, hc_ae⟩ := lpClamp01_mem_A m hA ha0
    let c2 : {z : Lp ℝ ⊤ m // z ∈ A} := ⟨lpMul m c c, lpMul_mem_A m hA hcA hcA⟩
    have hdist : ‖topToL2 m c2.1 - indE‖ ≤ 2 * δ := by
      have hnorm : ‖topToL2 m c2.1 - indE‖ ≤ ‖(2 : ℝ) • (indE - topToL2 m a0)‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae ?_)
        filter_upwards [coeFn_sub' _ (topToL2 m c2.1) indE,
          coeFn_smul' _ (2 : ℝ) (indE - topToL2 m a0), coeFn_sub' _ indE (topToL2 m a0),
          topToL2_ae m c2.1, lpMul_ae m c c, hc_ae, topToL2_ae m a0,
          indicatorConstLp_coeFn (p := 2) (hs := hE)
            (hμs := measure_ne_top m E) (c := (1 : ℝ))] with x k1 k2 k3 k4 k5 k6 k7 k8
        simp only [c2, indE, k1, k2, k3, k4, k5, k6, k7, k8, smul_eq_mul]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        classical
        by_cases h : x ∈ E
        · simpa [indicator_of_mem h] using clamp_sq_sub_ind_le (a0 x) true
        · simpa [indicator_of_notMem h] using clamp_sq_sub_ind_le (a0 x) false
      rw [norm_smul, Real.norm_ofNat] at hnorm
      linarith
    have hest : |∫ x, U.symm (topToL2 μ g) x * topToL2 m c2.1 x ∂m| ≤
        ‖g‖ * ∫ x, topToL2 m c2.1 x ∂m := by
      have hl : ∫ x, U.symm (topToL2 μ g) x * topToL2 m c2.1 x ∂m =
          ∫ φ, topToL2 μ g φ * G.toFun c2 φ ∂μ := by
        have htr := htriple (U.symm (topToL2 μ g)) c2
        rw [U.apply_symm_apply] at htr
        exact (integral_congr_ae (by
          filter_upwards [topToL2_ae m c2.1] with x hx; rw [hx])).trans htr.symm
      have hr : ∫ x, topToL2 m c2.1 x ∂m = ∫ φ, G.toFun c2 φ ∂μ :=
        (integral_congr_ae (topToL2_ae m c2.1)).trans (G.integral_eq hA hμ c2).symm
      rw [hl, hr]
      have hc2_nn : ∀ φ, 0 ≤ G.toFun c2 φ := fun φ => by
        change 0 ≤ G.toFun ⟨lpMul m c c, _⟩ φ
        rw [G.map_mul ⟨c, hcA⟩ ⟨c, hcA⟩]; exact mul_self_nonneg _
      have hbdd : MemLp (fun φ => G.toFun c2 φ) ⊤ μ :=
        memLp_top_of_bound (G.toFun c2).continuous.aestronglyMeasurable ‖G.toFun c2‖
          (Eventually.of_forall fun φ => ContinuousMap.norm_coe_le_norm (G.toFun c2) φ)
      have hint1 : Integrable (fun φ => ‖topToL2 μ g φ * G.toFun c2 φ‖) μ :=
        (lp_integrable _ (lpMul μ g (hbdd.toLp _))).norm.congr (by
          filter_upwards [lpMul_ae μ g (hbdd.toLp _), topToL2_ae μ g, MemLp.coeFn_toLp hbdd]
            with φ k1 k2 k3; rw [k1, k2, k3])
      calc |∫ φ, topToL2 μ g φ * G.toFun c2 φ ∂μ|
          ≤ ∫ φ, ‖topToL2 μ g φ * G.toFun c2 φ‖ ∂μ := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ φ, ‖g‖ * G.toFun c2 φ ∂μ := integral_mono_ae hint1
            (((G.toFun c2).continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).const_mul ‖g‖) (by
              filter_upwards [topToL2_ae μ g, ae_norm_le_lp_top μ g] with φ k1 k2
              rw [k1, norm_mul, Real.norm_of_nonneg (hc2_nn φ)]
              exact mul_le_mul_of_nonneg_right k2 (hc2_nn φ))
        _ = ‖g‖ * ∫ φ, G.toFun c2 φ ∂μ := integral_const_mul _ _
    have h1 := l2_set_integral_approx m (U.symm (topToL2 μ g)) (topToL2 m c2.1) E hE ‖g‖ δ
      (norm_nonneg g) hdist hest
    have h2 : (‖U.symm (topToL2 μ g)‖ + ‖g‖) * (2 * δ) < Mg * (2 * δ) :=
      mul_lt_mul_of_pos_right (by simp [Mg]) (by positivity)
    have h3 : Mg * (2 * δ) = ε / 2 := by simp only [δ]; field_simp [hMg.ne']; ring
    linarith
  exact ⟨hU_bound, hUsym_bound⟩

theorem linftyIso_of_weakStarDense {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {μ : Measure (GelfandSpectrum m A)} (hμ : IsInducedGelfandMeasure m A μ)
    (hwd : IsWeakStarDense m A) :
    ∃ Φ : Lp ℝ ⊤ m ≃ₗᵢ[ℝ] Lp ℝ ⊤ μ,
      (∀ u : Lp ℝ ⊤ m, (∀ᵐ x ∂m, u x = 1) → ∀ᵐ φ ∂μ, Φ u φ = 1) ∧
      (∀ f g h : Lp ℝ ⊤ m, (∀ᵐ x ∂m, h x = f x * g x) →
        ∀ᵐ φ ∂μ, Φ h φ = Φ f φ * Φ g φ) ∧
      (∀ a ∈ A, ∀ f : complexify m A, (∀ᵐ x ∂m, f.1 x = ((a x : ℝ) : ℂ)) →
        ∀ᵐ φ ∂μ, ((Φ a φ : ℝ) : ℂ) = φ.1 f) ∧
      (∀ f : Lp ℝ ⊤ m, ∫ φ, Φ f φ ∂μ = ∫ x, f x ∂m) := by
  have := hμ.1
  have := hμ.2.1
  let G := CAlg.realGelfand (m := m) hA
  have := G.compactS
  have := G.t2S
  obtain ⟨U, hU_on_A, htriple⟩ := l2_unitary_of_weakStarDense m hA hμ hwd
  let toL2S : C(GelfandSpectrum m A, ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  obtain ⟨hU_bound, hUsym_bound⟩ :=
    l2_unitary_linfty_bounds m hA hμ hwd G.compactS U hU_on_A htriple
  let Φfun : Lp ℝ ⊤ m → Lp ℝ ⊤ μ := fun f =>
    (memLp_top_of_bound (Lp.aestronglyMeasurable (U (topToL2 m f))) ‖f‖
      (by filter_upwards [hU_bound f] with φ hφ; rwa [Real.norm_eq_abs])).toLp _
  let Ψfun : Lp ℝ ⊤ μ → Lp ℝ ⊤ m := fun g =>
    (memLp_top_of_bound (Lp.aestronglyMeasurable (U.symm (topToL2 μ g))) ‖g‖
      (by filter_upwards [hUsym_bound g] with x hx; rwa [Real.norm_eq_abs])).toLp _
  have hΦ_l2 : ∀ f, topToL2 μ (Φfun f) = U (topToL2 m f) := fun f => Lp.ext_iff.mpr (by
    filter_upwards [topToL2_ae μ (Φfun f), (MemLp.coeFn_toLp _ : ∀ᵐ φ ∂μ, Φfun f φ = _)]
      with φ k1 k2; rw [k1, k2])
  have hΨ_l2 : ∀ g, topToL2 m (Ψfun g) = U.symm (topToL2 μ g) := fun g => Lp.ext_iff.mpr (by
    filter_upwards [topToL2_ae m (Ψfun g), (MemLp.coeFn_toLp _ : ∀ᵐ x ∂m, Ψfun g x = _)]
      with x k1 k2; rw [k1, k2])
  have hleft : ∀ f, Ψfun (Φfun f) = f := fun f =>
    topToL2_injective m (by rw [hΨ_l2, hΦ_l2, U.symm_apply_apply])
  have hright : ∀ g, Φfun (Ψfun g) = g := fun g =>
    topToL2_injective μ (by rw [hΦ_l2, hΨ_l2, U.apply_symm_apply])
  have hΦ_le : ∀ f, ‖Φfun f‖ ≤ ‖f‖ := fun f => lp_top_norm_le_of_ae μ (norm_nonneg f) (by
    filter_upwards [topToL2_ae μ (Φfun f), Lp.ext_iff.mp (hΦ_l2 f), hU_bound f] with φ k1 k2 k3
    rwa [Real.norm_eq_abs, ← k1, k2])
  have hΨ_le : ∀ g, ‖Ψfun g‖ ≤ ‖g‖ := fun g => lp_top_norm_le_of_ae m (norm_nonneg g) (by
    filter_upwards [topToL2_ae m (Ψfun g), Lp.ext_iff.mp (hΨ_l2 g), hUsym_bound g] with x k1 k2 k3
    rwa [Real.norm_eq_abs, ← k1, k2])
  let Φ : Lp ℝ ⊤ m ≃ₗᵢ[ℝ] Lp ℝ ⊤ μ :=
    { toFun := Φfun
      invFun := Ψfun
      left_inv := hleft
      right_inv := hright
      map_add' := fun f g => topToL2_injective μ (by
        rw [hΦ_l2, topToL2_add, map_add, topToL2_add, hΦ_l2, hΦ_l2])
      map_smul' := fun c f => topToL2_injective μ (by
        rw [hΦ_l2, topToL2_smul, map_smul, topToL2_smul, hΦ_l2]; rfl)
      norm_map' := fun f => le_antisymm (hΦ_le f) (by have h := hΨ_le (Φfun f); rwa [hleft f] at h) }
  have hΦ_l2' : ∀ f : Lp ℝ ⊤ m, topToL2 μ (Φ f) = U (topToL2 m f) := hΦ_l2
  have hΦ_A : ∀ (a : Lp ℝ ⊤ m) (ha : a ∈ A), ∀ᵐ φ ∂μ, Φ a φ = G.toFun ⟨a, ha⟩ φ := fun a ha => by
    have heq : topToL2 μ (Φ a) = toL2S (G.toFun ⟨a, ha⟩) := (hΦ_l2' a).trans (hU_on_A a ha)
    filter_upwards [topToL2_ae μ (Φ a), Lp.ext_iff.mp heq,
      ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (G.toFun ⟨a, ha⟩)] with φ k1 k2 k3
    rw [← k1, k2, k3]
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hueq : u = lpOne m ℝ := Lp.ext_iff.mpr (by
      filter_upwards [hu, lpOne_ae m ℝ] with x k1 k2; rw [k1, k2])
    rw [hueq]
    filter_upwards [hΦ_A (lpOne m ℝ) (lpOne_mem_A m hA)] with φ hφ
    rw [hφ, G.map_one (lpOne_mem_A m hA)]; rfl
  · intro f g h hh
    have hheq : h = lpMul m f g := Lp.ext_iff.mpr (by
      filter_upwards [hh, lpMul_ae m f g] with x k1 k2; rw [k1, k2])
    rw [hheq]
    have hstep1 : ∀ (a : Lp ℝ ⊤ m) (ha : a ∈ A),
        Φ (lpMul m a g) = lpMul μ (Φ a) (Φ g) := fun a ha => by
      apply topToL2_injective μ
      apply ext_inner_right ℝ
      intro w
      have hfun_eq : ∀ c : {z : Lp ℝ ⊤ m // z ∈ A},
          inner ℝ (topToL2 μ (Φ (lpMul m a g))) (toL2S (G.toFun c)) =
          inner ℝ (topToL2 μ (lpMul μ (Φ a) (Φ g))) (toL2S (G.toFun c)) := fun c => by
        rw [hΦ_l2', L2.inner_def]
        have hl1 : ∫ φ, inner ℝ (U (topToL2 m (lpMul m a g)) φ) (toL2S (G.toFun c) φ) ∂μ =
            ∫ φ, U (topToL2 m (lpMul m a g)) φ * G.toFun c φ ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (G.toFun c)] with φ hφ
          dsimp only [toL2S]; rw [hφ]; exact mul_comm _ _
        rw [hl1, htriple]
        let ac : {z : Lp ℝ ⊤ m // z ∈ A} := ⟨lpMul m a c.1, lpMul_mem_A m hA ha c.2⟩
        have hmid : ∫ x, topToL2 m (lpMul m a g) x * c.1 x ∂m =
            ∫ x, topToL2 m g x * ac.1 x ∂m := by
          refine integral_congr_ae ?_
          filter_upwards [topToL2_ae m (lpMul m a g), lpMul_ae m a g,
            topToL2_ae m g, lpMul_ae m a c.1] with x k1 k2 k3 k4
          simp only [ac, k1, k2, k3, k4]; ring
        rw [hmid, ← htriple (topToL2 m g) ac, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [topToL2_ae μ (lpMul μ (Φ a) (Φ g)), lpMul_ae μ (Φ a) (Φ g),
          hΦ_A a ha, topToL2_ae μ (Φ g), Lp.ext_iff.mp (hΦ_l2' g),
          ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (G.toFun c)] with φ k1 k2 k3 k4 k5 k6
        have hacφ : (CAlg.realGelfand hA).toFun ac φ = G.toFun ⟨a, ha⟩ φ * G.toFun c φ := by
          change G.toFun ⟨lpMul m a c.1, _⟩ φ = _
          rw [G.map_mul ⟨a, ha⟩ c]; rfl
        dsimp only [toL2S]
        rw [RCLike.inner_apply, conj_trivial, k1, k2, k3, k6, ← k5, k4, hacφ]
        ring
      have hdense : Dense (Set.range (fun c : {z : Lp ℝ ⊤ m // z ∈ A} => toL2S (G.toFun c))) := by
        have hsr : Set.range (fun c => toL2S (G.toFun c)) = Set.range toL2S := by
          ext z; exact ⟨by rintro ⟨c, rfl⟩; exact ⟨G.toFun c, rfl⟩,
            by rintro ⟨u, rfl⟩; exact ⟨G.invFun u, congr_arg toL2S (G.right_inv u)⟩⟩
        rw [hsr]
        exact (ContinuousMap.toLp_denseRange (α := GelfandSpectrum m A) (p := 2) ℝ μ ℝ (by norm_num))
      exact congr_fun ((continuous_const.inner continuous_id).ext_on hdense
        (continuous_const.inner continuous_id) (by rintro _ ⟨c, rfl⟩; exact hfun_eq c)) w
    have hmul_l2_le : ∀ {Y : Type _} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
        (p q : Lp ℝ ⊤ ν), ‖topToL2 ν (lpMul ν p q)‖ ≤ ‖topToL2 ν p‖ * ‖q‖ := by
      intro Y _ ν _ p q
      have hnorm : ‖topToL2 ν (lpMul ν p q)‖ ≤ ‖‖q‖ • topToL2 ν p‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae ?_)
        filter_upwards [topToL2_ae ν (lpMul ν p q), lpMul_ae ν p q,
          coeFn_smul' _ ‖q‖ (topToL2 ν p), topToL2_ae ν p, ae_norm_le_lp_top ν q]
          with y k1 k2 k3 k4 k5
        rw [k1, k2, k3, k4, smul_eq_mul,
          norm_mul, norm_mul, Real.norm_of_nonneg (norm_nonneg q), mul_comm ‖q‖]
        exact mul_le_mul_of_nonneg_left k5 (norm_nonneg _)
      rwa [norm_smul, Real.norm_of_nonneg (norm_nonneg q), mul_comm] at hnorm
    have heq_mul : Φ (lpMul m f g) = lpMul μ (Φ f) (Φ g) := by
      apply topToL2_injective μ
      apply eq_of_dist_eq_zero
      rw [dist_eq_norm]
      refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (norm_nonneg _)
      rw [zero_add]
      set C := 2 * ‖g‖ + 1
      have hC : 0 < C := by positivity
      obtain ⟨_, hball, a, ha, rfl⟩ :=
        Metric.dense_iff.mp (dense_topToL2_of_weakStarDense m hA hwd) (topToL2 m f) (ε / C) (div_pos hε hC)
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hball
      have hsub1 : lpMul m f g - lpMul m a g = lpMul m (f - a) g := Lp.ext_iff.mpr (by
        filter_upwards [coeFn_sub' _ (lpMul m f g) (lpMul m a g), lpMul_ae m f g,
          lpMul_ae m a g, lpMul_ae m (f - a) g, coeFn_sub' _ f a] with x k1 k2 k3 k4 k5
        rw [k1, k2, k3, k4, k5, sub_mul])
      have hd1 : ‖topToL2 μ (Φ (lpMul m f g)) - topToL2 μ (Φ (lpMul m a g))‖ ≤
          ‖topToL2 m f - topToL2 m a‖ * ‖g‖ := by
        rw [← topToL2_sub, ← map_sub, hsub1, hΦ_l2', U.norm_map, ← topToL2_sub]
        exact hmul_l2_le m (f - a) g
      have hsub2 : lpMul μ (Φ a) (Φ g) - lpMul μ (Φ f) (Φ g) =
          lpMul μ (Φ (a - f)) (Φ g) := Lp.ext_iff.mpr (by
        have hmap : Φ (a - f) = Φ a - Φ f := map_sub Φ a f
        filter_upwards [coeFn_sub' _ (lpMul μ (Φ a) (Φ g)) (lpMul μ (Φ f) (Φ g)),
          lpMul_ae μ (Φ a) (Φ g), lpMul_ae μ (Φ f) (Φ g), lpMul_ae μ (Φ (a - f)) (Φ g),
          Lp.ext_iff.mp hmap, coeFn_sub' _ (Φ a) (Φ f)] with φ k1 k2 k3 k4 k5 k6
        rw [k1, k2, k3, k4, k5, k6, sub_mul])
      have hd2 : ‖topToL2 μ (lpMul μ (Φ a) (Φ g)) - topToL2 μ (lpMul μ (Φ f) (Φ g))‖ ≤
          ‖topToL2 m f - topToL2 m a‖ * ‖g‖ := by
        rw [← topToL2_sub, hsub2]
        refine (hmul_l2_le μ (Φ (a - f)) (Φ g)).trans ?_
        rw [hΦ_l2', U.norm_map, Φ.norm_map, topToL2_sub, norm_sub_rev]
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (topToL2 μ (Φ (lpMul m f g))) (topToL2 μ (Φ (lpMul m a g)))
        (topToL2 μ (lpMul μ (Φ f) (Φ g)))
      rw [hstep1 a ha] at htri
      have hle : ‖topToL2 μ (Φ (lpMul m f g)) - topToL2 μ (lpMul μ (Φ f) (Φ g))‖ ≤
          C * ‖topToL2 m f - topToL2 m a‖ := by
        rw [hstep1 a ha] at hd1
        have hsum : ‖topToL2 μ (Φ (lpMul m f g)) - topToL2 μ (lpMul μ (Φ f) (Φ g))‖ ≤
            2 * ‖g‖ * ‖topToL2 m f - topToL2 m a‖ :=
          htri.trans ((add_le_add hd1 hd2).trans_eq (by ring))
        exact hsum.trans (mul_le_mul_of_nonneg_right (by simp [C]) (norm_nonneg _))
      exact hle.trans_lt ((mul_lt_mul_of_pos_left hball hC).trans_eq (mul_div_cancel₀ ε hC.ne'))
    rw [heq_mul]
    exact lpMul_ae μ (Φ f) (Φ g)
  · intro a ha f hf
    filter_upwards [hΦ_A a ha] with φ hφ
    rw [hφ, G.eval_eq ⟨a, ha⟩ f hf φ]
  · intro f
    have h1 := lpOne_mem_A m hA
    have htr := htriple (topToL2 m f) ⟨lpOne m ℝ, h1⟩
    rw [G.map_one h1] at htr
    have hlhs : ∫ φ, Φ f φ ∂μ =
        ∫ φ, U (topToL2 m f) φ * (1 : C(GelfandSpectrum m A, ℝ)) φ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [topToL2_ae μ (Φ f), Lp.ext_iff.mp (hΦ_l2' f)] with φ k1 k2
      rw [← k1, k2]; simp
    have hrhs : ∫ x, f x ∂m = ∫ x, topToL2 m f x * lpOne m ℝ x ∂m := by
      refine integral_congr_ae ?_
      filter_upwards [topToL2_ae m f, lpOne_ae m ℝ] with x k1 k2; simp [k1, k2]
    rw [hlhs, hrhs, htr]

/-- If `h` is `μ`-integrable on a compact space with regular finite measure `μ` and orthogonal to
all `u : C(Y, ℝ)`, then `h =ᵐ[μ] 0`. -/
lemma ae_zero_of_forall_continuous_integral_zero {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] [ν.Regular] {h : Y → ℝ} (hh : Integrable h ν)
    (horth : ∀ u : C(Y, ℝ), ∫ y, u y * h y ∂ν = 0) : h =ᵐ[ν] 0 := by
  suffices hint0 : ∫ y, |h y| ∂ν = 0 by
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun y => abs_nonneg (h y)) hh.abs).mp hint0
    filter_upwards [hae] with y hy
    exact abs_eq_zero.mp hy
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (integral_nonneg fun _ => abs_nonneg _)
  rw [zero_add]
  -- Pick sgn(h) ∈ Lp ℝ 1 ν and approximate in L^1 by clamped continuous functions,
  -- using uniform integrability of h (split |h| > M vs |h| ≤ M)
  have htail : Tendsto (fun M : ℕ => ∫ y in {y | (M : ℝ) < |h y|}, |h y| ∂ν) atTop (𝓝 0) := by
    have hpt : ∀ y, Tendsto (fun M : ℕ =>
        ({z | (M : ℝ) < |h z|}).indicator (fun z => |h z|) y) atTop (𝓝 0) := fun y => by
      obtain ⟨N, hN⟩ := exists_nat_ge |h y|
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun M hM => ?_⟩)
      have hnot : y ∉ {z | (M : ℝ) < |h z|} := not_lt.mpr (hN.trans (Nat.cast_le.mpr hM))
      simp [indicator_of_notMem hnot]
    have hmeas : ∀ M : ℕ, AEStronglyMeasurable
        (({z | (M : ℝ) < |h z|}).indicator (fun z => |h z|)) ν := fun M => by
      let hm := hh.abs.aestronglyMeasurable.mk (fun z => |h z|)
      have hae := hh.abs.aestronglyMeasurable.ae_eq_mk
      have hsm := hh.abs.aestronglyMeasurable.stronglyMeasurable_mk
      refine (hsm.indicator (measurableSet_lt (measurable_const : Measurable fun _ : Y => (M : ℝ)) hsm.measurable)).aestronglyMeasurable.congr ?_
      filter_upwards [hae] with z hz
      have hlt_iff : z ∈ {w : Y | (M : ℝ) < hm w} ↔ z ∈ {w : Y | (M : ℝ) < |h w|} := by
        change (M : ℝ) < hm z ↔ (M : ℝ) < |h z|; rw [hz]
      by_cases hlt : z ∈ {w : Y | (M : ℝ) < hm w}
      · rw [Set.indicator_of_mem hlt, Set.indicator_of_mem (hlt_iff.mp hlt), hz]
      · rw [Set.indicator_of_notMem hlt, Set.indicator_of_notMem (mt hlt_iff.mpr hlt)]
    have ht := tendsto_integral_of_dominated_convergence (fun z => |h z|) hmeas hh.abs
        (fun M => Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs]
          by_cases hlt : z ∈ {w : Y | (M : ℝ) < |h w|}
          · rw [Set.indicator_of_mem hlt, abs_of_nonneg (abs_nonneg _)]
          · rw [Set.indicator_of_notMem hlt, abs_zero]; exact abs_nonneg _)
        (Eventually.of_forall hpt)
    rw [integral_zero] at ht
    exact ht.congr fun M =>
      integral_indicator₀ (nullMeasurableSet_lt aemeasurable_const hh.abs.aemeasurable)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htail (ε / 4) (by positivity))
  specialize hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hM
  let sgn : Y → ℝ := fun y => if 0 < h y then 1 else if h y < 0 then -1 else 0
  have hsgn_meas : AEStronglyMeasurable sgn ν := by
    let hm := hh.aestronglyMeasurable.mk h
    have hae := hh.aestronglyMeasurable.ae_eq_mk
    have hsm := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    let sgnm : Y → ℝ := fun y => if 0 < hm y then 1 else if hm y < 0 then -1 else 0
    have hmeas : Measurable sgnm :=
      Measurable.ite (measurableSet_lt measurable_const hsm) measurable_const
        (Measurable.ite (measurableSet_lt hsm measurable_const) measurable_const measurable_const)
    exact hmeas.aestronglyMeasurable.congr (hae.mono fun y hy => by dsimp only [sgn, sgnm]; rw [hy])
  have hsgn_mem : MemLp sgn 1 ν :=
    memLp_one_iff_integrable.mpr (Integrable.mono' (integrable_const (1 : ℝ)) hsgn_meas
      (Eventually.of_forall fun y => by
        simp only [sgn]; split_ifs <;> norm_num))
  set δ := ε / (4 * ((M : ℝ) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  obtain ⟨u0, hu0⟩ := Metric.denseRange_iff.mp
    (ContinuousMap.toLp_denseRange (α := Y) (p := 1) ℝ ν ℝ ENNReal.one_ne_top) (hsgn_mem.toLp sgn) δ hδ
  rw [dist_eq_norm'] at hu0
  let u : C(Y, ℝ) := ⟨fun y => max (-1) (min 1 (u0 y)),
    continuous_const.max (continuous_const.min u0.continuous)⟩
  have hu_abs : ∀ y, |u y| ≤ 1 := fun y => abs_le.mpr
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hu_l1 : ∫ y, |sgn y - u y| ∂ν ≤ δ := by
    have hle : ∫ y, |sgn y - u y| ∂ν ≤ ∫ y, |sgn y - u0 y| ∂ν := by
      have hi1 : Integrable (fun y => |sgn y - u y|) ν :=
        (hsgn_mem.integrable le_rfl |>.sub
          (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).abs
      have hi2 : Integrable (fun y => |sgn y - u0 y|) ν :=
        (hsgn_mem.integrable le_rfl |>.sub
          (u0.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).abs
      refine integral_mono hi1 hi2 fun y => ?_
      have hs1 : -1 ≤ sgn y ∧ sgn y ≤ 1 := by
        simp only [sgn]; split_ifs <;> constructor <;> norm_num
      simp only [u, ContinuousMap.coe_mk]
      rcases le_total 1 (u0 y) with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rcases le_total (-1) (u0 y) with h2 | h2
        · rw [min_eq_right h1, max_eq_right h2]
        · rw [min_eq_right h1, max_eq_left h2, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
    have hl1_eq : ∫ y, |sgn y - u0 y| ∂ν = ‖ContinuousMap.toLp 1 ν ℝ u0 - hsgn_mem.toLp sgn‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_sub' _ (ContinuousMap.toLp 1 ν ℝ u0) (hsgn_mem.toLp sgn),
        ContinuousMap.coeFn_toLp (p := 1) (μ := ν) (𝕜 := ℝ) u0, MemLp.coeFn_toLp hsgn_mem] with y k1 k2 k3
      rw [k1, k2, k3, Real.norm_eq_abs, abs_sub_comm]
    linarith
  have habs_eq : ∀ y, |h y| = sgn y * h y := fun y => by
    simp only [sgn]
    by_cases h1 : 0 < h y
    · simp [h1, abs_of_pos h1]
    · by_cases h2 : h y < 0
      · simp [h1, h2, abs_of_neg h2]
      · have h0 : h y = 0 := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
        simp [h0]
  have hsplit : ∫ y, |h y| ∂ν = ∫ y, (sgn y - u y) * h y ∂ν := by
    have hiu : Integrable (fun y => u y * h y) ν :=
      Integrable.mono' hh.abs (u.continuous.aestronglyMeasurable.mul hh.aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (hu_abs y) (abs_nonneg _)).trans_eq (one_mul _))
    have his : Integrable (fun y => sgn y * h y) ν := by
      simpa only [← habs_eq] using hh.abs
    simp_rw [sub_mul]
    rw [integral_sub his hiu, horth u, sub_zero]
    exact integral_congr_ae (Eventually.of_forall habs_eq)
  have hpt_le : ∀ y, |(sgn y - u y) * h y| ≤
      ((M : ℝ) + 1) * |sgn y - u y| +
        2 * ({z | (M : ℝ) < |h z|}).indicator (fun z => |h z|) y := fun y => by
    rw [abs_mul]
    by_cases hlt : y ∈ {z : Y | (M : ℝ) < |h z|}
    · rw [Set.indicator_of_mem hlt]
      have h2 : |sgn y - u y| ≤ 2 := by
        have hs : |sgn y| ≤ 1 := by simp only [sgn]; split_ifs <;> norm_num
        exact (abs_sub _ _).trans (by linarith [hu_abs y])
      have hnn : 0 ≤ ((M : ℝ) + 1) * |sgn y - u y| := by positivity
      nlinarith [abs_nonneg (h y)]
    · rw [Set.indicator_of_notMem hlt, mul_zero, add_zero]
      have hlt' : ¬ (M : ℝ) < |h y| := hlt
      have hle : |h y| ≤ (M : ℝ) + 1 := by linarith [le_of_not_gt hlt']
      rw [mul_comm ((M : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have hi_tail : Integrable (({z | (M : ℝ) < |h z|}).indicator (fun z => |h z|)) ν :=
    Integrable.mono' hh.abs
      (hh.abs.aestronglyMeasurable.indicator₀
        (nullMeasurableSet_lt aemeasurable_const hh.abs.aemeasurable))
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        by_cases hlt : z ∈ {w : Y | (M : ℝ) < |h w|}
        · rw [Set.indicator_of_mem hlt, abs_of_nonneg (abs_nonneg _)]
        · rw [Set.indicator_of_notMem hlt, abs_zero]; exact abs_nonneg _)
  have hi_su : Integrable (fun y => |sgn y - u y|) ν :=
    ((hsgn_mem.integrable le_rfl).sub
      (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).abs
  have hi_lhs : Integrable (fun y => |(sgn y - u y) * h y|) ν :=
    Integrable.mono' (hh.abs.const_mul 2)
      ((hsgn_meas.sub u.continuous.aestronglyMeasurable).mul hh.aestronglyMeasurable).norm
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
        have hs : |sgn y| ≤ 1 := by simp only [sgn]; split_ifs <;> norm_num
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hu_abs y]))
          (abs_nonneg _))
  calc ∫ y, |h y| ∂ν
      ≤ ∫ y, |(sgn y - u y) * h y| ∂ν := by
        rw [hsplit]; exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _)
    _ ≤ ∫ y, (((M : ℝ) + 1) * |sgn y - u y| +
          2 * ({z | (M : ℝ) < |h z|}).indicator (fun z => |h z|) y) ∂ν :=
        integral_mono hi_lhs ((hi_su.const_mul _).add (hi_tail.const_mul 2)) hpt_le
    _ = ((M : ℝ) + 1) * (∫ y, |sgn y - u y| ∂ν) +
          2 * (∫ z in {z | (M : ℝ) < |h z|}, |h z| ∂ν) := by
        rw [integral_add (hi_su.const_mul _) (hi_tail.const_mul 2),
          integral_const_mul, integral_const_mul,
          integral_indicator₀ (nullMeasurableSet_lt aemeasurable_const hh.abs.aemeasurable)]
    _ ≤ ((M : ℝ) + 1) * δ + 2 * (ε / 4) := by
        have h1 : ((M : ℝ) + 1) * (∫ y, |sgn y - u y| ∂ν) ≤ ((M : ℝ) + 1) * δ :=
          mul_le_mul_of_nonneg_left hu_l1 (by positivity)
        linarith
    _ < ε := by
        have heq : ((M : ℝ) + 1) * δ = ε / 4 := by
          simp only [δ]; field_simp [(by positivity : (0 : ℝ) < (M : ℝ) + 1).ne']
        linarith

/-- Forward direction of `main.2`: any natural Banach-algebra isomorphism `Lp ℝ ⊤ m ≃ₗᵢ[ℝ] Lp ℝ ⊤ μ`
(even without assuming integral preservation) forces `A` to be weak-* dense in `Lp ℝ ⊤ m`. -/
theorem weakStarDense_of_linftyIso {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {μ : Measure (GelfandSpectrum m A)} (hμ : IsInducedGelfandMeasure m A μ)
    (hiso : AreNaturallyIsomorphicLinfty m A μ) : IsWeakStarDense m A := by
  have := hμ.1
  have := hμ.2.1
  let G := CAlg.realGelfand (m := m) hA
  have := G.compactS
  have := G.t2S
  rcases hiso with ⟨Φ, hΦ_one, hΦ_mul, hΦ_A⟩
  have hΨ_mul : ∀ p q : Lp ℝ ⊤ μ, Φ.symm (lpMul μ p q) = lpMul m (Φ.symm p) (Φ.symm q) :=
    fun p q => Φ.injective (Lp.ext_iff.mpr (by
      have hm := hΦ_mul (Φ.symm p) (Φ.symm q) (lpMul m (Φ.symm p) (Φ.symm q))
        (lpMul_ae m _ _)
      rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at hm
      rw [Φ.apply_symm_apply]; filter_upwards [lpMul_ae μ p q, hm] with φ k1 k2; rw [k1, k2]))
  -- Order preservation: 0 ≤ᵐ f ↔ 0 ≤ᵐ Φ f
  have hΦ_nonneg : ∀ f : Lp ℝ ⊤ m, (∀ᵐ x ∂m, 0 ≤ f x) ↔ (∀ᵐ φ ∂μ, 0 ≤ Φ f φ) := fun f => by
    constructor
    · intro hf
      have hrm : MemLp (fun x => Real.sqrt (f x)) ⊤ m :=
        memLp_top_of_bound (Real.continuous_sqrt.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable f)) (Real.sqrt ‖f‖) (by
            filter_upwards [hf, ae_norm_le_lp_top m f] with x k1 k2
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sqrt_le_sqrt ((le_abs_self _).trans (by rwa [← Real.norm_eq_abs])))
      let r := hrm.toLp _
      have hsq : ∀ᵐ x ∂m, f x = r x * r x := by
        filter_upwards [hf, MemLp.coeFn_toLp hrm] with x k1 k2
        rw [k2, Real.mul_self_sqrt k1]
      filter_upwards [hΦ_mul r r f hsq] with φ hφ; rw [hφ]; exact mul_self_nonneg _
    · intro hφ
      have hsm : MemLp (fun φ => Real.sqrt (Φ f φ)) ⊤ μ :=
        memLp_top_of_bound (Real.continuous_sqrt.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (Φ f))) (Real.sqrt ‖Φ f‖) (by
            filter_upwards [hφ, ae_norm_le_lp_top μ (Φ f)] with φ k1 k2
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sqrt_le_sqrt ((le_abs_self _).trans (by rwa [← Real.norm_eq_abs])))
      let s := hsm.toLp _
      have hfeq : Φ f = lpMul μ s s := Lp.ext_iff.mpr (by
        filter_upwards [hφ, lpMul_ae μ s s, MemLp.coeFn_toLp hsm] with φ k1 k2 k3
        rw [k2, k3, Real.mul_self_sqrt k1])
      have hf2 : f = lpMul m (Φ.symm s) (Φ.symm s) := by
        have := congr_arg Φ.symm hfeq
        rwa [Φ.symm_apply_apply, hΨ_mul] at this
      filter_upwards [Lp.ext_iff.mp hf2, lpMul_ae m (Φ.symm s) (Φ.symm s)] with x k1 k2
      rw [k1, k2]; exact mul_self_nonneg _
  have hΨ_nonneg : ∀ p : Lp ℝ ⊤ μ, (∀ᵐ φ ∂μ, 0 ≤ p φ) ↔ (∀ᵐ x ∂m, 0 ≤ Φ.symm p x) := fun p => by
    simpa [Φ.apply_symm_apply] using (hΦ_nonneg (Φ.symm p)).symm
  have hΨ_mono : ∀ p q : Lp ℝ ⊤ μ, (∀ᵐ φ ∂μ, p φ ≤ q φ) → (∀ᵐ x ∂m, Φ.symm p x ≤ Φ.symm q x) :=
    fun p q hpq => by
      have h0 : ∀ᵐ φ ∂μ, 0 ≤ (q - p) φ := by
        filter_upwards [coeFn_sub' _ q p, hpq] with φ k1 k2; rw [k1]; linarith
      have h1 := (hΨ_nonneg (q - p)).mp h0
      rw [map_sub] at h1
      filter_upwards [h1, coeFn_sub' _ (Φ.symm q) (Φ.symm p)] with x k1 k2; rw [k2] at k1; linarith
  have hΨ_one : ∀ᵐ x ∂m, Φ.symm (lpOne μ ℝ) x = 1 := by
    have h1 : Φ (lpOne m ℝ) = lpOne μ ℝ := Lp.ext_iff.mpr (by
      filter_upwards [hΦ_one (lpOne m ℝ) (lpOne_ae m ℝ), lpOne_ae μ ℝ] with φ k1 k2; rw [k1, k2])
    rw [← h1, Φ.symm_apply_apply]
    exact lpOne_ae m ℝ
  -- Pushforward of a nonnegative integrable weight w on X to a finite measure ν_w ≪ μ on S
  have hmk_meas : ∀ (w : X → ℝ), Integrable w m → (∀ x, 0 ≤ w x) →
      ∃ ν : Measure (GelfandSpectrum m A), IsFiniteMeasure ν ∧ ν ≪ μ ∧
        ∀ (F : Set (GelfandSpectrum m A)) (hF : MeasurableSet F),
          ν.real F = ∫ x, Φ.symm (lpInd μ F hF) x * w x ∂m := by
    intro w hw hwnn
    have hint_prod : ∀ p : Lp ℝ ⊤ μ, Integrable (fun x => Φ.symm p x * w x) m := fun p =>
      Integrable.mono' (hw.const_mul ‖Φ.symm p‖)
        ((Lp.aestronglyMeasurable (Φ.symm p)).mul hw.aestronglyMeasurable) (by
          filter_upwards [ae_norm_le_lp_top m (Φ.symm p)] with x hx
          rw [norm_mul, Real.norm_of_nonneg (hwnn x)]
          exact mul_le_mul_of_nonneg_right hx (hwnn x))
    have hind_01 : ∀ (F : Set (GelfandSpectrum m A)) (hF : MeasurableSet F),
        ∀ᵐ x ∂m, 0 ≤ Φ.symm (lpInd μ F hF) x ∧ Φ.symm (lpInd μ F hF) x ≤ 1 := fun F hF => by
      have h0 : ∀ᵐ x ∂m, 0 ≤ Φ.symm (lpInd μ F hF) x := (hΨ_nonneg _).mp (by
        filter_upwards [lpInd_ae μ F hF] with φ hφ
        rw [hφ]; by_cases h : φ ∈ F <;> simp [h])
      have h1 : ∀ᵐ x ∂m, Φ.symm (lpInd μ F hF) x ≤ Φ.symm (lpOne μ ℝ) x := hΨ_mono _ _ (by
        filter_upwards [lpInd_ae μ F hF, lpOne_ae μ ℝ] with φ k1 k2
        rw [k1, k2]; by_cases h : φ ∈ F <;> simp [h])
      filter_upwards [h0, h1, hΨ_one] with x k0 k1 k2; exact ⟨k0, k1.trans_eq k2⟩
    let val : ∀ (F : Set (GelfandSpectrum m A)), MeasurableSet F → ℝ≥0∞ :=
      fun F hF => ENNReal.ofReal (∫ x, Φ.symm (lpInd μ F hF) x * w x ∂m)
    let ν : Measure (GelfandSpectrum m A) := Measure.ofMeasurable val
      (by
        have h0 : lpInd μ ∅ MeasurableSet.empty = 0 := by simp [lpInd]
        simp [val, h0])
      (by
        intro F hFm hFdisj
        let s : ℕ → Lp ℝ ⊤ m := fun N => ∑ n ∈ Finset.range N, Φ.symm (lpInd μ (F n) (hFm n))
        let sB : ℕ → Lp ℝ ⊤ μ := fun N => ∑ n ∈ Finset.range N, lpInd μ (F n) (hFm n)
        have hs_eq : ∀ N, s N = Φ.symm (sB N) := fun N => (map_sum Φ.symm _ _).symm
        have hFU : MeasurableSet (⋃ n, F n) := MeasurableSet.iUnion hFm
        have hsB_ae : ∀ N, ∀ᵐ φ ∂μ,
            sB N φ = (⋃ n ∈ Finset.range N, F n).indicator (fun _ => (1 : ℝ)) φ := by
          intro N; induction N with
          | zero =>
            simp only [sB, Finset.range_zero, Finset.sum_empty]; filter_upwards [coeFn_zero' μ ℝ ⊤] with φ hφ; rw [hφ]; simp
          | succ N ih =>
            have hsuc : sB (N + 1) = sB N + lpInd μ (F N) (hFm N) := Finset.sum_range_succ _ N
            filter_upwards [Lp.ext_iff.mp hsuc, coeFn_add' _ (sB N) (lpInd μ (F N) (hFm N)),
              ih, lpInd_ae μ (F N) (hFm N)] with φ k1 k2 k3 k4
            rw [k1, k2, k3, k4]
            have hdis : Disjoint (⋃ n ∈ Finset.range N, F n) (F N) :=
              Set.disjoint_iUnion₂_left.mpr fun n hn =>
                hFdisj (ne_of_lt (Finset.mem_range.mp hn))
            have hun : (⋃ n ∈ Finset.range (N + 1), F n) =
                (⋃ n ∈ Finset.range N, F n) ∪ F N := by
              ext z; simp [le_iff_lt_or_eq, or_comm]
            rw [hun, Set.indicator_union_of_disjoint hdis]
        have hs_mono : ∀ N, ∀ᵐ x ∂m, s N x ≤ s (N + 1) x := fun N => by
          rw [hs_eq N, hs_eq (N + 1)]
          refine hΨ_mono _ _ ?_
          filter_upwards [hsB_ae N, hsB_ae (N + 1)] with φ k1 k2
          rw [k1, k2]
          refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le_one) φ
          intro z hz; simp only [mem_iUnion, Finset.mem_range] at hz ⊢
          rcases hz with ⟨n, hn, hzn⟩; exact ⟨n, Nat.lt_succ_of_lt hn, hzn⟩
        have hs_le : ∀ N, ∀ᵐ x ∂m, s N x ≤ Φ.symm (lpInd μ (⋃ n, F n) hFU) x := fun N => by
          rw [hs_eq N]; refine hΨ_mono _ _ ?_
          filter_upwards [hsB_ae N, lpInd_ae μ (⋃ n, F n) hFU] with φ k1 k2
          rw [k1, k2]
          refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le_one) φ
          intro z hz; simp only [mem_iUnion] at hz ⊢
          rcases hz with ⟨n, _, hzn⟩; exact ⟨n, hzn⟩
        have hs0 : ∀ N, ∀ᵐ x ∂m, 0 ≤ s N x := fun N => by
          rw [hs_eq N]; refine (hΨ_nonneg _).mp ?_
          filter_upwards [hsB_ae N] with φ k1
          rw [k1]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) φ
        -- Pointwise sup q_fn := fun x => ⨆ N, max 0 (min 1 (s N x))
        let qfn : X → ℝ := fun x => ⨆ N : ℕ, max 0 (min 1 (s N x))
        have hq_mem : MemLp qfn ⊤ m := by
          have hqm : AEStronglyMeasurable qfn m :=
            (Measurable.iSup fun N => measurable_const.max
              (measurable_const.min
                (Lp.aestronglyMeasurable (s N)).stronglyMeasurable_mk.measurable)).aestronglyMeasurable.congr
              (by
                filter_upwards [ae_all_iff.mpr fun N => (Lp.aestronglyMeasurable (s N)).ae_eq_mk]
                  with x hx
                dsimp only [qfn]; exact iSup_congr fun N => by rw [hx N])
          exact memLp_top_of_bound hqm 1 (Eventually.of_forall fun x => by
            have h0 : 0 ≤ qfn x := le_ciSup_of_le
              ⟨1, by rintro _ ⟨N, rfl⟩; exact max_le zero_le_one (min_le_left _ _)⟩ 0
              (le_max_left _ _)
            have h1 : qfn x ≤ 1 := ciSup_le fun N => max_le zero_le_one (min_le_left _ _)
            rw [Real.norm_of_nonneg h0]; exact h1)
        let q : Lp ℝ ⊤ m := hq_mem.toLp qfn
        have hsq : ∀ N, ∀ᵐ x ∂m, s N x ≤ q x := fun N => by
          filter_upwards [MemLp.coeFn_toLp hq_mem, hs0 N, hs_le N, hind_01 _ hFU]
            with x k1 k2 k3 k4
          rw [k1]
          have hcl : max (0 : ℝ) (min 1 (s N x)) = s N x := by
            rw [min_eq_right (k3.trans k4.2), max_eq_right k2]
          exact hcl ▸ le_ciSup (f := fun K => max (0 : ℝ) (min 1 (s K x)))
            ⟨1, by rintro _ ⟨K, rfl⟩; exact max_le zero_le_one (min_le_left _ _)⟩ N
        have hqe : ∀ᵐ x ∂m, q x ≤ Φ.symm (lpInd μ (⋃ n, F n) hFU) x := by
          filter_upwards [MemLp.coeFn_toLp hq_mem, ae_all_iff.mpr hs_le,
            hind_01 _ hFU] with x k1 k2 k3
          rw [k1]
          exact ciSup_le fun N => max_le k3.1 ((min_le_right _ _).trans (k2 N))
        have hΦq_eq : Φ q = lpInd μ (⋃ n, F n) hFU := Lp.ext_iff.mpr (by
          have hge : ∀ N, ∀ᵐ φ ∂μ, sB N φ ≤ Φ q φ := fun N => by
            have h := hsq N
            rw [hs_eq N] at h
            have h2 : ∀ᵐ x ∂m, 0 ≤ (q - Φ.symm (sB N)) x := by
              filter_upwards [h, coeFn_sub' _ q (Φ.symm (sB N))] with x a1 a2
              rw [a2]; linarith
            have h3 := (hΦ_nonneg _).mp h2
            rw [map_sub, Φ.apply_symm_apply] at h3
            filter_upwards [h3, coeFn_sub' _ (Φ q) (sB N)] with φ a1 a2
            rw [a2] at a1; linarith
          have hle : ∀ᵐ φ ∂μ, Φ q φ ≤ lpInd μ (⋃ n, F n) hFU φ := by
            have h2 : ∀ᵐ x ∂m, 0 ≤ (Φ.symm (lpInd μ (⋃ n, F n) hFU) - q) x := by
              filter_upwards [hqe, coeFn_sub' _ (Φ.symm (lpInd μ (⋃ n, F n) hFU)) q]
                with x a1 a2; rw [a2]; linarith
            have h3 := (hΦ_nonneg _).mp h2
            rw [map_sub, Φ.apply_symm_apply] at h3
            filter_upwards [h3, coeFn_sub' _ (lpInd μ (⋃ n, F n) hFU) (Φ q)] with φ a1 a2
            rw [a2] at a1; linarith
          filter_upwards [ae_all_iff.mpr hge, ae_all_iff.mpr hsB_ae, hle,
            lpInd_ae μ (⋃ n, F n) hFU] with φ k1 k2 k3 k4
          refine le_antisymm k3 ?_
          rw [k4]
          by_cases hmem : φ ∈ ⋃ n, F n
          · rcases mem_iUnion.mp hmem with ⟨n, hφn⟩
            have := (k2 (n + 1)).symm.trans_le (k1 (n + 1))
            have hmem' : φ ∈ ⋃ k ∈ Finset.range (n + 1), F k :=
              mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hφn⟩
            rw [Set.indicator_of_mem hmem]; rwa [Set.indicator_of_mem hmem'] at this
          · simpa [indicator_of_notMem hmem] using (k2 0).symm.trans_le (k1 0))
        have hq_eq : q = Φ.symm (lpInd μ (⋃ n, F n) hFU) :=
          Φ.injective (by rw [hΦq_eq, Φ.apply_symm_apply])
        -- Tendsto (∫ s N * w) atTop (𝓝 (∫ q * w)) via DCT
        have htend : Tendsto (fun N => ∫ x, s N x * w x ∂m) atTop
            (𝓝 (∫ x, q x * w x ∂m)) := by
          refine tendsto_integral_of_dominated_convergence w
            (fun N => (Lp.aestronglyMeasurable (s N)).mul hw.aestronglyMeasurable) hw
            (fun N => by
              filter_upwards [hs0 N, hs_le N, hind_01 _ hFU] with x k1 k2 k3
              rw [Real.norm_of_nonneg (mul_nonneg k1 (hwnn x))]
              exact (mul_le_mul_of_nonneg_right (k2.trans k3.2) (hwnn x)).trans_eq (one_mul _))
            ?_
          filter_upwards [MemLp.coeFn_toLp hq_mem, ae_all_iff.mpr hs0,
            ae_all_iff.mpr hs_mono, ae_all_iff.mpr hs_le, hind_01 _ hFU]
            with x k1 k2 k3 k4 k5
          have hmono : Monotone (fun N => s N x) := monotone_nat_of_le_succ k3
          have hcl : ∀ N, max 0 (min 1 (s N x)) = s N x := fun N => by
            rw [min_eq_right ((k4 N).trans k5.2), max_eq_right (k2 N)]
          have hsup : Tendsto (fun N => s N x) atTop (𝓝 (q x)) := by
            rw [k1]; simp only [qfn, hcl]
            exact tendsto_atTop_ciSup hmono ⟨1, by rintro _ ⟨N, rfl⟩; exact (k4 N).trans k5.2⟩
          exact hsup.mul tendsto_const_nhds
        have hsum_int : ∀ N, ∫ x, s N x * w x ∂m =
            ∑ n ∈ Finset.range N, ∫ x, Φ.symm (lpInd μ (F n) (hFm n)) x * w x ∂m := by
          intro N; induction N with
          | zero =>
            have h0 : ∀ᵐ x ∂m, s 0 x * w x = 0 := by
              filter_upwards [coeFn_zero' m ℝ ⊤] with x hx; simp [s]
            simp [integral_congr_ae h0]
          | succ N ih =>
            have hsuc : s (N + 1) = s N + Φ.symm (lpInd μ (F N) (hFm N)) :=
              Finset.sum_range_succ _ N
            have hae : ∀ᵐ x ∂m, s (N + 1) x * w x =
                s N x * w x + Φ.symm (lpInd μ (F N) (hFm N)) x * w x := by
              filter_upwards [coeFn_add' _ (s N) (Φ.symm (lpInd μ (F N) (hFm N)))] with x hx
              rw [hsuc, hx, add_mul]
            rw [integral_congr_ae hae, integral_add (by rw [hs_eq]; exact hint_prod _)
              (hint_prod _), ih, Finset.sum_range_succ]
        have hterm_nn : ∀ n, 0 ≤ ∫ x, Φ.symm (lpInd μ (F n) (hFm n)) x * w x ∂m := fun n =>
          integral_nonneg_of_ae (by
            filter_upwards [hind_01 _ (hFm n)] with x hx; exact mul_nonneg hx.1 (hwnn x))
        have hhas : HasSum (fun n => ∫ x, Φ.symm (lpInd μ (F n) (hFm n)) x * w x ∂m)
            (∫ x, Φ.symm (lpInd μ (⋃ n, F n) hFU) x * w x ∂m) := by
          rw [hasSum_iff_tendsto_nat_of_nonneg hterm_nn]
          simp_rw [← hsum_int, ← hq_eq]
          exact htend
        dsimp only [val]
        rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hterm_nn hhas.summable])
    have hν_apply : ∀ F (hF : MeasurableSet F),
        ν F = ENNReal.ofReal (∫ x, Φ.symm (lpInd μ F hF) x * w x ∂m) :=
      Measure.ofMeasurable_apply
    have hfin : IsFiniteMeasure ν := ⟨by
      rw [hν_apply Set.univ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
    have hac : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun F hF hμ0 => by
      rw [hν_apply F hF]
      have h0 : lpInd μ F hF = 0 := Lp.ext_iff.mpr (by
        filter_upwards [lpInd_ae μ F hF, coeFn_zero' μ ℝ ⊤,
          (ae_iff.mpr (by simpa using hμ0) : ∀ᵐ φ ∂μ, φ ∉ F)] with φ k1 k2 k3
        rw [k1, k2, indicator_of_notMem k3])
      have hae : ∀ᵐ x ∂m, Φ.symm (lpInd μ F hF) x * w x = 0 := by
        rw [h0, map_zero]
        filter_upwards [coeFn_zero' m ℝ ⊤] with x hx; rw [hx, zero_mul]
      simp [integral_congr_ae hae]
    refine ⟨ν, hfin, hac, fun F hF => ?_⟩
    rw [Measure.real, hν_apply F hF, ENNReal.toReal_ofReal]
    exact integral_nonneg_of_ae (by
      filter_upwards [hind_01 F hF] with x hx; exact mul_nonneg hx.1 (hwnn x))
  -- Now prove IsWeakStarDense m A
  intro g hg
  let wp : X → ℝ := fun x => max (g x) 0
  let wm : X → ℝ := fun x => max (-g x) 0
  have hgi : Integrable g m := L1.integrable_coeFn g
  have hwp : Integrable wp m := hgi.pos_part
  have hwm : Integrable wm m := hgi.neg.pos_part
  obtain ⟨νp, hfinp, hacp, hνp⟩ := hmk_meas wp hwp (fun _ => le_max_right _ _)
  obtain ⟨νm, hfinm, hacm, hνm⟩ := hmk_meas wm hwm (fun _ => le_max_right _ _)
  have := hfinp; have := hfinm
  let hp : GelfandSpectrum m A → ℝ := fun φ => (νp.rnDeriv μ φ).toReal
  let hm : GelfandSpectrum m A → ℝ := fun φ => (νm.rnDeriv μ φ).toReal
  have hhpi : Integrable hp μ := Measure.integrable_toReal_rnDeriv
  have hhmi : Integrable hm μ := Measure.integrable_toReal_rnDeriv
  let h : GelfandSpectrum m A → ℝ := fun φ => hp φ - hm φ
  have hhi : Integrable h μ := hhpi.sub hhmi
  have hset_id : ∀ (F : Set (GelfandSpectrum m A)) (hF : MeasurableSet F),
      ∫ φ in F, h φ ∂μ = ∫ x, Φ.symm (lpInd μ F hF) x * g x ∂m := fun F hF => by
    have h1 : ∫ φ in F, hp φ ∂μ = νp.real F :=
      Measure.setIntegral_toReal_rnDeriv hacp F
    have h2 : ∫ φ in F, hm φ ∂μ = νm.real F :=
      Measure.setIntegral_toReal_rnDeriv hacm F
    rw [show (∫ φ in F, h φ ∂μ) = (∫ φ in F, hp φ ∂μ) - (∫ φ in F, hm φ ∂μ) from
      integral_sub hhpi.integrableOn hhmi.integrableOn, h1, h2, hνp F hF, hνm F hF]
    have hip : Integrable (fun x => Φ.symm (lpInd μ F hF) x * wp x) m :=
      Integrable.mono' (hwp.const_mul ‖Φ.symm (lpInd μ F hF)‖)
        ((Lp.aestronglyMeasurable _).mul hwp.aestronglyMeasurable) (by
          filter_upwards [ae_norm_le_lp_top m (Φ.symm (lpInd μ F hF))] with x hx
          rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
          exact mul_le_mul_of_nonneg_right hx (le_max_right _ _))
    have him : Integrable (fun x => Φ.symm (lpInd μ F hF) x * wm x) m :=
      Integrable.mono' (hwm.const_mul ‖Φ.symm (lpInd μ F hF)‖)
        ((Lp.aestronglyMeasurable _).mul hwm.aestronglyMeasurable) (by
          filter_upwards [ae_norm_le_lp_top m (Φ.symm (lpInd μ F hF))] with x hx
          rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
          exact mul_le_mul_of_nonneg_right hx (le_max_right _ _))
    rw [← integral_sub hip him]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self (g x)]
  -- Extend from indicators to all p : Lp ℝ ⊤ μ via uniform step approximation
  have hall_id : ∀ p : Lp ℝ ⊤ μ, ∫ φ, p φ * h φ ∂μ = ∫ x, Φ.symm p x * g x ∂m := fun p => by
    refine eq_of_abs_sub_nonpos (le_of_forall_pos_lt_add fun ε hε => ?_)
    rw [zero_add]
    set M := ‖p‖ + 1
    have hM : 0 < M := by positivity
    set C := (∫ φ, |h φ| ∂μ) + (∫ x, |g x| ∂m) + 1
    have hC : 0 < C :=
      add_pos_of_nonneg_of_pos (add_nonneg (integral_nonneg fun _ => abs_nonneg _)
        (integral_nonneg fun _ => abs_nonneg _)) zero_lt_one
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M * C / ε)
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 => by
      simp [h0] at hN; linarith [div_pos (mul_pos (mul_pos two_pos hM) hC) hε]
    set step : ℝ := 2 * M / (N : ℝ)
    have hstep_pos : 0 < step := div_pos (mul_pos two_pos hM) (Nat.cast_pos.mpr hNpos)
    have hstep_lt : step * C < ε := by
      have h1 : 2 * M * C / ε < (N : ℝ) := hN
      have h2 : 2 * M * C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      have h3 : step * C = 2 * M * C / (N : ℝ) := by simp only [step]; ring
      rw [h3, div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]; linarith
    let pm := (Lp.aestronglyMeasurable p).mk p
    have hpm_ae : p =ᵐ[μ] pm := (Lp.aestronglyMeasurable p).ae_eq_mk
    have hpm_meas : Measurable pm := (Lp.aestronglyMeasurable p).stronglyMeasurable_mk.measurable
    let F : ℕ → Set (GelfandSpectrum m A) := fun k =>
      {φ | -M + (k : ℝ) * step ≤ pm φ ∧ pm φ < -M + ((k : ℝ) + 1) * step}
    have hFm : ∀ k, MeasurableSet (F k) := fun k =>
      (measurableSet_le measurable_const hpm_meas).inter
        (measurableSet_lt hpm_meas measurable_const)
    let c : ℕ → ℝ := fun k => -M + (k : ℝ) * step
    let q : Lp ℝ ⊤ μ := ∑ k ∈ Finset.range N, c k • lpInd μ (F k) (hFm k)
    have hq_id : ∫ φ, q φ * h φ ∂μ = ∫ x, Φ.symm q x * g x ∂m := by
      have hsum : ∀ K, ∫ φ, (∑ k ∈ Finset.range K, c k • lpInd μ (F k) (hFm k)) φ * h φ ∂μ =
          ∫ x, Φ.symm (∑ k ∈ Finset.range K, c k • lpInd μ (F k) (hFm k)) x * g x ∂m := by
        intro K; induction K with
        | zero =>
          have h1 : ∀ᵐ φ ∂μ, (0 : Lp ℝ ⊤ μ) φ * h φ = 0 := by
            filter_upwards [coeFn_zero' μ ℝ ⊤] with φ hφ; rw [hφ, zero_mul]
          have h2 : ∀ᵐ x ∂m, Φ.symm 0 x * g x = 0 := by
            rw [map_zero]; filter_upwards [coeFn_zero' m ℝ ⊤] with x hx; rw [hx, zero_mul]
          simp only [Finset.range_zero, Finset.sum_empty]; rw [integral_congr_ae h1, integral_congr_ae h2, integral_zero, integral_zero]
        | succ K ih =>
          set sK : Lp ℝ ⊤ μ := ∑ k ∈ Finset.range K, c k • lpInd μ (F k) (hFm k)
          set tK : Lp ℝ ⊤ μ := c K • lpInd μ (F K) (hFm K)
          rw [Finset.sum_range_succ]
          have hintL : ∀ r : Lp ℝ ⊤ μ, Integrable (fun φ => r φ * h φ) μ := fun r =>
            Integrable.mono' (hhi.abs.const_mul ‖r‖)
              ((Lp.aestronglyMeasurable r).mul hhi.aestronglyMeasurable) (by
                filter_upwards [ae_norm_le_lp_top μ r] with φ hφ
                rw [norm_mul, Real.norm_eq_abs (h φ)]
                exact mul_le_mul_of_nonneg_right hφ (abs_nonneg _))
          have hintR : ∀ r : Lp ℝ ⊤ μ, Integrable (fun x => Φ.symm r x * g x) m := fun r =>
            Integrable.mono' (hgi.abs.const_mul ‖Φ.symm r‖)
              ((Lp.aestronglyMeasurable _).mul hgi.aestronglyMeasurable) (by
                filter_upwards [ae_norm_le_lp_top m (Φ.symm r)] with x hx
                rw [norm_mul, Real.norm_eq_abs (g x)]
                exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
          have haeL : ∀ᵐ φ ∂μ, (sK + tK) φ * h φ = sK φ * h φ + tK φ * h φ := by
            filter_upwards [coeFn_add' _ sK tK] with φ hφ; rw [hφ, add_mul]
          have haeR : ∀ᵐ x ∂m, Φ.symm (sK + tK) x * g x =
              Φ.symm sK x * g x + Φ.symm tK x * g x := by
            rw [map_add]
            filter_upwards [coeFn_add' _ (Φ.symm sK) (Φ.symm tK)] with x hx; rw [hx, add_mul]
          have htK : ∫ φ, tK φ * h φ ∂μ = ∫ x, Φ.symm tK x * g x ∂m := by
            have h1 : ∫ φ, tK φ * h φ ∂μ = c K * ∫ φ in F K, h φ ∂μ := by
              rw [← integral_indicator (hFm K), ← integral_const_mul]
              refine integral_congr_ae ?_
              filter_upwards [coeFn_smul' _ (c K) (lpInd μ (F K) (hFm K)),
                lpInd_ae μ (F K) (hFm K)] with φ a1 a2
              simp only [tK, a1, a2, smul_eq_mul]
              by_cases hm : φ ∈ F K <;> simp [hm]
            have h2 : ∫ x, Φ.symm tK x * g x ∂m =
                c K * ∫ x, Φ.symm (lpInd μ (F K) (hFm K)) x * g x ∂m := by
              simp only [tK, map_smul]
              rw [← integral_const_mul]
              refine integral_congr_ae ?_
              filter_upwards [coeFn_smul' _ (c K) (Φ.symm (lpInd μ (F K) (hFm K)))] with x hx
              simp [hx, mul_assoc]
            rw [h1, h2, hset_id (F K) (hFm K)]
          rw [integral_congr_ae haeL, integral_add (hintL sK) (hintL tK), ih, htK,
            integral_congr_ae haeR, integral_add (hintR sK) (hintR tK)]
      exact hsum N
    have hpq_norm : ‖p - q‖ ≤ step := by
      have hq_ae : ∀ᵐ φ ∂μ, q φ =
          ∑ k ∈ Finset.range N, c k * (F k).indicator (fun _ => (1 : ℝ)) φ := by
        have : ∀ K, ∀ᵐ φ ∂μ, (∑ k ∈ Finset.range K, c k • lpInd μ (F k) (hFm k)) φ =
            ∑ k ∈ Finset.range K, c k * (F k).indicator (fun _ => (1 : ℝ)) φ := by
          intro K; induction K with
          | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact coeFn_zero' μ ℝ ⊤
          | succ K ih =>
            rw [Finset.sum_range_succ]
            filter_upwards [coeFn_add' _ (∑ k ∈ Finset.range K, c k • lpInd μ (F k) (hFm k))
              (c K • lpInd μ (F K) (hFm K)), ih,
              coeFn_smul' _ (c K) (lpInd μ (F K) (hFm K)), lpInd_ae μ (F K) (hFm K)]
              with φ a1 a2 a3 a4
            rw [a1, a2, a3, a4, smul_eq_mul, Finset.sum_range_succ]
        exact this N
      refine lp_top_norm_le_of_ae μ hstep_pos.le ?_
      filter_upwards [coeFn_sub' _ p q, hpm_ae, ae_norm_le_lp_top μ p, hq_ae]
        with φ k1 k2 k3 k4
      rw [k1, k2, k4, Real.norm_eq_abs]
      rw [k2, Real.norm_eq_abs] at k3
      have hltM : -M ≤ pm φ ∧ pm φ < M := by
        have := abs_le.mp k3; constructor <;> linarith [show M = ‖p‖ + 1 from rfl]
      set k0 : ℕ := Nat.floor ((pm φ + M) / step)
      have hdiv_nn : 0 ≤ (pm φ + M) / step := div_nonneg (by linarith) hstep_pos.le
      have hk0_lt : k0 < N := by
        rw [Nat.floor_lt hdiv_nn, div_lt_iff₀ hstep_pos]
        have : (N : ℝ) * step = 2 * M := mul_div_cancel₀ _ (Nat.cast_pos.mpr hNpos).ne'
        linarith
      have hmem0 : φ ∈ F k0 := by
        have hfl1 := Nat.floor_le hdiv_nn
        have hfl2 := Nat.lt_floor_add_one ((pm φ + M) / step)
        rw [le_div_iff₀ hstep_pos] at hfl1
        rw [div_lt_iff₀ hstep_pos] at hfl2
        exact ⟨by linarith, by linarith⟩
      have hdisj : ∀ k, k ≠ k0 → φ ∉ F k := fun k hne hk => by
        rcases lt_trichotomy k k0 with hlt | heq | hgt
        · have : ((k : ℝ) + 1) ≤ (k0 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have := mul_le_mul_of_nonneg_right this hstep_pos.le
          linarith [hk.2, hmem0.1]
        · exact hne heq
        · have : ((k0 : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          have := mul_le_mul_of_nonneg_right this hstep_pos.le
          linarith [hmem0.2, hk.1]
      have hsum_val : (∑ k ∈ Finset.range N, c k * (F k).indicator (fun _ => (1 : ℝ)) φ) =
          c k0 := by
        rw [Finset.sum_eq_single k0
          (fun k _ hne => by simp [indicator_of_notMem (hdisj k hne)])
          (fun hnot => absurd (Finset.mem_range.mpr hk0_lt) hnot)]
        simp [indicator_of_mem hmem0]
      rw [hsum_val]
      exact abs_le.mpr ⟨by linarith [hmem0.1, hmem0.2], by linarith [hmem0.1, hmem0.2]⟩
    have hdL : |(∫ φ, p φ * h φ ∂μ) - (∫ φ, q φ * h φ ∂μ)| ≤ step * ∫ φ, |h φ| ∂μ := by
      have hint : ∀ r : Lp ℝ ⊤ μ, Integrable (fun φ => r φ * h φ) μ := fun r =>
        Integrable.mono' (hhi.abs.const_mul ‖r‖)
          ((Lp.aestronglyMeasurable r).mul hhi.aestronglyMeasurable) (by
            filter_upwards [ae_norm_le_lp_top μ r] with φ hφ
            rw [norm_mul, Real.norm_eq_abs (h φ)]
            exact mul_le_mul_of_nonneg_right hφ (abs_nonneg _))
      rw [← integral_sub (hint p) (hint q)]
      have hae : ∀ᵐ φ ∂μ, p φ * h φ - q φ * h φ = (p - q) φ * h φ := by
        filter_upwards [coeFn_sub' _ p q] with φ hφ; rw [hφ, sub_mul]
      rw [integral_congr_ae hae]
      calc |∫ φ, (p - q) φ * h φ ∂μ|
          ≤ ∫ φ, ‖(p - q) φ * h φ‖ ∂μ := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ φ, step * |h φ| ∂μ := integral_mono_ae (hint (p - q)).norm
            (hhi.abs.const_mul step) (by
              filter_upwards [ae_norm_le_lp_top μ (p - q)] with φ hφ
              rw [norm_mul, Real.norm_eq_abs (h φ)]
              exact mul_le_mul_of_nonneg_right (hφ.trans hpq_norm) (abs_nonneg _))
        _ = step * ∫ φ, |h φ| ∂μ := integral_const_mul _ _
    have hdR : |(∫ x, Φ.symm p x * g x ∂m) - (∫ x, Φ.symm q x * g x ∂m)| ≤
        step * ∫ x, |g x| ∂m := by
      have hint : ∀ r : Lp ℝ ⊤ μ, Integrable (fun x => Φ.symm r x * g x) m := fun r =>
        Integrable.mono' (hgi.abs.const_mul ‖Φ.symm r‖)
          ((Lp.aestronglyMeasurable _).mul hgi.aestronglyMeasurable) (by
            filter_upwards [ae_norm_le_lp_top m (Φ.symm r)] with x hx
            rw [norm_mul, Real.norm_eq_abs (g x)]
            exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
      rw [← integral_sub (hint p) (hint q)]
      have hae : ∀ᵐ x ∂m, Φ.symm p x * g x - Φ.symm q x * g x = Φ.symm (p - q) x * g x := by
        rw [map_sub]
        filter_upwards [coeFn_sub' _ (Φ.symm p) (Φ.symm q)] with x hx; rw [hx, sub_mul]
      rw [integral_congr_ae hae]
      calc |∫ x, Φ.symm (p - q) x * g x ∂m|
          ≤ ∫ x, ‖Φ.symm (p - q) x * g x‖ ∂m := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ x, step * |g x| ∂m := integral_mono_ae (hint (p - q)).norm
            (hgi.abs.const_mul step) (by
              filter_upwards [ae_norm_le_lp_top m (Φ.symm (p - q))] with x hx
              rw [norm_mul, Real.norm_eq_abs (g x)]
              exact mul_le_mul_of_nonneg_right
                (hx.trans ((Φ.symm.norm_map (p - q)).trans_le hpq_norm)) (abs_nonneg _))
        _ = step * ∫ x, |g x| ∂m := integral_const_mul _ _
    have htri : |(∫ φ, p φ * h φ ∂μ) - (∫ x, Φ.symm p x * g x ∂m)| ≤
        step * ((∫ φ, |h φ| ∂μ) + (∫ x, |g x| ∂m)) := by
      rw [hq_id] at hdL
      have h1 := abs_le.mp hdL; have h2 := abs_le.mp hdR
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlt : step * ((∫ φ, |h φ| ∂μ) + (∫ x, |g x| ∂m)) < step * C :=
      mul_lt_mul_of_pos_left (by simp [C]) hstep_pos
    linarith
  -- Deduce h =ᵐ[μ] 0 from orthogonality to all u : C(S, ℝ)
  have hh0 : h =ᵐ[μ] 0 := by
    refine ae_zero_of_forall_continuous_integral_zero μ hhi fun u => ?_
    let a := G.invFun u
    let fa : complexify m A := ⟨lpOfReal m a.1, lpOfReal_mem_complexify m hA a.2⟩
    have hΦa : ∀ᵐ φ ∂μ, Φ a.1 φ = u φ := by
      filter_upwards [hΦ_A a.1 a.2 fa (lpOfReal_ae m a.1)] with φ hφ
      have hev := G.eval_eq a fa (lpOfReal_ae m a.1) φ
      rw [G.right_inv] at hev
      exact Complex.ofReal_injective (hφ.trans hev.symm)
    have hlhs : ∫ φ, u φ * h φ ∂μ = ∫ φ, Φ a.1 φ * h φ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hΦa] with φ hφ; rw [hφ]
    rw [hlhs, hall_id (Φ a.1), Φ.symm_apply_apply]
    exact hg a.1 a.2
  -- Hence ∫ x, f x * g x ∂m = 0 for all f : Lp ℝ ⊤ m, in particular all indicators
  have hg_ae0 : ∀ᵐ x ∂m, |g x| ≤ 0 := by
    refine ae_abs_le_of_forall_setIntegral_le m hgi fun E hE => ?_
    have h1 : ∫ x in E, g x ∂m = ∫ x, lpInd m E hE x * g x ∂m := by
      rw [← integral_indicator hE]
      refine integral_congr_ae ?_
      filter_upwards [lpInd_ae m E hE] with x hx
      by_cases hm : x ∈ E <;> simp [hx, hm]
    have h2 := hall_id (Φ (lpInd m E hE))
    rw [Φ.symm_apply_apply] at h2
    have h3 : ∫ φ, Φ (lpInd m E hE) φ * h φ ∂μ = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hh0] with φ hφ; simp [hφ]
    rw [h1, ← h2, h3, abs_zero, zero_mul]
  rw [Lp.ext_iff]
  filter_upwards [hg_ae0, coeFn_zero' m ℝ 1] with x h1 h2
  rw [h2]; exact abs_nonpos_iff.mp h1

/-- Complete characterization of `AreNaturallyIsomorphicLinfty` (`main.2`). -/
theorem linftyIso_iff_weakStarDense {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {μ : Measure (GelfandSpectrum m A)} (hμ : IsInducedGelfandMeasure m A μ) :
    AreNaturallyIsomorphicLinfty m A μ ↔ IsWeakStarDense m A :=
  ⟨weakStarDense_of_linftyIso m hA hμ, fun hwd => by
    rcases linftyIso_of_weakStarDense m hA hμ hwd with ⟨Φ, h1, h2, h3, _⟩
    exact ⟨Φ, h1, h2, h3⟩⟩

/-- Continuous point separation on a compact space with regular Borel probability measure implies
weak-* density (hence `AreNaturallyIsomorphicLinfty`, proving `main.5`). -/
theorem weakStarDense_of_separatesPointsContinuously {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] [ν.Regular] {A : Set (Lp ℝ ⊤ ν)}
    (hA : IsClosedRealSubalgebra ν A) (hsep : SeparatesPointsContinuously ν A) :
    IsWeakStarDense ν A := by
  let toTop : C(Y, ℝ) →L[ℝ] Lp ℝ ⊤ ν := ContinuousMap.toLp ⊤ ν ℝ
  let B : Subalgebra ℝ C(Y, ℝ) :=
    { carrier := {f : C(Y, ℝ) | toTop f ∈ A}
      mul_mem' := fun {f g} hf hg => by
        refine mem_A_of_ae_eq ν (lpMul_mem_A ν hA hf hg) ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (μ := ν) (𝕜 := ℝ) (f * g), lpMul_ae ν (toTop f) (toTop g),
          ContinuousMap.coeFn_toLp (p := ⊤) (μ := ν) (𝕜 := ℝ) f, ContinuousMap.coeFn_toLp (p := ⊤) (μ := ν) (𝕜 := ℝ) g]
          with z k1 k2 k3 k4
        dsimp only [toTop] at k2 ⊢; rw [k1, k2, k3, k4]; rfl
      one_mem' := by
        refine mem_A_of_ae_eq ν (lpOne_mem_A ν hA) ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (μ := ν) (𝕜 := ℝ) (1 : C(Y, ℝ)), lpOne_ae ν ℝ] with z k1 k2
        dsimp only [toTop]; rw [k1, k2]; rfl
      add_mem' := fun {f g} hf hg => by
        change toTop (f + g) ∈ A; rw [map_add]; exact hA.2.2.1 _ hf _ hg
      zero_mem' := by
        change toTop 0 ∈ A; rw [map_zero]; exact zero_mem_A ν hA
      algebraMap_mem' := fun c => by
        have h1 : toTop (algebraMap ℝ C(Y, ℝ) c) = c • lpOne ν ℝ := Lp.ext_iff.mpr (by
          filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (μ := ν) (𝕜 := ℝ) (algebraMap ℝ C(Y, ℝ) c),
            coeFn_smul' _ c (lpOne ν ℝ), lpOne_ae ν ℝ] with z k1 k2 k3
          dsimp only [toTop]; rw [k1, k2, k3, smul_eq_mul, mul_one]; rfl)
        change toTop (algebraMap ℝ C(Y, ℝ) c) ∈ A
        rw [h1]; exact hA.2.2.2.1 c _ (lpOne_mem_A ν hA) }
  have hB_closed : IsClosed (B : Set C(Y, ℝ)) := hA.1.preimage toTop.continuous
  have hB_sep : B.SeparatesPoints := by
    intro x y hxy
    obtain ⟨f, ⟨a, haA, haf⟩, hfxy⟩ := hsep x y hxy
    have hfB : f ∈ B := mem_A_of_ae_eq ν haA (by
      filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (μ := ν) (𝕜 := ℝ) f, haf] with z k1 k2
      rw [k1, k2])
    exact ⟨f, ⟨f, hfB, rfl⟩, hfxy⟩
  have hB_top : B = ⊤ := by
    have hcl := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints B hB_sep
    have heq : (B.topologicalClosure : Set C(Y, ℝ)) = (B : Set C(Y, ℝ)) := hB_closed.closure_eq
    exact SetLike.ext' (by rw [← heq, hcl])
  intro g hg
  have horth : ∀ f : C(Y, ℝ), ∫ z, f z * g z ∂ν = 0 := fun f => by
    have hfA : toTop f ∈ A := by
      change f ∈ B; rw [hB_top]; trivial
    rw [← hg (toTop f) hfA]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (μ := ν) (𝕜 := ℝ) f] with z hz; dsimp only [toTop]; rw [hz]
  have hae := ae_zero_of_forall_continuous_integral_zero ν (L1.integrable_coeFn g) horth
  exact Lp.ext_iff.mpr (by
    filter_upwards [hae, coeFn_zero' ν ℝ 1] with z k1 k2; rw [k2]; exact k1)

end LinftyCharacterization

/-! ### Section 3: Completed measure-space isomorphism ⇒ weak-* dense ∧ locally separable,
and counterexample to continuous point separation (`main.3.mp` & `main.4`) -/

section CompletedForward

open scoped ENNReal

lemma completion_eq_zero_iff {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (s : Set Y) :
    ν.completion s = 0 ↔ ν s = 0 := by
  constructor
  · intro h
    have hnm : NullMeasurableSet s ν := NullMeasurableSet.of_null (by
      rwa [Measure.completion_apply] at h)
    rwa [Measure.completion_apply] at h
  · intro h
    exact Measure.completion_apply ν s ▸ h

lemma completion_apply_eq {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (s : Set Y) :
    ν.completion s = ν s :=
  Measure.completion_apply ν s

lemma setIntegral_completion_eq {Y : Type*} [mY : MeasurableSpace Y] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure Y)
    {s : Set Y} (hs : NullMeasurableSet s ν) (f : Y → E)
    (hf : AEStronglyMeasurable f ν) :
    ∫ y in s, f y ∂ν.completion = ∫ y in s, f y ∂ν := by
  let mC : MeasurableSpace Y := NullMeasurableSpace.instMeasurableSpace (α := Y) (μ := ν)
  have hle : mY ≤ mC := fun _ ht => ht.nullMeasurableSet
  let νC : @Measure Y mC := ν.completion
  have htrim : νC.trim hle = ν := by
    refine @Measure.ext Y mY (νC.trim hle) ν fun t ht => ?_
    rw [trim_measurableSet_eq hle ht]; rfl
  have h1 : ∫ y in s, f y ∂ν.completion = ∫ y, s.indicator f y ∂νC :=
    (integral_indicator (μ := νC) (s := s) (f := f) hs).symm
  have h2 : ∫ y in s, f y ∂ν = ∫ y, s.indicator f y ∂ν :=
    (integral_indicator₀ hs).symm
  have h3 : ∫ y, s.indicator f y ∂νC = ∫ y, s.indicator f y ∂(νC.trim hle) :=
    integral_trim_ae (μ := νC) hle (f := s.indicator f) (by rw [htrim]; exact hf.indicator₀ hs)
  rw [h1, h2, h3, htrim]

/-- Any nonull bijective map `e : X₀ ≃ S₀` preserving null-measurable sets, measure, and `A`-set
integrals transfers functions cleanly and yields `AreNaturallyIsomorphicLinfty` plus a.e.
intertwining `a x = G.toFun a (e x)`. -/
lemma completedIso_unpack {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsProbabilityMeasure m] {A : Set (Lp ℝ ⊤ m)} (hA : IsClosedRealSubalgebra m A)
    {μ : Measure (GelfandSpectrum m A)} (hμ : IsInducedGelfandMeasure m A μ)
    {X₀ : Set X} {S₀ : Set (GelfandSpectrum m A)} (e : X₀ ≃ S₀)
    (hX₀ : m.completion X₀ᶜ = 0) (hS₀ : μ.completion S₀ᶜ = 0)
    (hmeas : ∀ E : Set X₀,
      NullMeasurableSet (Subtype.val '' E) m ↔
        NullMeasurableSet (Subtype.val '' (e '' E)) μ)
    (hmp : ∀ E : Set X₀, NullMeasurableSet (Subtype.val '' E) m →
      m.completion (Subtype.val '' E) = μ.completion (Subtype.val '' (e '' E)))
    (hint : ∀ (f : complexify m A) (E : Set X₀), NullMeasurableSet (Subtype.val '' E) m →
      ∫ x in Subtype.val '' E, f.1 x ∂m.completion =
        ∫ φ in Subtype.val '' (e '' E), φ.1 f ∂μ.completion) :
    AreNaturallyIsomorphicLinfty m A μ ∧
      (∀ (a : Lp ℝ ⊤ m) (ha : a ∈ A),
        ∀ᵐ x ∂m, ∃ hx : x ∈ X₀,
          a x = (CAlg.realGelfand (m := m) hA).toFun ⟨a, ha⟩ (e ⟨x, hx⟩).1) := by
  have := hμ.1
  have := hμ.2.1
  let G := CAlg.realGelfand (m := m) hA
  have := G.compactS
  have := G.t2S
  have hX₀m : m X₀ᶜ = 0 := hX₀
  have hS₀μ : μ S₀ᶜ = 0 := hS₀
  have hX₀_ne : X₀.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hX₀m
  let x₀ : X := hX₀_ne.some
  let φ₀ : GelfandSpectrum m A := (e ⟨x₀, hX₀_ne.some_mem⟩).1
  have hX₀_nm : NullMeasurableSet X₀ m := (NullMeasurableSet.of_null hX₀m).of_compl
  have hS₀_nm : NullMeasurableSet S₀ μ := (NullMeasurableSet.of_null hS₀μ).of_compl
  classical
  let eFun : X → GelfandSpectrum m A := fun x => if hx : x ∈ X₀ then (e ⟨x, hx⟩).1 else φ₀
  let dFun : GelfandSpectrum m A → X := fun φ => if hφ : φ ∈ S₀ then (e.symm ⟨φ, hφ⟩).1 else x₀
  -- Preimage measure preservation for dFun and eFun on null-measurable sets
  have hdFun_pre : ∀ B : Set X, NullMeasurableSet B m →
      NullMeasurableSet (dFun ⁻¹' B) μ ∧ μ (dFun ⁻¹' B) = m B := fun B hB => by
    let E : Set X₀ := {x : X₀ | x.1 ∈ B}
    have himgX : Subtype.val '' E = X₀ ∩ B := by
      ext x; constructor
      · rintro ⟨⟨y, hy⟩, hyB, rfl⟩; exact ⟨hy, hyB⟩
      · rintro ⟨hx, hxB⟩; exact ⟨⟨x, hx⟩, hxB, rfl⟩
    have himgS : Subtype.val '' (e '' E) = S₀ ∩ dFun ⁻¹' B := by
      ext φ; constructor
      · rintro ⟨_, ⟨⟨x, hx⟩, hxB, rfl⟩, rfl⟩
        refine ⟨(e ⟨x, hx⟩).2, ?_⟩
        simp only [mem_preimage, dFun, dif_pos (e ⟨x, hx⟩).2]
        have hsy : e.symm ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2⟩ = ⟨x, hx⟩ := e.symm_apply_apply _
        rw [hsy]; exact hxB
      · rintro ⟨hφ, hφB⟩
        simp only [mem_preimage, dFun, dif_pos hφ] at hφB
        exact ⟨⟨φ, hφ⟩, ⟨e.symm ⟨φ, hφ⟩, hφB, e.apply_symm_apply _⟩, rfl⟩
    have hEX : NullMeasurableSet (Subtype.val '' E) m := himgX ▸ hX₀_nm.inter hB
    have hES : NullMeasurableSet (Subtype.val '' (e '' E)) μ := (hmeas E).mp hEX
    rw [himgS] at hES
    have hrest : NullMeasurableSet (S₀ᶜ ∩ dFun ⁻¹' B) μ :=
      NullMeasurableSet.of_null (measure_mono_null Set.inter_subset_left hS₀μ)
    have hunion : dFun ⁻¹' B = (S₀ ∩ dFun ⁻¹' B) ∪ (S₀ᶜ ∩ dFun ⁻¹' B) := by
      ext φ; by_cases h : φ ∈ S₀ <;> simp [h]
    have hnm : NullMeasurableSet (dFun ⁻¹' B) μ := hunion ▸ hES.union hrest
    have hmeq := hmp E hEX
    change m (Subtype.val '' E) = μ (Subtype.val '' (e '' E)) at hmeq; rw [himgX, himgS] at hmeq
    have hm1 : m (X₀ ∩ B) = m B := measure_congr (by
      filter_upwards [compl_mem_ae_iff.mpr hX₀m] with x hx; exact propext (and_iff_right (of_not_not hx)))
    have hμ1 : μ (S₀ ∩ dFun ⁻¹' B) = μ (dFun ⁻¹' B) := measure_congr (by
      filter_upwards [compl_mem_ae_iff.mpr hS₀μ] with φ hφ; exact propext (and_iff_right (of_not_not hφ)))
    exact ⟨hnm, hμ1.symm.trans (hmeq.symm.trans hm1)⟩
  have heFun_pre : ∀ F : Set (GelfandSpectrum m A), NullMeasurableSet F μ →
      NullMeasurableSet (eFun ⁻¹' F) m ∧ m (eFun ⁻¹' F) = μ F := fun F hF => by
    let E : Set X₀ := {x : X₀ | (e x).1 ∈ F}
    have himgX : Subtype.val '' E = X₀ ∩ eFun ⁻¹' F := by
      ext x; constructor
      · rintro ⟨⟨y, hy⟩, hyF, rfl⟩; exact ⟨hy, by simp only [mem_preimage, eFun, dif_pos hy]; exact hyF⟩
      · rintro ⟨hx, hxF⟩; simp only [mem_preimage, eFun, dif_pos hx] at hxF
        exact ⟨⟨x, hx⟩, hxF, rfl⟩
    have himgS : Subtype.val '' (e '' E) = S₀ ∩ F := by
      ext φ; constructor
      · rintro ⟨_, ⟨x, hxF, rfl⟩, rfl⟩; exact ⟨(e x).2, hxF⟩
      · rintro ⟨hφ, hφF⟩
        exact ⟨⟨φ, hφ⟩, ⟨e.symm ⟨φ, hφ⟩, by change (e (e.symm ⟨φ, hφ⟩)).1 ∈ F; rwa [e.apply_symm_apply],
          e.apply_symm_apply _⟩, rfl⟩
    have hES : NullMeasurableSet (Subtype.val '' (e '' E)) μ := himgS ▸ hS₀_nm.inter hF
    have hEX : NullMeasurableSet (Subtype.val '' E) m := (hmeas E).mpr hES
    have hEX' : NullMeasurableSet (X₀ ∩ eFun ⁻¹' F) m := himgX ▸ hEX
    have hrest : NullMeasurableSet (X₀ᶜ ∩ eFun ⁻¹' F) m :=
      NullMeasurableSet.of_null (measure_mono_null Set.inter_subset_left hX₀m)
    have hunion : eFun ⁻¹' F = (X₀ ∩ eFun ⁻¹' F) ∪ (X₀ᶜ ∩ eFun ⁻¹' F) := by
      ext x; by_cases h : x ∈ X₀ <;> simp [h]
    have hmeq := hmp E hEX
    change m (Subtype.val '' E) = μ (Subtype.val '' (e '' E)) at hmeq; rw [himgX, himgS] at hmeq
    have hm1 : m (X₀ ∩ eFun ⁻¹' F) = m (eFun ⁻¹' F) := measure_congr (by
      filter_upwards [compl_mem_ae_iff.mpr hX₀m] with x hx; exact propext (and_iff_right (of_not_not hx)))
    have hμ1 : μ (S₀ ∩ F) = μ F := measure_congr (by
      filter_upwards [compl_mem_ae_iff.mpr hS₀μ] with φ hφ; exact propext (and_iff_right (of_not_not hφ)))
    exact ⟨hunion ▸ hEX'.union hrest, hm1.symm.trans (hmeq.trans hμ1)⟩
  have hdFun_qmp : ∀ {P : X → Prop}, (∀ᵐ x ∂m, P x) → ∀ᵐ φ ∂μ, P (dFun φ) := fun hP => by
    rw [ae_iff] at hP ⊢
    exact (hdFun_pre _ (NullMeasurableSet.of_null hP)).2.trans hP
  have heFun_qmp : ∀ {Q : GelfandSpectrum m A → Prop}, (∀ᵐ φ ∂μ, Q φ) → ∀ᵐ x ∂m, Q (eFun x) :=
    fun hQ => by
      rw [ae_iff] at hQ ⊢
      exact (heFun_pre _ (NullMeasurableSet.of_null hQ)).2.trans hQ
  have hcomp_d : ∀ f : Lp ℝ ⊤ m, MemLp (fun φ => f (dFun φ)) ⊤ μ := fun f => by
    let fm := (Lp.aestronglyMeasurable f).mk f
    have hfm_meas : Measurable fm := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    have hfm_ae : f =ᵐ[m] fm := (Lp.aestronglyMeasurable f).ae_eq_mk
    have haem : AEMeasurable (fun φ => fm (dFun φ)) μ :=
      NullMeasurable.aemeasurable fun B hB =>
        (hdFun_pre (fm ⁻¹' B) (hfm_meas hB).nullMeasurableSet).1
    have haesm : AEStronglyMeasurable (fun φ => f (dFun φ)) μ :=
      haem.aestronglyMeasurable.congr (hdFun_qmp hfm_ae.symm)
    exact memLp_top_of_bound haesm ‖f‖ (hdFun_qmp (ae_norm_le_lp_top m f))
  have hcomp_e : ∀ g : Lp ℝ ⊤ μ, MemLp (fun x => g (eFun x)) ⊤ m := fun g => by
    let gm := (Lp.aestronglyMeasurable g).mk g
    have hgm_meas : Measurable gm := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
    have hgm_ae : g =ᵐ[μ] gm := (Lp.aestronglyMeasurable g).ae_eq_mk
    have haem : AEMeasurable (fun x => gm (eFun x)) m :=
      NullMeasurable.aemeasurable fun B hB =>
        (heFun_pre (gm ⁻¹' B) (hgm_meas hB).nullMeasurableSet).1
    have haesm : AEStronglyMeasurable (fun x => g (eFun x)) m :=
      haem.aestronglyMeasurable.congr (heFun_qmp hgm_ae.symm)
    exact memLp_top_of_bound haesm ‖g‖ (heFun_qmp (ae_norm_le_lp_top μ g))
  let Φfun : Lp ℝ ⊤ m → Lp ℝ ⊤ μ := fun f => (hcomp_d f).toLp _
  let Ψfun : Lp ℝ ⊤ μ → Lp ℝ ⊤ m := fun g => (hcomp_e g).toLp _
  have hde : ∀ᵐ x ∂m, dFun (eFun x) = x := by
    filter_upwards [compl_mem_ae_iff.mpr hX₀m] with x hx
    have hx : x ∈ X₀ := of_not_not hx
    simp only [eFun, dif_pos hx, dFun, dif_pos (e ⟨x, hx⟩).2]
    exact congr_arg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  have hed : ∀ᵐ φ ∂μ, eFun (dFun φ) = φ := by
    filter_upwards [compl_mem_ae_iff.mpr hS₀μ] with φ hφ
    have hφ : φ ∈ S₀ := of_not_not hφ
    simp only [dFun, dif_pos hφ, eFun, dif_pos (e.symm ⟨φ, hφ⟩).2]
    exact congr_arg Subtype.val (e.apply_symm_apply ⟨φ, hφ⟩)
  have hleft : ∀ f, Ψfun (Φfun f) = f := fun f => Lp.ext_iff.mpr (by
    filter_upwards [MemLp.coeFn_toLp (hcomp_e (Φfun f)),
      heFun_qmp (MemLp.coeFn_toLp (hcomp_d f)), hde] with x k1 k2 k3
    rw [k1, k2, k3])
  have hright : ∀ g, Φfun (Ψfun g) = g := fun g => Lp.ext_iff.mpr (by
    filter_upwards [MemLp.coeFn_toLp (hcomp_d (Ψfun g)),
      hdFun_qmp (MemLp.coeFn_toLp (hcomp_e g)), hed] with φ k1 k2 k3
    rw [k1, k2, k3])
  have hΦ_le : ∀ f, ‖Φfun f‖ ≤ ‖f‖ := fun f =>
    lp_top_norm_le_of_ae μ (norm_nonneg f) (by
      filter_upwards [MemLp.coeFn_toLp (hcomp_d f), hdFun_qmp (ae_norm_le_lp_top m f)]
        with φ k1 k2; rwa [k1])
  have hΨ_le : ∀ g, ‖Ψfun g‖ ≤ ‖g‖ := fun g =>
    lp_top_norm_le_of_ae m (norm_nonneg g) (by
      filter_upwards [MemLp.coeFn_toLp (hcomp_e g), heFun_qmp (ae_norm_le_lp_top μ g)]
        with x k1 k2; rwa [k1])
  let Φ : Lp ℝ ⊤ m ≃ₗᵢ[ℝ] Lp ℝ ⊤ μ :=
    { toFun := Φfun
      invFun := Ψfun
      left_inv := hleft
      right_inv := hright
      map_add' := fun f g => Lp.ext_iff.mpr (by
        filter_upwards [MemLp.coeFn_toLp (hcomp_d (f + g)),
          hdFun_qmp (coeFn_add' _ f g), coeFn_add' _ (Φfun f) (Φfun g),
          MemLp.coeFn_toLp (hcomp_d f), MemLp.coeFn_toLp (hcomp_d g)] with φ k1 k2 k3 k4 k5
        rw [k1, k2, k3, k4, k5])
      map_smul' := fun c f => Lp.ext_iff.mpr (by
        filter_upwards [MemLp.coeFn_toLp (hcomp_d (c • f)),
          hdFun_qmp (coeFn_smul' _ c f), coeFn_smul' _ c (Φfun f),
          MemLp.coeFn_toLp (hcomp_d f)] with φ k1 k2 k3 k4
        change Φfun (c • f) φ = (c • Φfun f) φ; rw [k1, k2, k3, k4])
      norm_map' := fun f => le_antisymm (hΦ_le f) (by have h := hΨ_le (Φfun f); rwa [hleft f] at h) }
  -- Intertwining on A: for a ∈ A, a x = G.toFun ⟨a, ha⟩ (eFun x) m-a.e.
  have hinter : ∀ (a : Lp ℝ ⊤ m) (ha : a ∈ A),
      ∀ᵐ x ∂m, a x = G.toFun ⟨a, ha⟩ (eFun x) := fun a ha => by
    let fa : complexify m A := ⟨lpOfReal m a, lpOfReal_mem_complexify m hA ha⟩
    -- Prove equality of all set integrals over measurable B ⊆ X
    have hint_diff : Integrable (fun x => a x - G.toFun ⟨a, ha⟩ (eFun x)) m :=
      (lp_integrable _ a).sub (by
        have hmem : MemLp (fun φ => G.toFun ⟨a, ha⟩ φ) ⊤ μ :=
          memLp_top_of_bound (G.toFun ⟨a, ha⟩).continuous.aestronglyMeasurable
            ‖G.toFun ⟨a, ha⟩‖
            (Eventually.of_forall fun φ => ContinuousMap.norm_coe_le_norm _ φ)
        refine (lp_integrable _ (Ψfun (hmem.toLp _))).congr ?_
        filter_upwards [MemLp.coeFn_toLp (hcomp_e (hmem.toLp _)),
          heFun_qmp (MemLp.coeFn_toLp hmem)] with x k1 k2
        rw [k1, k2])
    have hae0 : ∀ᵐ x ∂m, |a x - G.toFun ⟨a, ha⟩ (eFun x)| ≤ 0 := by
      refine ae_abs_le_of_forall_setIntegral_le m hint_diff fun B hB => ?_
      -- Compare ∫_B a ∂m = ∫_{dFun⁻¹' B} G.toFun a ∂μ = ∫_B G.toFun a (eFun x) ∂m
      let E : Set X₀ := {x : X₀ | x.1 ∈ B}
      have himgX : Subtype.val '' E = X₀ ∩ B := by
        ext x; exact ⟨by rintro ⟨⟨y, hy⟩, hyB, rfl⟩; exact ⟨hy, hyB⟩,
          by rintro ⟨hx, hxB⟩; exact ⟨⟨x, hx⟩, hxB, rfl⟩⟩
      have himgS : Subtype.val '' (e '' E) = S₀ ∩ dFun ⁻¹' B := by
        ext φ; constructor
        · rintro ⟨_, ⟨⟨x, hx⟩, hxB, rfl⟩, rfl⟩
          refine ⟨(e ⟨x, hx⟩).2, ?_⟩
          simp only [mem_preimage, dFun, dif_pos (e ⟨x, hx⟩).2, e.symm_apply_apply]
          exact hxB
        · rintro ⟨hφ, hφB⟩
          simp only [mem_preimage, dFun, dif_pos hφ] at hφB
          exact ⟨⟨φ, hφ⟩, ⟨e.symm ⟨φ, hφ⟩, hφB, e.apply_symm_apply _⟩, rfl⟩
      have hEX : NullMeasurableSet (Subtype.val '' E) m :=
        himgX ▸ hX₀_nm.inter hB.nullMeasurableSet
      have hES : NullMeasurableSet (Subtype.val '' (e '' E)) μ := (hmeas E).mp hEX
      have hid := congr_arg Complex.re (hint fa E hEX)
      have hcl : ∫ x in Subtype.val '' E, fa.1 x ∂m.completion =
          ∫ x in Subtype.val '' E, fa.1 x ∂m :=
        setIntegral_completion_eq m hEX _ (Lp.aestronglyMeasurable fa.1)
      have hcr : ∫ φ in Subtype.val '' (e '' E), φ.1 fa ∂μ.completion =
          ∫ φ in Subtype.val '' (e '' E), φ.1 fa ∂μ :=
        setIntegral_completion_eq μ hES _
          ((continuous_apply fa).comp continuous_subtype_val).aestronglyMeasurable
      rw [hcl, hcr] at hid
      have hl : (∫ x in Subtype.val '' E, fa.1 x ∂m).re = ∫ x in B, a x ∂m := by
        have h1 : ∫ x in Subtype.val '' E, fa.1 x ∂m =
            ∫ x in Subtype.val '' E, ((a x : ℝ) : ℂ) ∂m :=
          setIntegral_congr_ae₀ hEX ((lpOfReal_ae m a).mono fun _ hx _ => hx)
        rw [h1, integral_complex_ofReal, Complex.ofReal_re, himgX]
        refine setIntegral_congr_set ?_
        filter_upwards [compl_mem_ae_iff.mpr hX₀m] with x hx; exact propext (and_iff_right (of_not_not hx))
      have hr : (∫ φ in Subtype.val '' (e '' E), φ.1 fa ∂μ).re =
          ∫ φ in dFun ⁻¹' B, G.toFun ⟨a, ha⟩ φ ∂μ := by
        have hev : ∀ φ, φ.1 fa = ((G.toFun ⟨a, ha⟩ φ : ℝ) : ℂ) :=
          fun φ => (G.eval_eq ⟨a, ha⟩ fa (lpOfReal_ae m a) φ).symm
        simp_rw [hev, integral_complex_ofReal, Complex.ofReal_re, himgS]
        refine setIntegral_congr_set ?_
        filter_upwards [compl_mem_ae_iff.mpr hS₀μ] with φ hφ; exact propext (and_iff_right (of_not_not hφ))
      -- Change of variable ∫_{dFun⁻¹' B} u ∂μ = ∫_B u ∘ eFun ∂m for continuous (bounded) u
      have hcov : ∫ φ in dFun ⁻¹' B, G.toFun ⟨a, ha⟩ φ ∂μ =
          ∫ x in B, G.toFun ⟨a, ha⟩ (eFun x) ∂m := by
        let u := G.toFun ⟨a, ha⟩
        refine eq_of_abs_sub_nonpos (le_of_forall_pos_lt_add fun ε hε => ?_)
        rw [zero_add]
        set M := ‖u‖ + 1
        have hM : 0 < M := by positivity
        obtain ⟨N, hN⟩ := exists_nat_gt (4 * M / ε)
        have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 => by
          simp [h0] at hN; linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hM) hε]
        set st : ℝ := 2 * M / (N : ℝ)
        have hst : 0 < st := div_pos (mul_pos two_pos hM) (Nat.cast_pos.mpr hNpos)
        let Fk : ℕ → Set (GelfandSpectrum m A) := fun k =>
          {φ | -M + (k : ℝ) * st ≤ u φ ∧ u φ < -M + ((k : ℝ) + 1) * st}
        have hFkm : ∀ k, MeasurableSet (Fk k) := fun k =>
          (measurableSet_le measurable_const u.continuous.measurable).inter
            (measurableSet_lt u.continuous.measurable measurable_const)
        let ck : ℕ → ℝ := fun k => -M + (k : ℝ) * st
        let stepS : GelfandSpectrum m A → ℝ := fun φ =>
          ∑ k ∈ Finset.range N, ck k * (Fk k).indicator (fun _ => (1 : ℝ)) φ
        have hstep_approx : ∀ φ, |u φ - stepS φ| ≤ st := fun φ => by
          have huφ : |u φ| ≤ ‖u‖ := ContinuousMap.norm_coe_le_norm u φ
          have hbd : -M ≤ u φ ∧ u φ < M :=
            ⟨by linarith [(abs_le.mp huφ).1], by linarith [(abs_le.mp huφ).2]⟩
          set k0 := Nat.floor ((u φ + M) / st)
          have hnn : 0 ≤ (u φ + M) / st := div_nonneg (by linarith) hst.le
          have hk0 : k0 < N := by
            rw [Nat.floor_lt hnn, div_lt_iff₀ hst]
            have : (N : ℝ) * st = 2 * M := mul_div_cancel₀ _ (Nat.cast_pos.mpr hNpos).ne'
            linarith
          have hm0 : φ ∈ Fk k0 := by
            have h1 := (le_div_iff₀ hst).mp (Nat.floor_le hnn)
            have h2 := (div_lt_iff₀ hst).mp (Nat.lt_floor_add_one ((u φ + M) / st))
            exact ⟨by linarith, by linarith⟩
          have hdis : ∀ k, k ≠ k0 → φ ∉ Fk k := fun k hne hk => by
            rcases lt_trichotomy k k0 with hlt | heq | hgt
            · have : ((k : ℝ) + 1) ≤ k0 := by exact_mod_cast Nat.succ_le_of_lt hlt
              linarith [mul_le_mul_of_nonneg_right this hst.le, hk.2, hm0.1]
            · exact hne heq
            · have : ((k0 : ℝ) + 1) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hgt
              linarith [mul_le_mul_of_nonneg_right this hst.le, hm0.2, hk.1]
          have hsv : stepS φ = ck k0 := by
            simp only [stepS]
            rw [Finset.sum_eq_single k0
              (fun k _ hne => by simp [indicator_of_notMem (hdis k hne)])
              (fun hn => absurd (Finset.mem_range.mpr hk0) hn)]
            simp [indicator_of_mem hm0]
          rw [hsv]; exact abs_le.mpr ⟨by linarith [hm0.1, hm0.2], by linarith [hm0.1, hm0.2]⟩
        have hstep_eq : ∫ φ in dFun ⁻¹' B, stepS φ ∂μ = ∫ x in B, stepS (eFun x) ∂m := by
          have hnmB := (hdFun_pre B hB.nullMeasurableSet).1
          simp only [stepS]
          rw [integral_finsetSum _ (fun k _ =>
            (integrable_const (1 : ℝ)).indicator (hFkm k) |>.const_mul (ck k) |>.integrableOn),
            integral_finsetSum _ (fun k _ => by
              have hnm := (heFun_pre (Fk k) (hFkm k).nullMeasurableSet).1
              exact (Integrable.mono' (integrable_const (1 : ℝ))
                (aestronglyMeasurable_const.indicator₀ hnm)
                (Eventually.of_forall fun x => by
                  change ‖(eFun ⁻¹' Fk k).indicator (fun _ => (1 : ℝ)) x‖ ≤ 1
                  by_cases h : x ∈ eFun ⁻¹' Fk k <;> simp [h])).const_mul (ck k) |>.integrableOn)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_const_mul, integral_const_mul]
          congr 1
          have h1 : ∫ φ in dFun ⁻¹' B, (Fk k).indicator (fun _ => (1 : ℝ)) φ ∂μ =
              μ.real (Fk k ∩ dFun ⁻¹' B) := by
            have hnm := (hFkm k).nullMeasurableSet.inter hnmB
            rw [← integral_indicator₀ hnmB]
            have heq : (dFun ⁻¹' B).indicator ((Fk k).indicator (fun _ => (1 : ℝ))) =
                (Fk k ∩ dFun ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
              ext φ; by_cases a1 : φ ∈ dFun ⁻¹' B <;> by_cases a2 : φ ∈ Fk k <;> simp [a1, a2]
            rw [heq, integral_indicator₀ hnm]; simp
          have h2 : ∫ x in B, (Fk k).indicator (fun _ => (1 : ℝ)) (eFun x) ∂m =
              m.real (eFun ⁻¹' (Fk k) ∩ B) := by
            have hnm := (heFun_pre (Fk k) (hFkm k).nullMeasurableSet).1.inter hB.nullMeasurableSet
            rw [← integral_indicator hB]
            have heq : B.indicator (fun x => (Fk k).indicator (fun _ => (1 : ℝ)) (eFun x)) =
                (eFun ⁻¹' (Fk k) ∩ B).indicator (fun _ => (1 : ℝ)) := by
              ext x; by_cases a1 : x ∈ B <;> by_cases a2 : eFun x ∈ Fk k <;> simp [a1, a2]
            rw [heq, integral_indicator₀ hnm]; simp
          rw [h1, h2, Measure.real, Measure.real]
          congr 1
          have hset : m (eFun ⁻¹' (Fk k) ∩ B) = m (eFun ⁻¹' (Fk k ∩ dFun ⁻¹' B)) :=
            measure_congr (by
              filter_upwards [hde] with x hx
              exact propext ⟨fun h => ⟨h.1, show dFun (eFun x) ∈ B from hx.symm ▸ h.2⟩,
                fun h => ⟨h.1, hx ▸ (h.2 : dFun (eFun x) ∈ B)⟩⟩)
          rw [hset, (heFun_pre _ ((hFkm k).nullMeasurableSet.inter hnmB)).2]
        have hi_uS : IntegrableOn u (dFun ⁻¹' B) μ :=
          (u.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace u)).integrableOn
        have hi_stS : IntegrableOn stepS (dFun ⁻¹' B) μ :=
          (integrable_finsetSum _ fun k _ =>
            ((integrable_const (1 : ℝ)).indicator (hFkm k)).const_mul (ck k)).integrableOn
        have hi_uX : IntegrableOn (fun x => u (eFun x)) B m := by
          have hmem : MemLp u ⊤ μ := memLp_top_of_bound u.continuous.aestronglyMeasurable ‖u‖
            (Eventually.of_forall fun φ => ContinuousMap.norm_coe_le_norm u φ)
          exact ((lp_integrable _ (Ψfun (hmem.toLp u))).congr (by
            filter_upwards [MemLp.coeFn_toLp (hcomp_e (hmem.toLp u)),
              heFun_qmp (MemLp.coeFn_toLp hmem)] with x k1 k2; rw [k1, k2])).integrableOn
        have hi_stX : IntegrableOn (fun x => stepS (eFun x)) B m :=
          (integrable_finsetSum _ fun k _ =>
            (Integrable.mono' (integrable_const (1 : ℝ))
              (aestronglyMeasurable_const.indicator₀
                (heFun_pre (Fk k) (hFkm k).nullMeasurableSet).1)
              (Eventually.of_forall fun x => by
                change ‖(eFun ⁻¹' Fk k).indicator (fun _ => (1 : ℝ)) x‖ ≤ 1
                by_cases h : x ∈ eFun ⁻¹' Fk k <;> simp [h])).const_mul (ck k)).integrableOn
        have hd1 : |(∫ φ in dFun ⁻¹' B, u φ ∂μ) - (∫ φ in dFun ⁻¹' B, stepS φ ∂μ)| ≤ st := by
          rw [← integral_sub hi_uS hi_stS]
          calc |∫ φ in dFun ⁻¹' B, (u φ - stepS φ) ∂μ|
              ≤ ∫ φ in dFun ⁻¹' B, ‖u φ - stepS φ‖ ∂μ := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
            _ ≤ ∫ _ in dFun ⁻¹' B, st ∂μ := integral_mono (hi_uS.sub hi_stS).norm
                (integrableOn_const (hs := measure_ne_top μ _))
                (fun φ => by rw [Real.norm_eq_abs]; exact hstep_approx φ)
            _ = st * μ.real (dFun ⁻¹' B) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ st * 1 := mul_le_mul_of_nonneg_left (Measure.real_def _ _ ▸ ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one) hst.le
            _ = st := mul_one _
        have hd2 : |(∫ x in B, u (eFun x) ∂m) - (∫ x in B, stepS (eFun x) ∂m)| ≤ st := by
          rw [← integral_sub hi_uX hi_stX]
          calc |∫ x in B, (u (eFun x) - stepS (eFun x)) ∂m|
              ≤ ∫ x in B, ‖u (eFun x) - stepS (eFun x)‖ ∂m := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
            _ ≤ ∫ _ in B, st ∂m := integral_mono (hi_uX.sub hi_stX).norm
                (integrableOn_const (hs := measure_ne_top m _))
                (fun x => by rw [Real.norm_eq_abs]; exact hstep_approx (eFun x))
            _ = st * m.real B := by rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ st * 1 := mul_le_mul_of_nonneg_left (Measure.real_def _ _ ▸ ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one) hst.le
            _ = st := mul_one _
        rw [hstep_eq] at hd1
        have h2st : 2 * st < ε := by
          have : 2 * st = 4 * M / (N : ℝ) := by simp only [st]; ring
          rw [this, div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
          linarith [(div_lt_iff₀ hε).mp hN]
        have b1 := abs_le.mp hd1; have b2 := abs_le.mp hd2
        exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt h2st
      rw [hl, hr, hcov] at hid
      have hsub : ∫ x in B, (a x - G.toFun ⟨a, ha⟩ (eFun x)) ∂m = 0 := by
        have hia : IntegrableOn a B m := (lp_integrable _ a).integrableOn
        have hiu : IntegrableOn (fun x => G.toFun ⟨a, ha⟩ (eFun x)) B m :=
          (hia.sub hint_diff.integrableOn).congr_fun (fun x _ => by simp) hB
        rw [integral_sub hia hiu, hid, sub_self]
      simp [hsub]
    filter_upwards [hae0] with x hx
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hx)
  refine ⟨⟨Φ, ?_, ?_, ?_⟩, ?_⟩
  · intro u hu
    filter_upwards [MemLp.coeFn_toLp (hcomp_d u), hdFun_qmp hu] with φ k1 k2
    change Φfun u φ = 1; rw [k1, k2]
  · intro f g h hh
    filter_upwards [MemLp.coeFn_toLp (hcomp_d h), MemLp.coeFn_toLp (hcomp_d f),
      MemLp.coeFn_toLp (hcomp_d g), hdFun_qmp hh] with φ k1 k2 k3 k4
    change Φfun h φ = Φfun f φ * Φfun g φ; rw [k1, k2, k3, k4]
  · intro a ha f hf
    filter_upwards [MemLp.coeFn_toLp (hcomp_d a), hdFun_qmp (hinter a ha), hed]
      with φ k1 k2 k3
    change ((Φfun a φ : ℝ) : ℂ) = φ.1 f
    rw [k1, k2, k3, G.eval_eq ⟨a, ha⟩ f hf φ]
  · intro a ha
    filter_upwards [compl_mem_ae_iff.mpr hX₀m, hinter a ha] with x hx hax
    have hx' : x ∈ X₀ := of_not_not hx
    exact ⟨hx', by simpa only [eFun, dif_pos hx'] using hax⟩

/-- Self-contained dyadic Lusin theorem for a `[0, 1]`-valued null-measurable function on any
compact Hausdorff space with a regular Borel probability measure. -/
lemma dyadic_lusin {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] [ν.Regular]
    {S₀ : Set Y} (hS₀ : ν S₀ᶜ = 0) {ψ : Y → ℝ} (hψ_range : ∀ y, ψ y ∈ Icc (0 : ℝ) 1)
    (hψ_nm : ∀ B : Set ℝ, MeasurableSet B → NullMeasurableSet (ψ ⁻¹' B) ν)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K₀ : Set Y, IsCompact K₀ ∧ K₀ ⊆ S₀ ∧ ν K₀ᶜ ≤ ε ∧ ContinuousOn ψ K₀ := by
  -- Helper: inside any null-measurable set P and for any δ > 0, pick compact F ⊆ P with ν(P \ F) ≤ δ
  have hinner : ∀ (P : Set Y), NullMeasurableSet P ν → ∀ {δ : ℝ≥0∞}, 0 < δ →
      ∃ F : Set Y, IsCompact F ∧ F ⊆ P ∧ ν (P \ F) ≤ δ := by
    intro P hP δ hδ
    obtain ⟨Q, hQsub, hQm, hQae⟩ := hP.exists_measurable_subset_ae_eq
    have hPQ0 : ν (P \ Q) = 0 := by
      have : (P \ Q : Set Y) =ᵐ[ν] (∅ : Set Y) := by
        filter_upwards [hQae] with y hy
        change (y ∈ P ∧ y ∉ Q) = False
        have hiff : y ∈ Q ↔ y ∈ P := of_eq hy
        exact propext ⟨fun h => h.2 (hiff.mpr h.1), False.elim⟩
      simpa using measure_congr this
    by_cases hQ0 : ν Q = 0
    · refine ⟨∅, isCompact_empty, Set.empty_subset _, ?_⟩
      have : ν P = 0 := (measure_congr hQae.symm).trans hQ0
      simp [this]
    · set r : ℝ≥0∞ := ν Q - min δ (ν Q)
      have hr_lt : r < ν Q :=
        ENNReal.sub_lt_self (measure_ne_top ν Q) hQ0 (lt_min hδ (pos_iff_ne_zero.mpr hQ0)).ne'
      obtain ⟨F, hFQ, hFc, hFr⟩ := hQm.exists_lt_isCompact hr_lt
      refine ⟨F, hFc, hFQ.trans hQsub, ?_⟩
      have hQF : ν (Q \ F) ≤ δ := by
        rw [measure_sdiff hFQ hFc.isClosed.measurableSet.nullMeasurableSet (measure_ne_top ν F)]
        have hle : ν Q ≤ ν F + min δ (ν Q) := by
          have h1 : ν Q - min δ (ν Q) ≤ ν F := hFr.le
          exact tsub_le_iff_right.mp h1
        exact (tsub_le_iff_left.mpr hle).trans (min_le_left _ _)
      have hsub : P \ F ⊆ (P \ Q) ∪ (Q \ F) := fun y hy => by
        by_cases h : y ∈ Q; exacts [Or.inr ⟨h, hy.2⟩, Or.inl ⟨hy.1, h⟩]
      calc ν (P \ F) ≤ ν (P \ Q) + ν (Q \ F) := (measure_mono hsub).trans (measure_union_le _ _)
        _ = ν (Q \ F) := by rw [hPQ0, zero_add]
        _ ≤ δ := hQF
  set ε' : ℝ≥0∞ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_ne_top : ε' ≠ ∞ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hhalf_pos : 0 < ε' / 2 := ENNReal.div_pos hε'_pos.ne' (by norm_num)
  obtain ⟨C₀, hC₀c, hC₀sub, hC₀diff⟩ :=
    hinner S₀ (NullMeasurableSet.of_null hS₀).of_compl hhalf_pos
  have hC₀_compl : ν C₀ᶜ ≤ ε' / 2 := by
    have hsub : C₀ᶜ ⊆ S₀ᶜ ∪ (S₀ \ C₀) := fun y hy => by
      by_cases h : y ∈ S₀; exacts [Or.inr ⟨h, hy⟩, Or.inl h]
    calc ν C₀ᶜ ≤ ν S₀ᶜ + ν (S₀ \ C₀) := (measure_mono hsub).trans (measure_union_le _ _)
      _ = ν (S₀ \ C₀) := by rw [hS₀, zero_add]
      _ ≤ ε' / 2 := hC₀diff
  -- Dyadic partition of [0, 1] for each k : ℕ
  let J : ∀ k : ℕ, Fin (2 ^ k) → Set ℝ := fun k i =>
    if i.1 = 0 then Icc 0 (1 / (2 : ℝ) ^ k)
    else Ioc ((i.1 : ℝ) / (2 : ℝ) ^ k) (((i.1 : ℝ) + 1) / (2 : ℝ) ^ k)
  have hJm : ∀ k (i : Fin (2 ^ k)), MeasurableSet (J k i) := fun k i => by
    dsimp only [J]; split_ifs
    · exact measurableSet_Icc
    · exact measurableSet_Ioc
  have hJ_cover : ∀ k y, ∃ i : Fin (2 ^ k), ψ y ∈ J k i := fun k y => by
    have hy := hψ_range y
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    by_cases h0 : ψ y ≤ 1 / (2 : ℝ) ^ k
    · exact ⟨⟨0, Nat.two_pow_pos k⟩, by dsimp only [J]; rw [if_pos rfl]; exact ⟨hy.1, h0⟩⟩
    · have hgt : 1 / (2 : ℝ) ^ k < ψ y := lt_of_not_ge h0
      -- smallest m ≥ 1 with ψ y ≤ (m + 1) / 2^k
      let m0 := Nat.ceil (ψ y * (2 : ℝ) ^ k) - 1
      have hceil_ge : 2 ≤ Nat.ceil (ψ y * (2 : ℝ) ^ k) := by
        have h1 : 1 < ψ y * (2 : ℝ) ^ k := (div_lt_iff₀ h2k).mp hgt
        exact Nat.succ_le_of_lt (Nat.one_lt_cast (α := ℝ) |>.mp (h1.trans_le (Nat.le_ceil _)))
      have hceil_le : Nat.ceil (ψ y * (2 : ℝ) ^ k) ≤ 2 ^ k := by
        refine Nat.ceil_le.mpr ?_
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact (mul_le_mul_of_nonneg_right hy.2 h2k.le).trans_eq (one_mul _)
      have hm0_pos : m0 ≠ 0 := by omega
      have hm0_lt : m0 < 2 ^ k := by omega
      refine ⟨⟨m0, hm0_lt⟩, ?_⟩
      simp only [J, hm0_pos, ↓reduceIte, mem_Ioc]
      have hsucc : m0 + 1 = Nat.ceil (ψ y * (2 : ℝ) ^ k) := by omega
      constructor
      · rw [div_lt_iff₀ h2k]
        have hlt := Nat.ceil_lt_add_one (mul_nonneg hy.1 h2k.le)
        have : ((m0 : ℝ) + 1) = (Nat.ceil (ψ y * (2 : ℝ) ^ k) : ℝ) := by exact_mod_cast hsucc
        linarith
      · rw [le_div_iff₀ h2k]
        have : ((m0 : ℝ) + 1) = (Nat.ceil (ψ y * (2 : ℝ) ^ k) : ℝ) := by exact_mod_cast hsucc
        rw [this]; exact Nat.le_ceil _
  have hJ_diam : ∀ k (i : Fin (2 ^ k)) {a b : ℝ},
      a ∈ J k i → b ∈ J k i → |a - b| ≤ 1 / (2 : ℝ) ^ k := fun k i a b ha hb => by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    dsimp only [J] at ha hb
    split_ifs at ha hb
    · exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    · have hlen : ((i.1 : ℝ) + 1) / (2 : ℝ) ^ k - (i.1 : ℝ) / (2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by
        ring
      exact abs_le.mpr ⟨by linarith [ha.1, hb.2, hlen], by linarith [ha.2, hb.1, hlen]⟩
  have hJ_disj : ∀ k (i j : Fin (2 ^ k)), i ≠ j → Disjoint (J k i) (J k j) := fun k i j hij => by
    rw [Set.disjoint_left]
    intro t hti htj
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have hub : ∀ r : Fin (2 ^ k), t ∈ J k r → t ≤ ((r.1 : ℝ) + 1) / (2 : ℝ) ^ k := fun r hr => by
      dsimp only [J] at hr; split_ifs at hr with h0
      · simpa [h0] using hr.2
      · exact hr.2
    have hlb : ∀ r : Fin (2 ^ k), r.1 ≠ 0 → t ∈ J k r → (r.1 : ℝ) / (2 : ℝ) ^ k < t :=
      fun r hr0 hr => by dsimp only [J] at hr; rw [if_neg hr0] at hr; exact hr.1
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hj0 : j.1 ≠ 0 := by omega
      have hle : ((i.1 : ℝ) + 1) / (2 : ℝ) ^ k ≤ (j.1 : ℝ) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) h2k.le
      linarith [hub i hti, hlb j hj0 htj]
    · exact hne heq
    · have hi0 : i.1 ≠ 0 := by omega
      have hle : ((j.1 : ℝ) + 1) / (2 : ℝ) ^ k ≤ (i.1 : ℝ) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) h2k.le
      linarith [hub j htj, hlb i hi0 hti]
  -- Choose compact F k i ⊆ ψ⁻¹'(J k i)
  have hδk : ∀ k : ℕ, 0 < ε' / (2 : ℝ≥0∞) ^ (2 * k + 2) := fun k =>
    ENNReal.div_pos hε'_pos.ne' (ENNReal.pow_ne_top (by norm_num))
  choose F hFc hFsub hFdiff using fun (k : ℕ) (i : Fin (2 ^ k)) =>
    hinner (ψ ⁻¹' J k i) (hψ_nm (J k i) (hJm k i)) (hδk k)
  let Fall : ℕ → Set Y := fun k => ⋃ i : Fin (2 ^ k), F k i
  have hFall_c : ∀ k, IsCompact (Fall k) := fun k => isCompact_iUnion (fun i => hFc k i)
  have hFall_compl : ∀ k, ν (Fall k)ᶜ ≤ ε' / (2 : ℝ≥0∞) ^ (k + 2) := fun k => by
    have hsub : (Fall k)ᶜ ⊆ ⋃ i : Fin (2 ^ k), (ψ ⁻¹' J k i \ F k i) := fun y hy => by
      obtain ⟨i, hi⟩ := hJ_cover k y
      exact mem_iUnion.mpr ⟨i, hi, fun hF => hy (mem_iUnion.mpr ⟨i, hF⟩)⟩
    calc ν (Fall k)ᶜ
        ≤ ∑ i : Fin (2 ^ k), ν (ψ ⁻¹' J k i \ F k i) :=
          (measure_mono hsub).trans (measure_iUnion_fintype_le ν _)
      _ ≤ ∑ _ : Fin (2 ^ k), (ε' / (2 : ℝ≥0∞) ^ (2 * k + 2)) :=
          Finset.sum_le_sum fun i _ => hFdiff k i
      _ = (2 : ℝ≥0∞) ^ k * (ε' / (2 : ℝ≥0∞) ^ (2 * k + 2)) := by simp
      _ = ε' / (2 : ℝ≥0∞) ^ (k + 2) := by
          have hpow : (2 : ℝ≥0∞) ^ (2 * k + 2) = (2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞) ^ (k + 2) := by
            rw [← pow_add]; congr 1; omega
          have hne0 : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          have hnet : (2 : ℝ≥0∞) ^ k ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
          have hnet2 : (2 : ℝ≥0∞) ^ (k + 2) ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
          rw [hpow, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hne0) (Or.inl hnet),
            ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hne0 hnet, one_mul,
            ← ENNReal.div_eq_inv_mul]
  let K₀ : Set Y := C₀ ∩ ⋂ k : ℕ, Fall k
  have hK₀c : IsCompact K₀ :=
    (hC₀c.isClosed.inter (isClosed_iInter fun k => (hFall_c k).isClosed)).isCompact
  have hK₀_compl : ν K₀ᶜ ≤ ε := by
    have hsub : K₀ᶜ ⊆ C₀ᶜ ∪ ⋃ k : ℕ, (Fall k)ᶜ := by
      intro y hy; simp only [K₀, mem_compl_iff, mem_inter_iff, mem_iInter] at hy
      by_cases h : y ∈ C₀
      · right; push Not at hy; obtain ⟨k, hk⟩ := hy h; exact mem_iUnion.mpr ⟨k, hk⟩
      · exact Or.inl h
    have htsum : (∑' k : ℕ, ε' / (2 : ℝ≥0∞) ^ (k + 2)) = ε' / 2 := by
      have hrw : ∀ k : ℕ, ε' / (2 : ℝ≥0∞) ^ (k + 2) = (ε' / 4) * ((2 : ℝ≥0∞)⁻¹) ^ k := fun k => by
        rw [pow_add, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num, mul_comm ((2 : ℝ≥0∞) ^ k) 4,
          ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ENNReal.inv_pow, mul_assoc, mul_comm ((2 : ℝ≥0∞)⁻¹ ^ k), ← mul_assoc,
          ← ENNReal.div_eq_inv_mul]
      simp_rw [hrw]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
        show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num, inv_inv,
        ENNReal.div_eq_inv_mul, mul_comm _ (2 : ℝ≥0∞), ← mul_assoc]
      have h24 : (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      rw [h24, ← ENNReal.div_eq_inv_mul]
    calc ν K₀ᶜ
        ≤ ν C₀ᶜ + ∑' k : ℕ, ν (Fall k)ᶜ :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add_right (measure_iUnion_le _) _))
      _ ≤ ε' / 2 + ∑' k : ℕ, (ε' / (2 : ℝ≥0∞) ^ (k + 2)) :=
          add_le_add hC₀_compl (ENNReal.tsum_le_tsum hFall_compl)
      _ = ε' / 2 + ε' / 2 := by rw [htsum]
      _ = ε' := ENNReal.add_halves ε'
      _ ≤ ε := hε'_le
  have hK₀_cont : ContinuousOn ψ K₀ := by
    intro y hy
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro η hη
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 / (2 : ℝ) ^ k < η := by
      simpa [one_div] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).eventually
        (gt_mem_nhds hη)).exists
    have hyk : y ∈ Fall k := mem_iInter.mp hy.2 k
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hyk
    let U : Set Y := (⋃ j ∈ ({i}ᶜ : Set (Fin (2 ^ k))), F k j)ᶜ
    have hU_open : IsOpen U :=
      (Set.toFinite _).isClosed_biUnion (fun j _ => (hFc k j).isClosed) |>.isOpen_compl
    have hyU : y ∈ U := by
      simp only [U, mem_compl_iff, mem_iUnion, mem_singleton_iff]
      rintro ⟨j, hji, hyj⟩
      exact Set.disjoint_left.mp (hJ_disj k i j (Ne.symm hji)) (hFsub k i hyi) (hFsub k j hyj)
    refine mem_nhdsWithin.mpr ⟨U, hU_open, hyU, fun z ⟨hzU, hzK⟩ => ?_⟩
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (mem_iInter.mp hzK.2 k)
    have hji : j = i := by
      by_contra hne
      exact hzU (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hne, hzj⟩⟩)
    rw [hji] at hzj
    show dist (ψ z) (ψ y) < η
    rw [Real.dist_eq]
    exact (hJ_diam k i (hFsub k i hzj) (hFsub k i hyi)).trans_lt hk
  exact ⟨K₀, hK₀c, Set.inter_subset_left.trans hC₀sub, hK₀_compl, hK₀_cont⟩

/-- Self-supporting compact core of any compact set under a regular Borel finite measure. -/
lemma selfSupporting_core {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] [ν.Regular]
    {K₀ : Set Y} (hK₀ : IsCompact K₀) :
    ∃ K : Set Y, IsCompact K ∧ K ⊆ K₀ ∧ ν (K₀ \ K) = 0 ∧
      ∀ U : Set Y, IsOpen U → (K ∩ U).Nonempty → 0 < ν (K ∩ U) := by
  let 𝒲 : Set (Set Y) := {U : Set Y | IsOpen U ∧ ν (K₀ ∩ U) = 0}
  let W : Set Y := ⋃₀ 𝒲
  have hW_open : IsOpen W := isOpen_sUnion fun _ hU => hU.1
  let K : Set Y := K₀ \ W
  have hKc : IsCompact K := hK₀.diff hW_open
  have hdiff_eq : K₀ \ K = K₀ ∩ W := by
    ext y; simp only [K, Set.mem_sdiff, mem_inter_iff]; tauto
  have hdiff_m : MeasurableSet (K₀ ∩ W) :=
    hK₀.isClosed.measurableSet.inter hW_open.measurableSet
  have hdiff0 : ν (K₀ \ K) = 0 := by
    rw [hdiff_eq]
    by_contra hne
    obtain ⟨L, hLsub, hLc, hLpos⟩ := hdiff_m.exists_lt_isCompact (pos_iff_ne_zero.mpr hne)
    have hcov : L ⊆ ⋃ U ∈ 𝒲, U := fun y hy => by rcases Set.mem_sUnion.mp (hLsub hy).2 with ⟨U, hU, hyU⟩; exact Set.mem_iUnion₂.mpr ⟨U, hU, hyU⟩
    obtain ⟨s, hssub, hsfin, hscov⟩ := hLc.elim_finite_subcover_image (fun U hU => hU.1) hcov
    have hLsub' : L ⊆ ⋃ U ∈ s, (K₀ ∩ U) := fun y hy => by
      obtain ⟨U, hUs, hyU⟩ := Set.mem_iUnion₂.mp (hscov hy)
      exact Set.mem_iUnion₂.mpr ⟨U, hUs, (hLsub hy).1, hyU⟩
    have hLsub'' : L ⊆ ⋃ U ∈ hsfin.toFinset, (K₀ ∩ U) := fun y hy => by
      obtain ⟨U, hUs, hyKU⟩ := Set.mem_iUnion₂.mp (hLsub' hy)
      exact Set.mem_iUnion₂.mpr ⟨U, hsfin.mem_toFinset.mpr hUs, hyKU⟩
    have hL0 : ν L = 0 := nonpos_iff_eq_zero.mp
      ((measure_mono hLsub'').trans ((measure_biUnion_finset_le hsfin.toFinset _).trans
        (le_of_eq (Finset.sum_eq_zero fun U hU => (hssub (hsfin.mem_toFinset.mp hU)).2))))
    exact hLpos.ne' hL0
  refine ⟨K, hKc, Set.sdiff_subset, hdiff0, fun U hU hne => ?_⟩
  rw [pos_iff_ne_zero]
  intro h0
  have hK₀U : ν (K₀ ∩ U) = 0 := by
    have hsub : K₀ ∩ U ⊆ (K ∩ U) ∪ (K₀ \ K) := fun y ⟨hy1, hy2⟩ =>
      by by_cases h : y ∈ K; exacts [Or.inl ⟨h, hy2⟩, Or.inr ⟨hy1, h⟩]
    exact measure_mono_null hsub (measure_union_null h0 hdiff0)
  have hUW : U ∈ 𝒲 := ⟨hU, hK₀U⟩
  rcases hne with ⟨y, hyK, hyU⟩
  exact hyK.2 (mem_sUnion.mpr ⟨U, hUW, hyU⟩)

/-- Every compact subset `T ⊆ ℝ` gives a second-countable (hence separable) space `C(T, ℝ)`. -/
lemma isSeparable_of_isometric_to_continuousMap_compact {K : Set ℝ} (hK : IsCompact K)
    {M : Type*} [PseudoMetricSpace M] {Z : Set M}
    [CompactSpace K] (ι : Z → C(K, ℝ)) (hiso : ∀ z w : Z, dist z.1 w.1 = dist (ι z) (ι w)) :
    TopologicalSpace.IsSeparable Z := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hsc : SecondCountableTopology C(K, ℝ) := inferInstance
  obtain ⟨D0, hD0cnt, hD0dense⟩ := TopologicalSpace.exists_countable_dense (Set.range ι)
  let D : Set C(K, ℝ) := Subtype.val '' D0
  have hDcnt : D.Countable := hD0cnt.image _
  have hDsub : D ⊆ Set.range ι := by rintro _ ⟨d, _, rfl⟩; exact d.2
  have hDdense : Set.range ι ⊆ closure D := by
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨d, hd0, hdε⟩ := Metric.mem_closure_iff.mp (hD0dense ⟨ι z, ⟨z, rfl⟩⟩) ε hε
    exact ⟨d.1, ⟨d, hd0, rfl⟩, hdε⟩
  -- Pull back each point of D ∩ range ι to Z
  have hpull : ∀ d : D, ∃ z : Z, ι z = d.1 := fun d => hDsub d.2
  choose zf hzf using hpull
  have : Countable D := hDcnt.to_subtype
  refine ⟨Set.range (fun d : D => (zf d).1), Set.countable_range _, ?_⟩
  intro _ hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hmem : ι ⟨_, hz⟩ ∈ closure D := hDdense (Set.mem_range_self (⟨_, hz⟩ : Z))
  obtain ⟨d, hdD, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨(zf ⟨d, hdD⟩).1, ⟨⟨d, hdD⟩, rfl⟩, ?_⟩
  rw [hiso ⟨_, hz⟩ (zf ⟨d, hdD⟩), hzf ⟨d, hdD⟩]
  exact hdist

/-- Forward direction of `main.3`: completed measure-space natural isomorphism implies weak-*
density and local norm-separability. -/
theorem weakStarDense_and_locallySeparable_of_completedIso
    {A : Set (Lp ℝ ⊤ unitMeasure)} (hA : IsClosedRealSubalgebra unitMeasure A)
    {μ : Measure (GelfandSpectrum unitMeasure A)}
    (hμ : IsInducedGelfandMeasure unitMeasure A μ)
    (hiso : AreNaturallyIsomorphicCompleted unitMeasure A μ) :
    IsWeakStarDense unitMeasure A ∧ IsLocallyNormSeparable unitMeasure A := by
  have := hμ.1
  have := hμ.2.1
  let G := CAlg.realGelfand (m := unitMeasure) hA
  have := G.compactS
  have := G.t2S
  rcases hiso with ⟨X₀, S₀, e, hX₀, hS₀, hmeas, hmp, hint⟩
  rcases completedIso_unpack unitMeasure hA hμ e hX₀ hS₀ hmeas hmp hint with
    ⟨hlinf, hae_inter⟩
  have hwd : IsWeakStarDense unitMeasure A :=
    weakStarDense_of_linftyIso unitMeasure hA hμ hlinf
  refine ⟨hwd, fun ε hε => ?_⟩
  have hX₀m : unitMeasure X₀ᶜ = 0 := hX₀
  have hS₀μ : μ S₀ᶜ = 0 := hS₀
  have hX₀_nm : NullMeasurableSet X₀ unitMeasure := (NullMeasurableSet.of_null hX₀m).of_compl
  classical
  let ψ : GelfandSpectrum unitMeasure A → ℝ :=
    fun φ => if hφ : φ ∈ S₀ then ((e.symm ⟨φ, hφ⟩).1 : ℝ) else 0
  have hψ_range : ∀ φ, ψ φ ∈ Icc (0 : ℝ) 1 := fun φ => by
    simp only [ψ]; split_ifs with hφ
    · exact (e.symm ⟨φ, hφ⟩).1.2
    · exact ⟨le_rfl, zero_le_one⟩
  have hψ_nm : ∀ B : Set ℝ, MeasurableSet B → NullMeasurableSet (ψ ⁻¹' B) μ := fun B hB => by
    let E : Set X₀ := {x : X₀ | x.1.1 ∈ B}
    have himgX : Subtype.val '' E = X₀ ∩ (Subtype.val ⁻¹' B) := by
      ext x; exact ⟨by rintro ⟨⟨y, hy⟩, hyB, rfl⟩; exact ⟨hy, hyB⟩,
        by rintro ⟨hx, hxB⟩; exact ⟨⟨x, hx⟩, hxB, rfl⟩⟩
    have himgS : Subtype.val '' (e '' E) = S₀ ∩ ψ ⁻¹' B := by
      ext φ; constructor
      · rintro ⟨_, ⟨⟨x, hx⟩, hxB, rfl⟩, rfl⟩
        exact ⟨(e ⟨x, hx⟩).2, by
          simp only [mem_preimage, ψ, dif_pos (e ⟨x, hx⟩).2, e.symm_apply_apply]; exact hxB⟩
      · rintro ⟨hφ, hφB⟩
        simp only [mem_preimage, ψ, dif_pos hφ] at hφB
        exact ⟨⟨φ, hφ⟩, ⟨e.symm ⟨φ, hφ⟩, hφB, e.apply_symm_apply _⟩, rfl⟩
    have hEX : NullMeasurableSet (Subtype.val '' E) unitMeasure :=
      himgX ▸ hX₀_nm.inter (hB.preimage measurable_subtype_coe).nullMeasurableSet
    have hES : NullMeasurableSet (S₀ ∩ ψ ⁻¹' B) μ := himgS ▸ (hmeas E).mp hEX
    have hrest : NullMeasurableSet (S₀ᶜ ∩ ψ ⁻¹' B) μ :=
      NullMeasurableSet.of_null (measure_mono_null Set.inter_subset_left hS₀μ)
    have hun : ψ ⁻¹' B = (S₀ ∩ ψ ⁻¹' B) ∪ (S₀ᶜ ∩ ψ ⁻¹' B) := by
      ext φ; by_cases h : φ ∈ S₀ <;> simp [h]
    exact hun ▸ hES.union hrest
  obtain ⟨K₀, hK₀c, hK₀sub, hK₀compl, hK₀cont⟩ :=
    dyadic_lusin μ hS₀μ hψ_range hψ_nm hε
  obtain ⟨K, hKc, hKK₀, hKdiff, hKsupp⟩ := selfSupporting_core μ hK₀c
  have hKS₀ : K ⊆ S₀ := hKK₀.trans hK₀sub
  have hKcont : ContinuousOn ψ K := hK₀cont.mono hKK₀
  have hKcompl : μ Kᶜ ≤ ε := by
    have hsub : Kᶜ ⊆ K₀ᶜ ∪ (K₀ \ K) := fun φ hφ =>
      if h : φ ∈ K₀ then Or.inr ⟨h, hφ⟩ else Or.inl h
    calc μ Kᶜ ≤ μ K₀ᶜ + μ (K₀ \ K) := (measure_mono hsub).trans (measure_union_le _ _)
      _ = μ K₀ᶜ := by rw [hKdiff, add_zero]
      _ ≤ ε := hK₀compl
  have hKinj : Set.InjOn ψ K := fun φ₁ h₁ φ₂ h₂ heq => by
    simp only [ψ, dif_pos (hKS₀ h₁), dif_pos (hKS₀ h₂)] at heq
    have hsub : e.symm ⟨φ₁, hKS₀ h₁⟩ = e.symm ⟨φ₂, hKS₀ h₂⟩ :=
      Subtype.ext (Subtype.ext heq)
    exact congr_arg Subtype.val (e.symm.injective hsub)
  let T : Set ℝ := ψ '' K
  have hTc : IsCompact T := hKc.image_of_continuousOn hKcont
  let E : Set UnitInterval := Subtype.val ⁻¹' T
  have hEm : MeasurableSet E := hTc.isClosed.measurableSet.preimage measurable_subtype_coe
  have hEX₀ : E ⊆ X₀ := by
    rintro x ⟨φ, hφK, hφx⟩
    simp only [ψ, dif_pos (hKS₀ hφK)] at hφx
    have hx : x = (e.symm ⟨φ, hKS₀ hφK⟩).1 := Subtype.ext hφx.symm
    rw [hx]; exact (e.symm ⟨φ, hKS₀ hφK⟩).2
  have heE_eq : Subtype.val '' (e '' {x : X₀ | x.1 ∈ E}) = K := by
    ext φ; constructor
    · rintro ⟨_, ⟨⟨x, hx⟩, ⟨φ', hφ'K, hφ'x⟩, rfl⟩, rfl⟩
      simp only [ψ, dif_pos (hKS₀ hφ'K)] at hφ'x
      have hxeq : (⟨x, hx⟩ : X₀) = e.symm ⟨φ', hKS₀ hφ'K⟩ :=
        Subtype.ext (Subtype.ext hφ'x.symm)
      rw [hxeq, e.apply_symm_apply]; exact hφ'K
    · intro hφK
      refine ⟨⟨φ, hKS₀ hφK⟩, ⟨e.symm ⟨φ, hKS₀ hφK⟩, ?_, e.apply_symm_apply _⟩, rfl⟩
      exact ⟨φ, hφK, by simp [ψ, dif_pos (hKS₀ hφK)]⟩
  have himgE : Subtype.val '' ({x : X₀ | x.1 ∈ E} : Set X₀) = E := by
    ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx => ⟨⟨x, hEX₀ hx⟩, hx, rfl⟩⟩
  have hmE_eq : unitMeasure E = μ K := by
    have h := hmp {x : X₀ | x.1 ∈ E} (by rw [himgE]; exact hEm.nullMeasurableSet)
    change unitMeasure (Subtype.val '' {x : X₀ | x.1 ∈ E}) =
      μ (Subtype.val '' (e '' {x : X₀ | x.1 ∈ E})) at h
    rwa [himgE, heE_eq] at h
  have hmE_compl : unitMeasure Eᶜ ≤ ε := by
    have h1 : unitMeasure Eᶜ = 1 - unitMeasure E := by
      rw [prob_compl_eq_one_sub hEm]
    have h2 : μ Kᶜ = 1 - μ K := prob_compl_eq_one_sub hKc.isClosed.measurableSet
    rw [h1, hmE_eq, ← h2]; exact hKcompl
  -- Homeomorphism hHomeo : K ≃ₜ T
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let ψK : K ≃ T := Equiv.Set.imageOfInjOn ψ K hKinj
  have hψK_cont : Continuous ψK := Continuous.subtype_mk hKcont.domRestrict _
  let hHomeo : K ≃ₜ T := hψK_cont.homeoOfEquivCompactToT2
  -- Show Z = {h : Lp ℝ ⊤ unitMeasure | ∃ a ∈ A, ∀ᵐ x, h x = E.indicator a x} is separable
  let Z : Set (Lp ℝ ⊤ unitMeasure) :=
    {h : Lp ℝ ⊤ unitMeasure | ∃ a ∈ A, ∀ᵐ x ∂unitMeasure, h x = E.indicator a x}
  -- Measure transport of null subsets between E and K
  have hnull_iff : ∀ (P : UnitInterval → Prop) (Q : GelfandSpectrum unitMeasure A → Prop),
      (∀ᵐ x ∂unitMeasure, x ∈ E → (∃ hx : x ∈ X₀, (P x ↔ Q (e ⟨x, hx⟩).1))) →
      ((∀ᵐ x ∂unitMeasure, x ∈ E → P x) ↔ (∀ᵐ φ ∂μ, φ ∈ K → Q φ)) := by
    intro P Q hPQ
    let N : Set UnitInterval := {x | ¬ (x ∈ E → ∃ hx : x ∈ X₀, (P x ↔ Q (e ⟨x, hx⟩).1))}
    have hN0 : unitMeasure N = 0 := ae_iff.mp hPQ
    let B1 : Set X₀ := {x : X₀ | x.1 ∈ E ∧ x.1 ∉ N ∧ ¬ P x.1}
    have himg1 : Subtype.val '' B1 = {x | x ∈ E ∧ x ∉ N ∧ ¬ P x} := by
      ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
        fun hx => ⟨⟨x, hEX₀ hx.1⟩, hx, rfl⟩⟩
    have himg2 : Subtype.val '' (e '' B1) =
        {φ : GelfandSpectrum unitMeasure A | ∃ hφ : φ ∈ K, (e.symm ⟨φ, hKS₀ hφ⟩).1 ∉ N ∧ ¬ Q φ} := by
      ext φ; constructor
      · rintro ⟨_, ⟨x, ⟨hxE, hxN, hPx⟩, rfl⟩, rfl⟩
        have hφK : (e x).1 ∈ K := by
          rw [← heE_eq]; exact ⟨e x, ⟨x, hxE, rfl⟩, rfl⟩
        have hiff : P x.1 ↔ Q (e x).1 := by
          have : ¬ ¬ (x.1 ∈ E → ∃ hx : x.1 ∈ X₀, (P x.1 ↔ Q (e ⟨x.1, hx⟩).1)) := hxN
          push Not at this
          rcases this hxE with ⟨_, h⟩; exact h
        exact ⟨hφK, by simpa [e.symm_apply_apply] using hxN, fun hQ => hPx (hiff.mpr hQ)⟩
      · intro hφ
        rcases hφ with ⟨hφK, hxN, hQφ⟩
        let x := e.symm ⟨φ, hKS₀ hφK⟩
        have hxE : x.1 ∈ E := ⟨φ, hφK, by simp [x, ψ, dif_pos (hKS₀ hφK)]⟩
        have hiff : P x.1 ↔ Q φ := by
          have : ¬ ¬ (x.1 ∈ E → ∃ hx : x.1 ∈ X₀, (P x.1 ↔ Q (e ⟨x.1, hx⟩).1)) := hxN
          push Not at this
          rcases this hxE with ⟨hx, h⟩
          have heq : (e ⟨x.1, hx⟩).1 = φ := by
            have : (⟨x.1, hx⟩ : X₀) = x := Subtype.ext rfl
            rw [this, e.apply_symm_apply]
          rwa [heq] at h
        exact ⟨⟨φ, hKS₀ hφK⟩, ⟨x, ⟨hxE, hxN, fun hP => hQφ (hiff.mp hP)⟩,
          e.apply_symm_apply _⟩, rfl⟩
    -- Also image of N ∩ E in K has μ-measure 0
    let BN : Set X₀ := {x : X₀ | x.1 ∈ E ∧ x.1 ∈ N}
    have hBN_img : Subtype.val '' BN = E ∩ N := by
      ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx => ⟨⟨x, hEX₀ hx.1⟩, hx, rfl⟩⟩
    have hBN0 : unitMeasure (Subtype.val '' BN) = 0 :=
      hBN_img ▸ measure_mono_null Set.inter_subset_right hN0
    have hBN_nm : NullMeasurableSet (Subtype.val '' BN) unitMeasure :=
      NullMeasurableSet.of_null hBN0
    have hSN0 : μ (Subtype.val '' (e '' BN)) = 0 := by
      have h0 : unitMeasure (Subtype.val '' BN) = μ (Subtype.val '' (e '' BN)) := hmp BN hBN_nm
      exact h0.symm.trans hBN0
    constructor
    · intro hP
      have hB1_0 : unitMeasure (Subtype.val '' B1) = 0 := by
        rw [himg1]
        refine measure_mono_null (fun x hx => show ¬ (x ∈ E → P x) from fun h => hx.2.2 (h hx.1))
          (ae_iff.mp hP)
      have hS1_0 : μ (Subtype.val '' (e '' B1)) = 0 := by
        have h0 : unitMeasure (Subtype.val '' B1) = μ (Subtype.val '' (e '' B1)) :=
          hmp B1 (NullMeasurableSet.of_null hB1_0)
        exact h0.symm.trans hB1_0
      rw [ae_iff]
      refine measure_mono_null ?_ (measure_union_null hS1_0 hSN0)
      intro φ hφ
      push Not at hφ
      rcases hφ with ⟨hφK, hnQ⟩
      by_cases hxN : (e.symm ⟨φ, hKS₀ hφK⟩).1 ∈ N
      · right
        refine ⟨⟨φ, hKS₀ hφK⟩, ⟨e.symm ⟨φ, hKS₀ hφK⟩, ⟨?_, hxN⟩, e.apply_symm_apply _⟩, rfl⟩
        exact ⟨φ, hφK, by simp [ψ, dif_pos (hKS₀ hφK)]⟩
      · left; rw [himg2]; exact ⟨hφK, hxN, hnQ⟩
    · intro hQ
      have hS1_0 : μ (Subtype.val '' (e '' B1)) = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp hQ)
        rintro φ ⟨_, ⟨x, ⟨hxE, hxN, hPx⟩, rfl⟩, rfl⟩
        intro himp
        have hφK : (e x).1 ∈ K := by rw [← heE_eq]; exact ⟨e x, ⟨x, hxE, rfl⟩, rfl⟩
        have : ¬ ¬ (x.1 ∈ E → ∃ hx : x.1 ∈ X₀, (P x.1 ↔ Q (e ⟨x.1, hx⟩).1)) := hxN
        push Not at this
        rcases this hxE with ⟨_, hiff⟩
        exact hPx (hiff.mpr (himp hφK))
      have hB1_nm : NullMeasurableSet (Subtype.val '' B1) unitMeasure :=
        (hmeas B1).mpr (NullMeasurableSet.of_null hS1_0)
      have hB1_0 : unitMeasure (Subtype.val '' B1) = 0 := by
        have h0 : unitMeasure (Subtype.val '' B1) = μ (Subtype.val '' (e '' B1)) := hmp B1 hB1_nm
        exact h0.trans hS1_0
      rw [ae_iff]
      refine measure_mono_null ?_ (measure_union_null hB1_0 hN0)
      intro x hx
      push Not at hx
      by_cases hxN : x ∈ N
      · exact Or.inr hxN
      · left; rw [himg1]; exact ⟨hx.1, hxN, hx.2⟩
  have hTcomp : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  -- Norm identity: for any a ∈ A and h ∈ Lp ℝ ⊤ with h =ᵐ E.indicator a,
  -- ‖h‖ = ‖fun t : T => G.toFun ⟨a, ha⟩ (hHomeo.symm t)‖
  have hnorm_id : ∀ (a : Lp ℝ ⊤ unitMeasure) (ha : a ∈ A) (h : Lp ℝ ⊤ unitMeasure),
      (∀ᵐ x ∂unitMeasure, h x = E.indicator a x) →
      ‖h‖ = ‖(⟨fun t : T => G.toFun ⟨a, ha⟩ (hHomeo.symm t).1,
        (G.toFun ⟨a, ha⟩).continuous.comp
          (continuous_subtype_val.comp hHomeo.symm.continuous)⟩ : C(T, ℝ))‖ := by
    intro a ha h hhae
    set uT : C(T, ℝ) := ⟨fun t : T => G.toFun ⟨a, ha⟩ (hHomeo.symm t).1,
      (G.toFun ⟨a, ha⟩).continuous.comp (continuous_subtype_val.comp hHomeo.symm.continuous)⟩
    have hiff_c : ∀ c : ℝ, 0 ≤ c →
        ((∀ᵐ x ∂unitMeasure, ‖h x‖ ≤ c) ↔ (∀ φ ∈ K, |G.toFun ⟨a, ha⟩ φ| ≤ c)) := by
      intro c hc
      have h1 : (∀ᵐ x ∂unitMeasure, ‖h x‖ ≤ c) ↔ (∀ᵐ x ∂unitMeasure, x ∈ E → |a x| ≤ c) := by
        constructor
        · intro hh; filter_upwards [hh, hhae] with x k1 k2 hxE
          simpa [k2, indicator_of_mem hxE, Real.norm_eq_abs] using k1
        · intro hh; filter_upwards [hh, hhae] with x k1 k2
          rw [k2, Real.norm_eq_abs]
          by_cases hxE : x ∈ E
          · rw [indicator_of_mem hxE]; exact k1 hxE
          · simp [indicator_of_notMem hxE, hc]
      have h2 := hnull_iff (fun x => |a x| ≤ c) (fun φ => |G.toFun ⟨a, ha⟩ φ| ≤ c) (by
        filter_upwards [hae_inter a ha] with x ⟨hx, hax⟩ _
        exact ⟨hx, by rw [hax]⟩)
      rw [h1, h2]
      constructor
      · intro haeK φ hφK
        by_contra hgt
        have hlt : c < |G.toFun ⟨a, ha⟩ φ| := lt_of_not_ge hgt
        let U : Set (GelfandSpectrum unitMeasure A) := {φ' | c < |G.toFun ⟨a, ha⟩ φ'|}
        have hUo : IsOpen U := isOpen_lt continuous_const (continuous_abs.comp (G.toFun _).continuous)
        have hpos : 0 < μ (K ∩ U) := hKsupp U hUo ⟨φ, hφK, hlt⟩
        have hzero : μ (K ∩ U) = 0 := measure_mono_null
          (fun φ' ⟨h1', h2'⟩ => fun h : φ' ∈ K → |G.toFun ⟨a, ha⟩ φ'| ≤ c =>
            not_lt_of_ge (h h1') h2') (ae_iff.mp haeK)
        exact hpos.ne' hzero
      · intro hall; exact Eventually.of_forall hall
    refine le_antisymm ?_ ?_
    · refine lp_top_norm_le_of_ae unitMeasure (norm_nonneg uT) ?_
      refine (hiff_c ‖uT‖ (norm_nonneg uT)).mpr fun φ hφK => ?_
      have heq : G.toFun ⟨a, ha⟩ φ = uT (hHomeo ⟨φ, hφK⟩) := by
        simp [uT, hHomeo.symm_apply_apply]
      rw [heq, ← Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm uT _
    · by_cases hemp : IsEmpty T
      · rw [ContinuousMap.norm_le _ (norm_nonneg h)]; intro t; exact hemp.elim t
      · have : Nonempty T := not_isEmpty_iff.mp hemp
        rw [ContinuousMap.norm_eq_iSup_norm]
        refine ciSup_le fun t => ?_
        rw [Real.norm_eq_abs]
        exact ((hiff_c ‖h‖ (norm_nonneg h)).mp (ae_norm_le_lp_top unitMeasure h))
          (hHomeo.symm t).1 (hHomeo.symm t).2
  let pickA : Z → {a : Lp ℝ ⊤ unitMeasure // a ∈ A} :=
    fun z => ⟨z.2.choose, z.2.choose_spec.1⟩
  have hpick_ae : ∀ z : Z, ∀ᵐ x ∂unitMeasure, z.1 x = E.indicator (pickA z).1 x :=
    fun z => z.2.choose_spec.2
  let ι : Z → C(T, ℝ) := fun z =>
    ⟨fun t : T => G.toFun (pickA z) (hHomeo.symm t).1,
     (G.toFun (pickA z)).continuous.comp
       (continuous_subtype_val.comp hHomeo.symm.continuous)⟩
  have hiso_dist : ∀ z w : Z, dist z.1 w.1 = dist (ι z) (ι w) := fun z w => by
    rw [dist_eq_norm, dist_eq_norm]
    have hdiffA : (pickA z).1 - (pickA w).1 ∈ A :=
      sub_mem_A unitMeasure hA (pickA z).2 (pickA w).2
    have hdiff_ae : ∀ᵐ x ∂unitMeasure,
        (z.1 - w.1) x = E.indicator ((pickA z).1 - (pickA w).1) x := by
      filter_upwards [coeFn_sub' _ z.1 w.1, hpick_ae z, hpick_ae w,
        coeFn_sub' _ (pickA z).1 (pickA w).1] with x k1 k2 k3 k4
      rw [k1, k2, k3]
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, k4]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, sub_zero]
    rw [hnorm_id _ hdiffA (z.1 - w.1) hdiff_ae]
    congr 1; ext t
    have hsub_toFun : G.toFun ⟨(pickA z).1 - (pickA w).1, hdiffA⟩ =
        G.toFun (pickA z) - G.toFun (pickA w) := by
      have hneg := neg_mem_A unitMeasure hA (pickA w).2
      have h1 : G.toFun ⟨(pickA z).1 + -(pickA w).1,
          hA.2.2.1 _ (pickA z).2 _ hneg⟩ =
          G.toFun (pickA z) + G.toFun ⟨-(pickA w).1, hneg⟩ :=
        G.map_add (pickA z) ⟨-(pickA w).1, hneg⟩ _
      have h2 : G.toFun ⟨(-1 : ℝ) • (pickA w).1,
          hA.2.2.2.1 (-1) _ (pickA w).2⟩ = (-1 : ℝ) • G.toFun (pickA w) :=
        G.map_smul (-1) (pickA w) _
      have heq1 : (⟨(pickA z).1 - (pickA w).1, hdiffA⟩ : {a // a ∈ A}) =
          ⟨(pickA z).1 + -(pickA w).1, hA.2.2.1 _ (pickA z).2 _ hneg⟩ :=
        Subtype.ext (sub_eq_add_neg _ _)
      have heq2 : (⟨-(pickA w).1, hneg⟩ : {a // a ∈ A}) =
          ⟨(-1 : ℝ) • (pickA w).1, hA.2.2.2.1 (-1) _ (pickA w).2⟩ :=
        Subtype.ext (neg_one_smul ℝ _).symm
      rw [heq1, h1, heq2, h2, neg_one_smul, ← sub_eq_add_neg]
    simp [ι, hsub_toFun]
  exact ⟨E, hEm, hmE_compl, isSeparable_of_isometric_to_continuousMap_compact hTc ι hiso_dist⟩

/-- `A = Set.univ` is not locally norm-separable in `Lp ℝ ⊤ unitMeasure`. -/
lemma not_locallyNormSeparable_univ :
    ¬ IsLocallyNormSeparable unitMeasure (Set.univ : Set (Lp ℝ ⊤ unitMeasure)) := by
  intro hloc
  obtain ⟨E, hEm, hmEc, hsep⟩ := hloc (1 / 2 : ℝ≥0∞) (by norm_num)
  have hmE : (1 / 2 : ℝ) ≤ unitMeasure.real E := by
    have h1 : unitMeasure E + unitMeasure Eᶜ = 1 := by
      simpa using measure_add_measure_compl (μ := unitMeasure) hEm
    have h2 : (1 / 2 : ℝ≥0∞) ≤ unitMeasure E := by
      have : (1 : ℝ≥0∞) ≤ unitMeasure E + 1 / 2 := h1.symm.trans_le (add_le_add_right hmEc (unitMeasure E))
      have hsub := tsub_le_iff_right.mpr this
      rwa [show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by norm_num] at hsub
    have h3 := ENNReal.toReal_mono (measure_ne_top unitMeasure E) h2
    simpa [Measure.real] using h3
  let cut : ℝ → Set UnitInterval := fun t => {x : UnitInterval | x.1 ≤ t}
  have hcut_m : ∀ t, MeasurableSet (cut t) := fun _ =>
    measurableSet_le measurable_subtype_coe measurable_const
  let g : ℝ → ℝ := fun t => unitMeasure.real (E ∩ cut t)
  have hg0 : g 0 = 0 := by
    have hsub : Subtype.val '' (E ∩ cut 0) ⊆ {(0 : ℝ)} := by
      rintro _ ⟨x, ⟨_, hx0⟩, rfl⟩; exact mem_singleton_iff.mpr (le_antisymm hx0 x.2.1)
    have h0 : unitMeasure (E ∩ cut 0) = 0 := by
      rw [unitMeasure_apply (hEm.inter (hcut_m 0))]
      exact measure_mono_null hsub Real.volume_singleton
    simp [g, Measure.real, h0]
  have hg1 : (1 / 2 : ℝ) ≤ g 1 := by
    have heq : E ∩ cut 1 = E := Set.inter_eq_left.mpr fun x _ => x.2.2
    simpa [g, heq] using hmE
  have hg_mono : Monotone g := fun s t hst =>
    measureReal_mono (Set.inter_subset_inter_right E fun _ hx => hx.trans hst)
      (measure_ne_top _ _)
  have hg_lip : ∀ s t : ℝ, s ≤ t → g t - g s ≤ t - s := fun s t hst => by
    have hsub : E ∩ cut s ⊆ E ∩ cut t :=
      Set.inter_subset_inter_right E fun _ hx => hx.trans hst
    have hdiff : g t - g s = unitMeasure.real ((E ∩ cut t) \ (E ∩ cut s)) :=
      (measureReal_sdiff hsub (hEm.inter (hcut_m s))).symm
    rw [hdiff]
    have himg : Subtype.val '' ((E ∩ cut t) \ (E ∩ cut s)) ⊆ Ioc s t := by
      rintro _ ⟨x, ⟨⟨_, hxt⟩, hns⟩, rfl⟩
      exact ⟨lt_of_not_ge fun hxs => hns ⟨‹x ∈ E›, hxs⟩, hxt⟩
    have hmle : unitMeasure ((E ∩ cut t) \ (E ∩ cut s)) ≤ ENNReal.ofReal (t - s) := by
      rw [unitMeasure_apply ((hEm.inter (hcut_m t)).diff (hEm.inter (hcut_m s))),
        ← Real.volume_Ioc]
      exact measure_mono himg
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmle).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.mpr hst))
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    intro t _
    refine Metric.continuousWithinAt_iff.mpr fun δ hδ => ⟨δ, hδ, fun s _ hst => ?_⟩
    rw [Real.dist_eq] at hst ⊢
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr (hg_mono h)), neg_sub]
      exact (hg_lip s t h).trans_lt (lt_of_le_of_lt (neg_le_abs (s - t) |>.trans_eq' (by ring)) hst)
    · rw [abs_of_nonneg (sub_nonneg.mpr (hg_mono h))]
      exact (hg_lip t s h).trans_lt (lt_of_le_of_lt (le_abs_self (s - t)) hst)
  have hivt : ∀ r : Icc (0 : ℝ) (1 / 2), ∃ t ∈ Icc (0 : ℝ) 1, g t = r.1 := fun r =>
    intermediate_value_Icc zero_le_one hg_cont ⟨by rw [hg0]; exact r.2.1, r.2.2.trans hg1⟩
  choose tf htf_mem htf_eq using hivt
  let hf : Icc (0 : ℝ) (1 / 2) → Lp ℝ ⊤ unitMeasure :=
    fun r => lpInd unitMeasure (E ∩ cut (tf r)) (hEm.inter (hcut_m (tf r)))
  have hhf_mem : ∀ r, hf r ∈
      {h : Lp ℝ ⊤ unitMeasure |
        ∃ a ∈ (Set.univ : Set (Lp ℝ ⊤ unitMeasure)),
          ∀ᵐ x ∂unitMeasure, h x = E.indicator a x} := fun r => by
    refine ⟨hf r, Set.mem_univ _, ?_⟩
    filter_upwards [lpInd_ae unitMeasure (E ∩ cut (tf r)) (hEm.inter (hcut_m (tf r)))] with x hx
    by_cases hxE : x ∈ E
    · simp [indicator_of_mem hxE]
    · rw [indicator_of_notMem hxE, hx, indicator_of_notMem (fun h => hxE h.1)]
  have hhf_sep : ∀ r₁ r₂ : Icc (0 : ℝ) (1 / 2), r₁ ≠ r₂ → 1 ≤ dist (hf r₁) (hf r₂) := by
    intro r₁ r₂ hne
    wlog hlt : r₁.1 < r₂.1 generalizing r₁ r₂
    · have hgt : r₂.1 < r₁.1 := lt_of_le_of_ne (le_of_not_gt hlt)
        (fun h => hne (Subtype.ext h.symm))
      rw [dist_comm]; exact this r₂ r₁ hne.symm hgt
    have htlt : tf r₁ < tf r₂ := by
      by_contra hge
      have := hg_mono (le_of_not_gt hge)
      rw [htf_eq, htf_eq] at this; linarith
    let Dset : Set UnitInterval := (E ∩ cut (tf r₂)) \ (E ∩ cut (tf r₁))
    have hDpos : 0 < unitMeasure.real Dset := by
      have hsub : E ∩ cut (tf r₁) ⊆ E ∩ cut (tf r₂) :=
        Set.inter_subset_inter_right E fun _ hx => hx.trans htlt.le
      rw [measureReal_sdiff hsub (hEm.inter (hcut_m (tf r₁)))]
      change 0 < g (tf r₂) - g (tf r₁)
      rw [htf_eq, htf_eq]; linarith
    have hDm0 : unitMeasure Dset ≠ 0 := fun h0 => by simp [Measure.real, h0] at hDpos
    rw [dist_eq_norm]
    by_contra hlt1
    have hle : ‖hf r₁ - hf r₂‖ < 1 := lt_of_not_ge hlt1
    have hae : ∀ᵐ x ∂unitMeasure, x ∉ Dset := by
      filter_upwards [ae_norm_le_lp_top unitMeasure (hf r₁ - hf r₂),
        coeFn_sub' _ (hf r₁) (hf r₂),
        lpInd_ae unitMeasure (E ∩ cut (tf r₁)) (hEm.inter (hcut_m (tf r₁))),
        lpInd_ae unitMeasure (E ∩ cut (tf r₂)) (hEm.inter (hcut_m (tf r₂)))]
        with x k1 k2 k3 k4 hxD
      rw [k2, k3, k4, indicator_of_notMem hxD.2, indicator_of_mem hxD.1] at k1
      norm_num at k1
      linarith
    exact hDm0 (measure_mono_null (fun x hx => fun h : x ∈ Dset → False => h hx) (ae_iff.mp hae))
  rcases hsep with ⟨D, hDcnt, hDdense⟩
  have hpick : ∀ r : Icc (0 : ℝ) (1 / 2), ∃ d : D, dist (hf r) d.1 < 1 / 2 := fun r => by
    obtain ⟨d, hdD, hdist⟩ :=
      Metric.mem_closure_iff.mp (hDdense (hhf_mem r)) (1 / 2) (by norm_num)
    exact ⟨⟨d, hdD⟩, hdist⟩
  choose df hdf using hpick
  have hdf_inj : Function.Injective df := fun r₁ r₂ heq => by
    by_contra hne
    have h1 := hhf_sep r₁ r₂ hne
    have h2 : dist (hf r₁) (hf r₂) ≤ dist (hf r₁) (df r₁).1 + dist (df r₁).1 (hf r₂) :=
      dist_triangle _ _ _
    have hd1 : dist (hf r₁) (df r₁).1 < 1 / 2 := hdf r₁
    have hd2 : dist (df r₁).1 (hf r₂) < 1 / 2 := by rw [heq, dist_comm]; exact hdf r₂
    linarith
  have : Countable D := hDcnt.to_subtype
  have hcnt : (Icc (0 : ℝ) (1 / 2)).Countable :=
    Set.countable_coe_iff.mp (Function.Injective.countable hdf_inj)
  exact absurd hcnt ((fun hc => not_lt_of_ge (Cardinal.le_aleph0_iff_set_countable.mpr hc)
      (by rw [Cardinal.mk_Icc_real (by norm_num : (0 : ℝ) < 1 / 2)]; exact Cardinal.aleph0_lt_continuum)))

/-- Proof of `main.4`: continuous point separation does NOT imply natural isomorphism of the
completed probability spaces `(X, m.completion)` and `(S, μ.completion)`. -/
theorem not_forall_separatesPoints_completedIso :
    ¬ ∀ A : Set (Lp ℝ ⊤ unitMeasure),
        IsClosedRealSubalgebra unitMeasure A →
        SeparatesPointsContinuously unitMeasure A →
        ∀ μ, IsInducedGelfandMeasure unitMeasure A μ →
          AreNaturallyIsomorphicCompleted unitMeasure A μ := by
  intro hall
  let A : Set (Lp ℝ ⊤ unitMeasure) := Set.univ
  have hA : IsClosedRealSubalgebra unitMeasure A :=
    ⟨isClosed_univ, ⟨lpOne unitMeasure ℝ, Set.mem_univ _, lpOne_ae unitMeasure ℝ⟩,
     fun _ _ _ _ => Set.mem_univ _, fun _ _ _ => Set.mem_univ _,
     fun f _ g _ => ⟨lpMul unitMeasure f g, Set.mem_univ _, lpMul_ae unitMeasure f g⟩⟩
  have hsep : SeparatesPointsContinuously unitMeasure A := fun x y hxy => by
    let f : C(UnitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    refine ⟨f, ⟨ContinuousMap.toLp ⊤ unitMeasure ℝ f, Set.mem_univ _,
      ContinuousMap.coeFn_toLp (p := ⊤) (μ := unitMeasure) (𝕜 := ℝ) f⟩, fun h => hxy (Subtype.ext h)⟩
  obtain ⟨μ, hμ, _⟩ := existsUnique_inducedGelfandMeasure unitMeasure hA
  have hcomp := hall A hA hsep μ hμ
  exact not_locallyNormSeparable_univ
    (weakStarDense_and_locallySeparable_of_completedIso hA hμ hcomp).2

end CompletedForward

/-! ### Section 4: Weak-* dense ∧ locally separable ⇒ completed measure-space isomorphism
(`main.3.mpr`) and assembly of `main` -/

section CompletedBackward

open scoped ENNReal

/-- Every a.e. idempotent element of `Lp ℝ ⊤ ν` equals the indicator of a measurable set. -/
lemma idempotent_borel_set {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] (p : Lp ℝ ⊤ ν) (hidem : ∀ᵐ y ∂ν, p y * p y = p y) :
    ∃ (B : Set Y) (hB : MeasurableSet B), lpInd ν B hB = p := by
  let pm := (Lp.aestronglyMeasurable p).mk p
  have hpm_ae : p =ᵐ[ν] pm := (Lp.aestronglyMeasurable p).ae_eq_mk
  have hpm_m : Measurable pm := (Lp.aestronglyMeasurable p).stronglyMeasurable_mk.measurable
  let B : Set Y := {y | (1 / 2 : ℝ) < pm y}
  have hBm : MeasurableSet B := measurableSet_lt measurable_const hpm_m
  refine ⟨B, hBm, Lp.ext_iff.mpr ?_⟩
  filter_upwards [lpInd_ae ν B hBm, hpm_ae, hidem] with y k1 k2 k3
  rw [k1, k2]
  rw [k2] at k3
  have h01 : pm y = 0 ∨ pm y = 1 :=
    mul_eq_zero.mp (show pm y * (pm y - 1) = 0 by linarith) |>.imp id sub_eq_zero.mp
  rcases h01 with h0 | h1
  · have hnot : y ∉ B := by change ¬ (1 / 2 : ℝ) < pm y; rw [h0]; norm_num
    rw [indicator_of_notMem hnot, h0]
  · have hmem : y ∈ B := by change (1 / 2 : ℝ) < pm y; rw [h1]; norm_num
    rw [indicator_of_mem hmem, h1]

/-- Exhaust any Borel set `B` up to a `ν`-null set by pairwise disjoint self-supporting compact
subsets. -/
lemma exhaust_selfSupporting_compact {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] [ν.Regular]
    {B : Set Y} (hBm : MeasurableSet B) :
    ∃ K : ℕ → Set Y,
      (∀ r, IsCompact (K r)) ∧
      (∀ r, K r ⊆ B) ∧
      Pairwise (Function.onFun Disjoint K) ∧
      (∀ r (U : Set Y), IsOpen U → (K r ∩ U).Nonempty → 0 < ν (K r ∩ U)) ∧
      ν (B \ ⋃ r, K r) = 0 := by
  have hstep : ∀ R : Set Y, MeasurableSet R →
      ∃ L : Set Y, IsCompact L ∧ L ⊆ R ∧
        (∀ U : Set Y, IsOpen U → (L ∩ U).Nonempty → 0 < ν (L ∩ U)) ∧
        ν (R \ L) ≤ ν R / 2 := fun R hRm => by
    by_cases hR0 : ν R = 0
    · refine ⟨∅, isCompact_empty, Set.empty_subset _, ?_, by simp [hR0]⟩
      intro _ _ hne; simp at hne
    · have hhalf_lt : ν R / 2 < ν R := ENNReal.half_lt_self hR0 (measure_ne_top ν R)
      obtain ⟨L₀, hL₀sub, hL₀c, hL₀gt⟩ := hRm.exists_lt_isCompact hhalf_lt
      obtain ⟨L, hLc, hLL₀, hLdiff, hLsupp⟩ := selfSupporting_core ν hL₀c
      have hLR : L ⊆ R := hLL₀.trans hL₀sub
      have hνL : ν L = ν L₀ := by
        have h1 : ν L₀ = ν L + ν (L₀ \ L) := by
          rw [← measure_union (disjoint_sdiff_self_right)
            (hL₀c.isClosed.measurableSet.diff hLc.isClosed.measurableSet),
            Set.union_sdiff_cancel hLL₀]
        rw [h1, hLdiff, add_zero]
      have hrem : ν (R \ L) ≤ ν R / 2 := by
        rw [measure_sdiff hLR hLc.isClosed.measurableSet.nullMeasurableSet (measure_ne_top ν L),
          hνL]
        refine tsub_le_iff_left.mpr ?_
        have hadd : ν R = ν R / 2 + ν R / 2 := (ENNReal.add_halves (ν R)).symm
        calc ν R = ν R / 2 + ν R / 2 := hadd
          _ ≤ ν R / 2 + ν L₀ := add_le_add_right hL₀gt.le _
          _ = ν L₀ + ν R / 2 := add_comm _ _
      exact ⟨L, hLc, hLR, hLsupp, hrem⟩
  choose nextL hnextC hnextSub hnextSupp hnextRem using
    fun (R : {S : Set Y // MeasurableSet S}) => hstep R.1 R.2
  -- Build cumulative remainder R r and piece K r simultaneously by recursion
  let rem : ℕ → {S : Set Y // MeasurableSet S} := fun r =>
    Nat.rec ⟨B, hBm⟩ (fun _ prev =>
      ⟨prev.1 \ nextL prev, prev.2.diff (hnextC prev).isClosed.measurableSet⟩) r
  let K : ℕ → Set Y := fun r => nextL (rem r)
  have hrem_sub : ∀ r, (rem (r + 1)).1 ⊆ (rem r).1 := fun _ => Set.sdiff_subset
  have hrem_anti : ∀ {r s}, r ≤ s → (rem s).1 ⊆ (rem r).1 := by
    intro r s hrs; induction hrs with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.sdiff_subset.trans ih
  have hrem_B : ∀ r, (rem r).1 ⊆ B := fun r => hrem_anti (Nat.zero_le r)
  have hKc : ∀ r, IsCompact (K r) := fun r => hnextC (rem r)
  have hKB : ∀ r, K r ⊆ B := fun r => (hnextSub (rem r)).trans (hrem_B r)
  have hKdisj : Pairwise (Function.onFun Disjoint K) := by
    intro r s hrs
    rw [Function.onFun, Set.disjoint_left]
    rcases lt_trichotomy r s with hlt | heq | hgt
    · intro y hyr hys
      have h1 : y ∈ (rem (r + 1)).1 := hrem_anti (Nat.succ_le_of_lt hlt) (hnextSub (rem s) hys)
      exact h1.2 hyr
    · exact absurd heq hrs
    · intro y hyr hys
      have h1 : y ∈ (rem (s + 1)).1 := hrem_anti (Nat.succ_le_of_lt hgt) (hnextSub (rem r) hyr)
      exact h1.2 hys
  have hrem_meas : ∀ r, ν (rem r).1 ≤ ((2 : ℝ≥0∞)⁻¹) ^ r := by
    intro r; induction r with
    | zero => rw [pow_zero]; exact (prob_le_one : ν B ≤ 1)
    | succ r ih =>
      calc ν (rem (r + 1)).1
          ≤ ν (rem r).1 / 2 := hnextRem (rem r)
        _ = ν (rem r).1 * (2 : ℝ≥0∞)⁻¹ := ENNReal.div_eq_inv_mul.trans (mul_comm _ _)
        _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ r * (2 : ℝ≥0∞)⁻¹ := mul_le_mul_left ih _
        _ = ((2 : ℝ≥0∞)⁻¹) ^ (r + 1) := (pow_succ _ _).symm
  have hdiff_sub : ∀ r, B \ ⋃ n, K n ⊆ (rem r).1 := by
    intro r; induction r with
    | zero => exact Set.sdiff_subset
    | succ r ih =>
      intro y hy
      exact ⟨ih hy, fun hKr => hy.2 (mem_iUnion.mpr ⟨r, hKr⟩)⟩
  have hnull : ν (B \ ⋃ n, K n) = 0 := by
    have hle : ∀ r, ν (B \ ⋃ n, K n) ≤ ((2 : ℝ≥0∞)⁻¹) ^ r :=
      fun r => (measure_mono (hdiff_sub r)).trans (hrem_meas r)
    have htend : Tendsto (fun r : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ r) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hle)
  exact ⟨K, hKc, hKB, hKdisj, fun r => hnextSupp (rem r), hnull⟩

/-- Exhaust any Borel set `X' ⊆ UnitInterval` up to a null set by pairwise disjoint compact sets
on each of which a countable sequence of `[-1, 1]`-valued measurable functions is simultaneously
continuous. -/
lemma exhaust_lusin_compact_seq {X' : Set UnitInterval} (hX'm : MeasurableSet X')
    (fn : ℕ → UnitInterval → ℝ) (hfn_m : ∀ n, Measurable (fn n))
    (hfn_bd : ∀ n x, fn n x ∈ Icc (-1 : ℝ) 1) :
    ∃ M : ℕ → Set UnitInterval,
      (∀ j, IsCompact (M j)) ∧
      (∀ j, M j ⊆ X') ∧
      Pairwise (Function.onFun Disjoint M) ∧
      (∀ j n, ContinuousOn (fn n) (M j)) ∧
      unitMeasure (X' \ ⋃ j, M j) = 0 := by
  let gn : ℕ → UnitInterval → ℝ := fun n x => (fn n x + 1) / 2
  have hgn_bd : ∀ n x, gn n x ∈ Icc (0 : ℝ) 1 := fun n x => by
    have h := hfn_bd n x; constructor <;> dsimp [gn] <;> linarith [h.1, h.2]
  have hgn_nm : ∀ n (B : Set ℝ), MeasurableSet B → NullMeasurableSet (gn n ⁻¹' B) unitMeasure :=
    fun n B hB => ((((hfn_m n).add measurable_const).div_const 2) hB).nullMeasurableSet
  have hstep : ∀ R : Set UnitInterval, MeasurableSet R →
      ∃ L : Set UnitInterval, IsCompact L ∧ L ⊆ R ∧
        (∀ n, ContinuousOn (fn n) L) ∧ unitMeasure (R \ L) ≤ unitMeasure R / 2 :=
    fun R hRm => by
      by_cases hR0 : unitMeasure R = 0
      · exact ⟨∅, isCompact_empty, Set.empty_subset _, fun _ => continuousOn_empty _,
          by simp [hR0]⟩
      · set δ : ℝ≥0∞ := unitMeasure R / 4
        have hδ : 0 < δ := ENNReal.div_pos hR0 (by norm_num)
        have h34_lt : unitMeasure R - δ < unitMeasure R :=
          ENNReal.sub_lt_self (measure_ne_top _ _) hR0 hδ.ne'
        obtain ⟨C₀, hC₀sub, hC₀c, hC₀gt⟩ := hRm.exists_lt_isCompact h34_lt
        have hRC₀ : unitMeasure (R \ C₀) ≤ δ := by
          rw [measure_sdiff hC₀sub hC₀c.isClosed.measurableSet.nullMeasurableSet
            (measure_ne_top _ _)]
          exact tsub_le_iff_left.mpr (tsub_le_iff_right.mp hC₀gt.le)
        have hδn : ∀ n : ℕ, 0 < δ / (2 : ℝ≥0∞) ^ (n + 1) := fun n =>
          ENNReal.div_pos hδ.ne' (ENNReal.pow_ne_top (by norm_num))
        choose Cn hCnc _ hCn_compl hCn_cont using fun n : ℕ =>
          dyadic_lusin unitMeasure (by simp : unitMeasure (Set.univ : Set UnitInterval)ᶜ = 0)
            (hgn_bd n) (hgn_nm n) (hδn n)
        let L : Set UnitInterval := C₀ ∩ ⋂ n : ℕ, Cn n
        have hLc : IsCompact L :=
          (hC₀c.isClosed.inter (isClosed_iInter fun n => (hCnc n).isClosed)).isCompact
        have hLR : L ⊆ R := Set.inter_subset_left.trans hC₀sub
        have hLcont : ∀ n, ContinuousOn (fn n) L := fun n => by
          have hg : ContinuousOn (gn n) L :=
            (hCn_cont n).mono (Set.inter_subset_right.trans (Set.iInter_subset Cn n))
          have hfeq : fn n = fun x => 2 * gn n x - 1 := by ext x; dsimp [gn]; ring
          rw [hfeq]
          exact (continuousOn_const.mul hg).sub continuousOn_const
        have hsub : R \ L ⊆ (R \ C₀) ∪ ⋃ n : ℕ, (Cn n)ᶜ := fun x ⟨hxR, hxL⟩ => by
          by_cases hxC : x ∈ C₀
          · right
            have : ¬ ∀ n, x ∈ Cn n := fun h => hxL ⟨hxC, mem_iInter.mpr h⟩
            push Not at this; rcases this with ⟨n, hn⟩; exact mem_iUnion.mpr ⟨n, hn⟩
          · exact Or.inl ⟨hxR, hxC⟩
        have htsum : (∑' n : ℕ, δ / (2 : ℝ≥0∞) ^ (n + 1)) = δ := by
          have hrw : ∀ n : ℕ, δ / (2 : ℝ≥0∞) ^ (n + 1) = (δ / 2) * ((2 : ℝ≥0∞)⁻¹) ^ n :=
            fun n => by
              rw [pow_succ, ENNReal.div_eq_inv_mul,
                ENNReal.mul_inv (Or.inl (pow_ne_zero n (by norm_num))) (Or.inl (by norm_num)),
                ENNReal.inv_pow, mul_assoc, mul_comm ((2 : ℝ≥0∞)⁻¹ ^ n),
                ← ENNReal.div_eq_inv_mul]
          simp_rw [hrw]
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, (show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num), inv_inv,
            ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
        have h2δ : δ + δ = unitMeasure R / 2 := by
          have h1 : δ = (unitMeasure R / 2) / 2 := by
            simp only [δ, ENNReal.div_eq_inv_mul, ← mul_assoc]
            congr 1
            rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          rw [h1, ENNReal.add_halves]
        have hrem : unitMeasure (R \ L) ≤ unitMeasure R / 2 :=
          calc unitMeasure (R \ L)
              ≤ unitMeasure (R \ C₀) + ∑' n, unitMeasure (Cn n)ᶜ :=
                (measure_mono hsub).trans ((measure_union_le _ _).trans
                  (add_le_add_right (measure_iUnion_le _) _))
            _ ≤ δ + ∑' n, (δ / (2 : ℝ≥0∞) ^ (n + 1)) :=
                add_le_add hRC₀ (ENNReal.tsum_le_tsum hCn_compl)
            _ = unitMeasure R / 2 := by rw [htsum, h2δ]
        exact ⟨L, hLc, hLR, hLcont, hrem⟩
  choose nextL hnextC hnextSub hnextCont hnextRem using
    fun (R : {S : Set UnitInterval // MeasurableSet S}) => hstep R.1 R.2
  let rem : ℕ → {S : Set UnitInterval // MeasurableSet S} := fun j =>
    Nat.rec ⟨X', hX'm⟩ (fun _ prev =>
      ⟨prev.1 \ nextL prev, prev.2.diff (hnextC prev).isClosed.measurableSet⟩) j
  let M : ℕ → Set UnitInterval := fun j => nextL (rem j)
  have hrem_anti : ∀ {i j}, i ≤ j → (rem j).1 ⊆ (rem i).1 := by
    intro i j hij; induction hij with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.sdiff_subset.trans ih
  have hMdisj : Pairwise (Function.onFun Disjoint M) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rcases lt_trichotomy i j with hlt | heq | hgt
    · intro x hxi hxj
      exact (hrem_anti (Nat.succ_le_of_lt hlt) (hnextSub (rem j) hxj)).2 hxi
    · exact absurd heq hij
    · intro x hxi hxj
      exact (hrem_anti (Nat.succ_le_of_lt hgt) (hnextSub (rem i) hxi)).2 hxj
  have hrem_le : ∀ j, unitMeasure (rem j).1 ≤ ((2 : ℝ≥0∞)⁻¹) ^ j := by
    intro j; induction j with
    | zero => rw [pow_zero]; exact (prob_le_one : unitMeasure X' ≤ 1)
    | succ j ih =>
      calc unitMeasure (rem (j + 1)).1
          ≤ unitMeasure (rem j).1 / 2 := hnextRem (rem j)
        _ = unitMeasure (rem j).1 * (2 : ℝ≥0∞)⁻¹ :=
            ENNReal.div_eq_inv_mul.trans (mul_comm _ _)
        _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ j * (2 : ℝ≥0∞)⁻¹ := mul_le_mul_left ih _
        _ = ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) := (pow_succ _ _).symm
  have hdiff_sub : ∀ j, X' \ ⋃ i, M i ⊆ (rem j).1 := by
    intro j; induction j with
    | zero => exact Set.sdiff_subset
    | succ j ih => exact fun x hx => ⟨ih hx, fun hMj => hx.2 (mem_iUnion.mpr ⟨j, hMj⟩)⟩
  have hnull : unitMeasure (X' \ ⋃ i, M i) = 0 := nonpos_iff_eq_zero.mp
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
      fun j => (measure_mono (hdiff_sub j)).trans (hrem_le j))
  exact ⟨M, fun j => hnextC (rem j),
    fun j => (hnextSub (rem j)).trans (hrem_anti (Nat.zero_le j)),
    hMdisj, fun j => hnextCont (rem j), hnull⟩

/-- Local Borel isomorphism between a single piece `E ⊆ Ek` (with `A|_{Ek}` norm-separable) and a
corresponding self-supporting compact set `K ⊆ Bk` in the Gelfand spectrum. -/
lemma measure_eq_of_subalgebra_eq {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (PAlg : Subalgebra ℝ C(Y, ℝ)) (htop : PAlg.topologicalClosure = ⊤)
    (ν₁ ν₂ : Measure Y) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [ν₁.Regular] [ν₂.Regular]
    (h1 : ν₁.real Set.univ ≤ 1) (h2 : ν₂.real Set.univ ≤ 1)
    (heq : ∀ p : C(Y, ℝ), p ∈ PAlg → ∫ q, p q ∂ν₁ = ∫ q, p q ∂ν₂) : ν₁ = ν₂ := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun uc => ?_
  let w := uc.toContinuousMap
  refine eq_of_abs_sub_nonpos (le_of_forall_pos_lt_add fun ε hε => ?_)
  rw [zero_add]
  have hw_cl : w ∈ closure (PAlg : Set C(Y, ℝ)) := by
    change w ∈ (PAlg.topologicalClosure : Set C(Y, ℝ)); rw [htop]; trivial
  obtain ⟨p, hpP, hdist⟩ := Metric.mem_closure_iff.mp hw_cl (ε / 3) (by positivity)
  rw [dist_eq_norm] at hdist
  have hbd : ∀ (ν : Measure Y) [IsFiniteMeasure ν], ν.real Set.univ ≤ 1 →
      |(∫ q, w q ∂ν) - (∫ q, p q ∂ν)| ≤ ε / 3 := fun ν _ hle1 => by
    have hiw : Integrable w ν :=
      w.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace w)
    have hip : Integrable p ν :=
      p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace p)
    rw [← integral_sub hiw hip]
    calc |∫ q, (w q - p q) ∂ν|
        ≤ ∫ q, ‖w q - p q‖ ∂ν := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Y, (ε / 3) ∂ν := integral_mono (hiw.sub hip).norm (integrable_const _)
          fun q => (ContinuousMap.norm_coe_le_norm (w - p) q).trans hdist.le
      _ = (ε / 3) * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ (ε / 3) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = ε / 3 := mul_one _
  have b1 := hbd ν₁ h1
  have b2 := hbd ν₂ h2
  rw [heq p hpP] at b1
  have a1 := abs_le.mp b1; have a2 := abs_le.mp b2
  have hlt : |(∫ q, w q ∂ν₁) - (∫ q, w q ∂ν₂)| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact hlt

lemma cube_rational_cut_null {A : Set (Lp ℝ ⊤ unitMeasure)}
    (hA : IsClosedRealSubalgebra unitMeasure A)
    {μ : Measure (GelfandSpectrum unitMeasure A)} [IsProbabilityMeasure μ]
    (hμ : IsInducedGelfandMeasure unitMeasure A μ)
    (Φ : Lp ℝ ⊤ unitMeasure ≃ₗᵢ[ℝ] Lp ℝ ⊤ μ)
    (hΦ_mul : ∀ f g h : Lp ℝ ⊤ unitMeasure, (∀ᵐ x ∂unitMeasure, h x = f x * g x) →
      ∀ᵐ φ ∂μ, Φ h φ = Φ f φ * Φ g φ)
    (hΦ_mul_eq : ∀ f g : Lp ℝ ⊤ unitMeasure, Φ (lpMul unitMeasure f g) = lpMul μ (Φ f) (Φ g))
    (hΦ_A : ∀ (a : Lp ℝ ⊤ unitMeasure) (ha : a ∈ A),
      ∀ᵐ φ ∂μ, Φ a φ = (CAlg.realGelfand (m := unitMeasure) hA).toFun ⟨a, ha⟩ φ)
    (hΦ_int : ∀ f : Lp ℝ ⊤ unitMeasure, ∫ φ, Φ f φ ∂μ = ∫ x, f x ∂unitMeasure)
    {E : Set UnitInterval} (hEm : MeasurableSet E)
    {K : Set (GelfandSpectrum unitMeasure A)} (hKc : IsCompact K) (hKm : MeasurableSet K)
    (hΦE : Φ (lpInd unitMeasure E hEm) = lpInd μ K hKm)
    {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] [MeasurableSpace Q] [BorelSpace Q]
    (fMap : UnitInterval → Q) (hfMap_m : Measurable fMap)
    (gMap : K → Q) (hgMap_cont : Continuous gMap) (hgMap_inj : Function.Injective gMap)
    (μK : Measure K) [IsFiniteMeasure μK]
    (hint_μK : ∀ (u : GelfandSpectrum unitMeasure A → ℝ), Measurable u →
      ∫ φ : K, u φ.1 ∂μK = ∫ φ in K, u φ ∂μ)
    (hν₂_fin : IsFiniteMeasure (Measure.map gMap μK))
    (hν₂_reg : (Measure.map gMap μK).Regular)
    (hν_eq : Measure.map fMap (unitMeasure.restrict E) = Measure.map gMap μK)
    (PAlg : Subalgebra ℝ C(Q, ℝ)) (hPAlg_top : PAlg.topologicalClosure = ⊤)
    (hPAlg_realize : ∀ p : C(Q, ℝ), p ∈ PAlg → ∃ (a : Lp ℝ ⊤ unitMeasure) (ha : a ∈ A),
      (∀ᵐ x ∂unitMeasure, a x = p (fMap x)) ∧
      (∀ φ : K, (CAlg.realGelfand (m := unitMeasure) hA).toFun ⟨a, ha⟩ φ.1 = p (gMap φ))) :
    ∀ q : ℚ, ∃ Bq : Set Q, MeasurableSet Bq ∧
      unitMeasure (symmDiff (E ∩ fMap ⁻¹' Bq) (E ∩ {x : UnitInterval | x.1 ≤ (q : ℝ)})) = 0 := by
  have := hμ.2.1
  let G := CAlg.realGelfand (m := unitMeasure) hA
  have := G.compactS; have := G.t2S
  let Rg : Set Q := Set.range gMap
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hRgc : IsCompact Rg := isCompact_range hgMap_cont
  let gHomeo : K ≃ₜ Rg := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective gMap hgMap_inj) (hgMap_cont.subtype_mk _)
  let ν₁ : Measure Q := Measure.map fMap (unitMeasure.restrict E)
  let ν₂ : Measure Q := Measure.map gMap μK
  have hrat_null : ∀ q : ℚ, ∃ Bq : Set Q, MeasurableSet Bq ∧
      unitMeasure (symmDiff (E ∩ fMap ⁻¹' Bq) (E ∩ {x : UnitInterval | x.1 ≤ (q : ℝ)})) = 0 := by
    intro q
    let Iq : Set UnitInterval := E ∩ {x : UnitInterval | x.1 ≤ (q : ℝ)}
    have hIqm : MeasurableSet Iq :=
      hEm.inter (measurableSet_le measurable_subtype_coe measurable_const)
    have hIq_idem : ∀ᵐ φ ∂μ,
        Φ (lpInd unitMeasure Iq hIqm) φ * Φ (lpInd unitMeasure Iq hIqm) φ =
          Φ (lpInd unitMeasure Iq hIqm) φ := by
      refine (hΦ_mul _ _ _ ?_).mono fun _ h => h.symm
      filter_upwards [lpInd_ae unitMeasure Iq hIqm] with x hx
      rw [hx]; by_cases h : x ∈ Iq <;> simp [h]
    obtain ⟨Dq0, hDq0m, hDq0_eq⟩ := idempotent_borel_set μ _ hIq_idem
    let Dq : Set (GelfandSpectrum unitMeasure A) := Dq0 ∩ K
    have hDqm : MeasurableSet Dq := hDq0m.inter hKm
    have hΦIq : Φ (lpInd unitMeasure Iq hIqm) = lpInd μ Dq hDqm := by
      have hprod : lpMul unitMeasure (lpInd unitMeasure Iq hIqm) (lpInd unitMeasure E hEm) =
          lpInd unitMeasure Iq hIqm := Lp.ext_iff.mpr (by
        filter_upwards [lpMul_ae unitMeasure (lpInd unitMeasure Iq hIqm) (lpInd unitMeasure E hEm),
          lpInd_ae unitMeasure Iq hIqm, lpInd_ae unitMeasure E hEm] with x k1 k2 k3
        rw [k1, k2, k3]
        by_cases hx : x ∈ Iq
        · simp [indicator_of_mem hx, indicator_of_mem hx.1]
        · simp [indicator_of_notMem hx])
      calc Φ (lpInd unitMeasure Iq hIqm)
          = Φ (lpMul unitMeasure (lpInd unitMeasure Iq hIqm) (lpInd unitMeasure E hEm)) :=
            congr_arg Φ hprod.symm
        _ = lpMul μ (lpInd μ Dq0 hDq0m) (lpInd μ K hKm) := by rw [hΦ_mul_eq, hDq0_eq, hΦE]
        _ = lpInd μ Dq hDqm := Lp.ext_iff.mpr (by
        filter_upwards [lpMul_ae μ (lpInd μ Dq0 hDq0m) (lpInd μ K hKm),
          lpInd_ae μ Dq0 hDq0m, lpInd_ae μ K hKm, lpInd_ae μ Dq hDqm] with φ k1 k2 k3 k4
        rw [k1, k2, k3, k4]
        by_cases h1 : φ ∈ Dq0 <;> by_cases h2 : φ ∈ K <;> simp [Dq, h1, h2])
    let DqK : Set K := Subtype.val ⁻¹' Dq
    have hDqKm : MeasurableSet DqK := hDqm.preimage measurable_subtype_coe
    let Bq : Set Q := Subtype.val '' (gHomeo '' DqK)
    have hBqm : MeasurableSet Bq :=
      MeasurableSet.subtype_image hRgc.isClosed.measurableSet
        ((gHomeo.measurableEmbedding.measurableSet_image).mpr hDqKm)
    have hg_pre_Bq : gMap ⁻¹' Bq = DqK := by
      ext φ; constructor
      · rintro ⟨_, ⟨φ', hφ', rfl⟩, heq⟩
        have : φ = φ' := hgMap_inj heq.symm
        rwa [this]
      · intro hφ; exact ⟨gHomeo φ, ⟨φ, hφ, rfl⟩, rfl⟩
    refine ⟨Bq, hBqm, ?_⟩
    -- Show ∫ x in E, (Bq.indicator 1 (fMap x) - Iq.indicator 1 x)^2 ∂unitMeasure = 0
    let diffFn : UnitInterval → ℝ := fun x =>
      (Bq.indicator (fun _ => (1 : ℝ)) (fMap x) - Iq.indicator (fun _ => (1 : ℝ)) x) ^ 2
    have hdiff_m : Measurable diffFn :=
      (((measurable_const.indicator hBqm).comp hfMap_m).sub
        (measurable_const.indicator hIqm)).pow_const 2
    have hdiff_int0 : ∫ x in E, diffFn x ∂unitMeasure = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
        (integral_nonneg fun _ => sq_nonneg _)
      rw [zero_add]
      set δ : ℝ := Real.sqrt (ε / 4)
      have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
      let indBq : Lp ℝ 2 ν₂ := indicatorConstLp 2 hBqm (measure_ne_top ν₂ Bq) (1 : ℝ)
      obtain ⟨w, hw⟩ := Metric.denseRange_iff.mp
        (ContinuousMap.toLp_denseRange (α := Q) (p := 2) ℝ ν₂ ℝ (by norm_num)) indBq (δ / 2) (half_pos hδ)
      rw [dist_eq_norm] at hw
      have hw_cl : w ∈ closure (PAlg : Set C(Q, ℝ)) := by
        change w ∈ (PAlg.topologicalClosure : Set C(Q, ℝ)); rw [hPAlg_top]; trivial
      obtain ⟨p, hpP, hpw⟩ := Metric.mem_closure_iff.mp hw_cl (δ / 2) (half_pos hδ)
      rw [dist_eq_norm] at hpw
      have hp_l2 : ∫ q, (Bq.indicator (fun _ => (1 : ℝ)) q - p q) ^ 2 ∂ν₂ ≤ δ ^ 2 := by
        have hpw_l2 : ‖ContinuousMap.toLp 2 ν₂ ℝ p - ContinuousMap.toLp 2 ν₂ ℝ w‖ ≤ δ / 2 := by
          -- direct L^2 bound since ν₂ univ ≤ 1
          have hsq : ‖ContinuousMap.toLp 2 ν₂ ℝ (p - w)‖ ^ 2 ≤ (δ / 2) ^ 2 := by
            have h1 := L2.inner_def (α := Q) (E := ℝ) (𝕜 := ℝ) (μ := ν₂)
              (ContinuousMap.toLp 2 ν₂ ℝ (p - w)) (ContinuousMap.toLp 2 ν₂ ℝ (p - w))
            rw [real_inner_self_eq_norm_sq] at h1
            rw [h1]
            have h2 : ∫ q, inner ℝ (ContinuousMap.toLp 2 ν₂ ℝ (p - w) q)
                (ContinuousMap.toLp 2 ν₂ ℝ (p - w) q) ∂ν₂ = ∫ q, (p q - w q) ^ 2 ∂ν₂ := by
              refine integral_congr_ae ?_
              filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν₂) (𝕜 := ℝ) (p - w)] with q hq
              rw [hq]; simp [sq]
            rw [h2]
            calc ∫ q, (p q - w q) ^ 2 ∂ν₂
                ≤ ∫ _ : Q, (δ / 2) ^ 2 ∂ν₂ := integral_mono
                  (((p.continuous.sub w.continuous).pow 2).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)) (integrable_const _)
                  fun q => sq_le_sq.mpr (by
                    rw [abs_of_pos (half_pos hδ), ← Real.norm_eq_abs]
                    exact (ContinuousMap.norm_coe_le_norm (p - w) q).trans
                      (by rw [norm_sub_rev]; exact hpw.le))
              _ = (δ / 2) ^ 2 * ν₂.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
              _ ≤ (δ / 2) ^ 2 * 1 := mul_le_mul_of_nonneg_left (by
                  have : ν₂.real Set.univ = ∫ φ in K, (1 : ℝ) ∂μ := by
                    rw [← hint_μK _ measurable_const, integral_const, smul_eq_mul, mul_one,
                      Measure.real, Measure.map_apply hgMap_cont.measurable MeasurableSet.univ,
                      Set.preimage_univ, Measure.real]
                  rw [this, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
                  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one) (sq_nonneg _)
              _ = (δ / 2) ^ 2 := mul_one _
          rw [← map_sub]
          exact nonneg_le_nonneg_of_sq_le_sq (half_pos hδ).le (by rwa [sq, sq] at hsq)
        have htri : ‖indBq - ContinuousMap.toLp 2 ν₂ ℝ p‖ ≤ δ := by
          have := norm_sub_le_norm_sub_add_norm_sub indBq
            (ContinuousMap.toLp 2 ν₂ ℝ w) (ContinuousMap.toLp 2 ν₂ ℝ p)
          have hpw' : ‖ContinuousMap.toLp 2 ν₂ ℝ w - ContinuousMap.toLp 2 ν₂ ℝ p‖ ≤ δ / 2 := by
            rw [norm_sub_rev]; exact hpw_l2
          have hw' : ‖indBq - ContinuousMap.toLp 2 ν₂ ℝ w‖ < δ / 2 := hw
          linarith
        have hsq : ‖indBq - ContinuousMap.toLp 2 ν₂ ℝ p‖ ^ 2 ≤ δ ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hδ])
        have hid := L2.inner_def (α := Q) (E := ℝ) (𝕜 := ℝ) (μ := ν₂)
          (indBq - ContinuousMap.toLp 2 ν₂ ℝ p) (indBq - ContinuousMap.toLp 2 ν₂ ℝ p)
        rw [real_inner_self_eq_norm_sq] at hid
        have hint_eq : ∫ q, (Bq.indicator (fun _ => (1 : ℝ)) q - p q) ^ 2 ∂ν₂ =
            ‖indBq - ContinuousMap.toLp 2 ν₂ ℝ p‖ ^ 2 := by
          rw [hid]; refine integral_congr_ae ?_
          filter_upwards [coeFn_sub' ν₂ indBq (ContinuousMap.toLp 2 ν₂ ℝ p),
            indicatorConstLp_coeFn (μ := ν₂) (p := 2) (hs := hBqm)
              (hμs := measure_ne_top ν₂ Bq) (c := (1 : ℝ)),
            ContinuousMap.coeFn_toLp (p := 2) (μ := ν₂) (𝕜 := ℝ) p] with q k1 k2 k3
          dsimp only [indBq] at k1; rw [k1, k2, k3]; simp [sq]
        rwa [hint_eq]
      obtain ⟨a, ha, hfa, hga⟩ := hPAlg_realize p hpP
      have he1 : ∫ x in E, (Bq.indicator (fun _ => (1 : ℝ)) (fMap x) - p (fMap x)) ^ 2
          ∂unitMeasure ≤ δ ^ 2 := by
        have hchg : ∫ x in E, (Bq.indicator (fun _ => (1 : ℝ)) (fMap x) - p (fMap x)) ^ 2
            ∂unitMeasure = ∫ q, (Bq.indicator (fun _ => (1 : ℝ)) q - p q) ^ 2 ∂ν₁ :=
          (integral_map hfMap_m.aemeasurable
            (((measurable_const.indicator hBqm).sub p.continuous.measurable).pow_const
              2).aestronglyMeasurable).symm
        rw [hchg]; change ∫ q, _ ∂Measure.map fMap (unitMeasure.restrict E) ≤ _
        rw [hν_eq]; exact hp_l2
      have he2 : ∫ x in E, (p (fMap x) - Iq.indicator (fun _ => (1 : ℝ)) x) ^ 2
          ∂unitMeasure ≤ δ ^ 2 := by
        let r : Lp ℝ ⊤ unitMeasure :=
          lpMul unitMeasure (lpInd unitMeasure E hEm) a - lpInd unitMeasure Iq hIqm
        have hl : ∫ x in E, (p (fMap x) - Iq.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂unitMeasure =
            ∫ x, lpMul unitMeasure r r x ∂unitMeasure := by
          rw [← integral_indicator hEm]
          refine integral_congr_ae ?_
          filter_upwards [lpMul_ae unitMeasure r r,
            coeFn_sub' unitMeasure (lpMul unitMeasure (lpInd unitMeasure E hEm) a)
              (lpInd unitMeasure Iq hIqm),
            lpMul_ae unitMeasure (lpInd unitMeasure E hEm) a,
            lpInd_ae unitMeasure E hEm, lpInd_ae unitMeasure Iq hIqm, hfa]
            with x k1 k2 k3 k4 k5 k6
          have k1' : lpMul unitMeasure r r x = r x * r x := k1
          rw [k1']; dsimp only [r]
          rw [k2, k3, k4, k5]
          by_cases hxE : x ∈ E
          · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxE, one_mul, k6, sq]
          · have hxI : x ∉ Iq := fun h => hxE h.1
            simp [indicator_of_notMem hxE, indicator_of_notMem hxI]
        have hr : ∫ x, lpMul unitMeasure r r x ∂unitMeasure =
            ∫ q, (Bq.indicator (fun _ => (1 : ℝ)) q - p q) ^ 2 ∂ν₂ := by
          rw [← hΦ_int]; dsimp only [r]; rw [hΦ_mul_eq, map_sub, hΦ_mul_eq, hΦE, hΦIq]
          have h1 : ∫ φ, lpMul μ (lpMul μ (lpInd μ K hKm) (Φ a) - lpInd μ Dq hDqm)
              (lpMul μ (lpInd μ K hKm) (Φ a) - lpInd μ Dq hDqm) φ ∂μ =
              ∫ φ in K, (Dq.indicator (fun _ => (1 : ℝ)) φ - G.toFun ⟨a, ha⟩ φ) ^ 2 ∂μ := by
            rw [← integral_indicator hKm]
            refine integral_congr_ae ?_
            filter_upwards [lpMul_ae μ (lpMul μ (lpInd μ K hKm) (Φ a) - lpInd μ Dq hDqm)
              (lpMul μ (lpInd μ K hKm) (Φ a) - lpInd μ Dq hDqm),
              coeFn_sub' μ (lpMul μ (lpInd μ K hKm) (Φ a)) (lpInd μ Dq hDqm),
              lpMul_ae μ (lpInd μ K hKm) (Φ a), lpInd_ae μ K hKm,
              lpInd_ae μ Dq hDqm, hΦ_A a ha] with φ k1 k2 k3 k4 k5 k6
            rw [k1, k2, k3, k4, k5, k6]
            by_cases hφK : φ ∈ K
            · rw [Set.indicator_of_mem hφK, Set.indicator_of_mem hφK, one_mul, sq]; ring
            · have hφD : φ ∉ Dq := fun h => hφK h.2
              simp [indicator_of_notMem hφK, indicator_of_notMem hφD]
          rw [h1, ← hint_μK (fun φ => (Dq.indicator (fun _ => (1 : ℝ)) φ - G.toFun ⟨a, ha⟩ φ) ^ 2)
            (((measurable_const.indicator hDqm).sub
              (G.toFun ⟨a, ha⟩).continuous.measurable).pow_const 2)]
          have hmap2 : ∫ q, (Bq.indicator (fun _ => (1 : ℝ)) q - p q) ^ 2 ∂ν₂ =
              ∫ φ, (Bq.indicator (fun _ => (1 : ℝ)) (gMap φ) - p (gMap φ)) ^ 2 ∂μK :=
            integral_map hgMap_cont.measurable.aemeasurable
              (((measurable_const.indicator hBqm).sub p.continuous.measurable).pow_const
                2).aestronglyMeasurable
          rw [hmap2]
          refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
          dsimp only [G]
          rw [hga φ]
          by_cases hφD : φ.1 ∈ Dq
          · have hφB : gMap φ ∈ Bq := by
              change φ ∈ gMap ⁻¹' Bq; rw [hg_pre_Bq]; exact hφD
            simp [indicator_of_mem hφD, indicator_of_mem hφB]
          · have hφB : gMap φ ∉ Bq := by
              change φ ∉ gMap ⁻¹' Bq; rw [hg_pre_Bq]; exact hφD
            simp [indicator_of_notMem hφD, indicator_of_notMem hφB]
        rw [hl, hr]; exact hp_l2
      -- (u - v)^2 ≤ 2 (u - p)^2 + 2 (p - v)^2
      have h1p : 0 ≤ 1 + ‖p‖ := add_nonneg zero_le_one (norm_nonneg p)
      have hbdd1 : IntegrableOn (fun x =>
          (Bq.indicator (fun _ => (1 : ℝ)) (fMap x) - p (fMap x)) ^ 2) E unitMeasure :=
        Integrable.integrableOn (Integrable.mono' (integrable_const ((1 + ‖p‖) ^ 2))
          ((((measurable_const.indicator hBqm).comp hfMap_m).sub
            (p.continuous.measurable.comp hfMap_m)).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            refine sq_le_sq.mpr ?_
            rw [abs_of_nonneg h1p]
            have h1 : |Bq.indicator (fun _ => (1 : ℝ)) (fMap x)| ≤ 1 := by
              by_cases h : fMap x ∈ Bq <;> simp [h]
            have h2 : |p (fMap x)| ≤ ‖p‖ := ContinuousMap.norm_coe_le_norm p (fMap x)
            exact (abs_sub _ _).trans (add_le_add h1 h2)))
      have hp1 : 0 ≤ ‖p‖ + 1 := add_nonneg (norm_nonneg p) zero_le_one
      have hbdd2 : IntegrableOn (fun x =>
          (p (fMap x) - Iq.indicator (fun _ => (1 : ℝ)) x) ^ 2) E unitMeasure :=
        Integrable.integrableOn (Integrable.mono' (integrable_const ((‖p‖ + 1) ^ 2))
          (((p.continuous.measurable.comp hfMap_m).sub
            (measurable_const.indicator hIqm)).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            refine sq_le_sq.mpr ?_
            rw [abs_of_nonneg hp1]
            have h1 : |p (fMap x)| ≤ ‖p‖ := ContinuousMap.norm_coe_le_norm p (fMap x)
            have h2 : |Iq.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
              by_cases h : x ∈ Iq <;> simp [h]
            exact (abs_sub _ _).trans (add_le_add h1 h2)))
      have hbdd0 : IntegrableOn diffFn E unitMeasure :=
        Integrable.integrableOn (Integrable.mono' (integrable_const (4 : ℝ))
          hdiff_m.aestronglyMeasurable (Eventually.of_forall fun x => by
            simp only [diffFn, Real.norm_of_nonneg (sq_nonneg _)]
            by_cases h1 : fMap x ∈ Bq <;> by_cases h2 : x ∈ Iq <;> simp [h1, h2] <;> norm_num))
      have h4δ : 4 * δ ^ 2 = ε := by
        simp only [δ, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ε / 4)]; ring
      calc ∫ x in E, diffFn x ∂unitMeasure
          ≤ ∫ x in E, (2 * (Bq.indicator (fun _ => (1 : ℝ)) (fMap x) - p (fMap x)) ^ 2 +
              2 * (p (fMap x) - Iq.indicator (fun _ => (1 : ℝ)) x) ^ 2) ∂unitMeasure :=
            integral_mono hbdd0 ((hbdd1.const_mul 2).add (hbdd2.const_mul 2)) fun x => by
              dsimp only [diffFn]
              nlinarith [sq_nonneg ((Bq.indicator (fun _ => (1 : ℝ)) (fMap x) - p (fMap x)) -
                (p (fMap x) - Iq.indicator (fun _ => (1 : ℝ)) x))]
        _ = 2 * (∫ x in E, (Bq.indicator (fun _ => (1 : ℝ)) (fMap x) - p (fMap x)) ^ 2
              ∂unitMeasure) +
            2 * (∫ x in E, (p (fMap x) - Iq.indicator (fun _ => (1 : ℝ)) x) ^ 2
              ∂unitMeasure) := by
            rw [integral_add (hbdd1.const_mul 2) (hbdd2.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * δ ^ 2 + 2 * δ ^ 2 := by linarith
        _ = ε := by linarith [h4δ]
    -- Convert zero integral of indicator-difference-squared to zero measure of symmetric diff
    have hbdd0 : IntegrableOn diffFn E unitMeasure :=
      Integrable.integrableOn (Integrable.mono' (integrable_const (4 : ℝ))
        hdiff_m.aestronglyMeasurable (Eventually.of_forall fun x => by
          simp only [diffFn, Real.norm_of_nonneg (sq_nonneg _)]
          by_cases h1 : fMap x ∈ Bq <;> by_cases h2 : x ∈ Iq <;> simp [h1, h2] <;> norm_num))
    have hae0 : ∀ᵐ x ∂(unitMeasure.restrict E), diffFn x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
        hbdd0).mp hdiff_int0
    rw [ae_restrict_iff' hEm] at hae0
    refine measure_mono_null ?_ (ae_iff.mp hae0)
    intro x hx h0
    rcases hx with ⟨⟨hxE, hxB⟩, hnI⟩ | ⟨hxI, hnEB⟩
    · have h := h0 hxE
      have hnI' : x ∉ Iq := hnI
      dsimp only [diffFn] at h
      have hxB' : fMap x ∈ Bq := hxB
      rw [Set.indicator_of_mem hxB', Set.indicator_of_notMem hnI'] at h; norm_num at h
    · have hxB : fMap x ∉ Bq := fun h => hnEB ⟨hxI.1, h⟩
      have hxI' : x ∈ Iq := hxI
      have h := h0 hxI.1
      dsimp only [diffFn] at h
      have hxB' : fMap x ∉ Bq := hxB
      rw [Set.indicator_of_notMem hxB', Set.indicator_of_mem hxI'] at h; norm_num at h
  exact hrat_null

lemma local_piece_borel_iso {A : Set (Lp ℝ ⊤ unitMeasure)}
    (hA : IsClosedRealSubalgebra unitMeasure A)
    {μ : Measure (GelfandSpectrum unitMeasure A)} [IsProbabilityMeasure μ]
    (hμ : IsInducedGelfandMeasure unitMeasure A μ)
    (Φ : Lp ℝ ⊤ unitMeasure ≃ₗᵢ[ℝ] Lp ℝ ⊤ μ)
    (hΦ_mul : ∀ f g h : Lp ℝ ⊤ unitMeasure, (∀ᵐ x ∂unitMeasure, h x = f x * g x) →
      ∀ᵐ φ ∂μ, Φ h φ = Φ f φ * Φ g φ)
    (hΦ_A : ∀ (a : Lp ℝ ⊤ unitMeasure) (ha : a ∈ A),
      ∀ᵐ φ ∂μ, Φ a φ = (CAlg.realGelfand (m := unitMeasure) hA).toFun ⟨a, ha⟩ φ)
    (hΦ_int : ∀ f : Lp ℝ ⊤ unitMeasure, ∫ φ, Φ f φ ∂μ = ∫ x, f x ∂unitMeasure)
    {Ek E : Set UnitInterval} (hEkm : MeasurableSet Ek) (hEm : MeasurableSet E) (hEEk : E ⊆ Ek)
    (hsep : TopologicalSpace.IsSeparable
      {h : Lp ℝ ⊤ unitMeasure | ∃ a ∈ A, ∀ᵐ x ∂unitMeasure, h x = Ek.indicator a x})
    {Bk K : Set (GelfandSpectrum unitMeasure A)} (hBkm : MeasurableSet Bk) (hKc : IsCompact K)
    (hKBk : K ⊆ Bk)
    (hKsupp : ∀ U : Set (GelfandSpectrum unitMeasure A), IsOpen U → (K ∩ U).Nonempty →
      0 < μ (K ∩ U))
    (hΦEk : Φ (lpInd unitMeasure Ek hEkm) = lpInd μ Bk hBkm)
    (hΦE : Φ (lpInd unitMeasure E hEm) = lpInd μ K hKc.isClosed.measurableSet) :
    ∃ (Xp : Set UnitInterval) (Sp : Set (GelfandSpectrum unitMeasure A)) (ep : Xp ≃ Sp),
      MeasurableSet Xp ∧ Xp ⊆ E ∧ unitMeasure (E \ Xp) = 0 ∧
      MeasurableSet Sp ∧ Sp ⊆ K ∧ μ (K \ Sp) = 0 ∧
      (∀ W : Set Xp, MeasurableSet (Subtype.val '' W) ↔
        MeasurableSet (Subtype.val '' (ep '' W))) ∧
      (∀ W : Set Xp, MeasurableSet (Subtype.val '' W) →
        unitMeasure (Subtype.val '' W) = μ (Subtype.val '' (ep '' W))) ∧
      (∀ (a : Lp ℝ ⊤ unitMeasure) (ha : a ∈ A),
        ∀ᵐ x ∂unitMeasure, ∀ hx : x ∈ Xp,
          a x = (CAlg.realGelfand (m := unitMeasure) hA).toFun ⟨a, ha⟩ (ep ⟨x, hx⟩).1) := by
  have := hμ.1
  have := hμ.2.1
  let G := CAlg.realGelfand (m := unitMeasure) hA
  have := G.compactS
  have := G.t2S
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hΦ_mul_eq : ∀ f g, Φ (lpMul unitMeasure f g) = lpMul μ (Φ f) (Φ g) := fun f g =>
    Lp.ext_iff.mpr (by
      filter_upwards [hΦ_mul f g (lpMul unitMeasure f g) (lpMul_ae unitMeasure f g),
        lpMul_ae μ (Φ f) (Φ g)] with φ k1 k2; rw [k1, k2])
  have hΦ_meas_eq : ∀ {S1 : Set UnitInterval} (hS1 : MeasurableSet S1)
      {S2 : Set (GelfandSpectrum unitMeasure A)} (hS2 : MeasurableSet S2),
      Φ (lpInd unitMeasure S1 hS1) = lpInd μ S2 hS2 → unitMeasure S1 = μ S2 :=
    fun {S1} hS1 {S2} hS2 heq => by
      have h := hΦ_int (lpInd unitMeasure S1 hS1)
      rw [heq, integral_congr_ae (lpInd_ae μ S2 hS2),
        integral_congr_ae (lpInd_ae unitMeasure S1 hS1),
        integral_indicator_const _ hS2, integral_indicator_const _ hS1] at h
      simp only [smul_eq_mul, mul_one, Measure.real] at h
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h.symm
  have hmE_μK : unitMeasure E = μ K := hΦ_meas_eq hEm hKm hΦE
  by_cases hKemp : K = ∅
  · have hmE0 : unitMeasure E = 0 := by simp [hmE_μK, hKemp]
    refine ⟨∅, ∅, Equiv.equivOfIsEmpty _ _, MeasurableSet.empty, Set.empty_subset _, by simp [hmE0],
      MeasurableSet.empty, Set.empty_subset _, by simp [hKemp],
      fun W => by simp [Set.eq_empty_of_isEmpty W],
      fun W _ => by simp [Set.eq_empty_of_isEmpty W],
      fun _ _ => Eventually.of_forall fun _ hx => False.elim hx⟩
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKemp
  -- Self-supporting sup bound on K from norm on Ek
  have hsup_K_le : ∀ (a : Lp ℝ ⊤ unitMeasure) (ha : a ∈ A) (φ : GelfandSpectrum unitMeasure A),
      φ ∈ K → |G.toFun ⟨a, ha⟩ φ| ≤ ‖lpMul unitMeasure (lpInd unitMeasure Ek hEkm) a‖ := by
    intro a ha φ hφK
    set C := ‖lpMul unitMeasure (lpInd unitMeasure Ek hEkm) a‖
    have hΦprod : Φ (lpMul unitMeasure (lpInd unitMeasure Ek hEkm) a) =
        lpMul μ (lpInd μ Bk hBkm) (Φ a) := by rw [hΦ_mul_eq, hΦEk]
    have hCeq : ‖lpMul μ (lpInd μ Bk hBkm) (Φ a)‖ = C := by
      rw [← hΦprod, Φ.norm_map]
    have hae : ∀ᵐ φ' ∂μ, φ' ∈ Bk → |G.toFun ⟨a, ha⟩ φ'| ≤ C := by
      filter_upwards [ae_norm_le_lp_top μ (lpMul μ (lpInd μ Bk hBkm) (Φ a)),
        lpMul_ae μ (lpInd μ Bk hBkm) (Φ a), lpInd_ae μ Bk hBkm, hΦ_A a ha]
        with φ' k1 k2 k3 k4 hφ'B
      rw [hCeq, k2, k3, indicator_of_mem hφ'B, one_mul, k4, Real.norm_eq_abs] at k1
      exact k1
    by_contra hgt
    have hlt : C < |G.toFun ⟨a, ha⟩ φ| := lt_of_not_ge hgt
    let U := {φ' : GelfandSpectrum unitMeasure A | C < |G.toFun ⟨a, ha⟩ φ'|}
    have hUo : IsOpen U :=
      isOpen_lt continuous_const (continuous_abs.comp (G.toFun ⟨a, ha⟩).continuous)
    have hpos : 0 < μ (K ∩ U) := hKsupp U hUo ⟨φ, hφK, hlt⟩
    have h0 : μ (K ∩ U) = 0 := measure_mono_null
      (fun φ' ⟨h1, h2⟩ => fun h : φ' ∈ Bk → _ ≤ _ => not_lt_of_ge (h (hKBk h1)) h2) (ae_iff.mp hae)
    exact hpos.ne' h0
  -- Extract countable sequence an : ℕ → A whose Ek-restrictions are dense in A|_{Ek}
  let ZEk : Set (Lp ℝ ⊤ unitMeasure) :=
    {h : Lp ℝ ⊤ unitMeasure | ∃ a ∈ A, ∀ᵐ x ∂unitMeasure, h x = Ek.indicator a x}
  have hmul_Ek_ae : ∀ a : Lp ℝ ⊤ unitMeasure,
      ∀ᵐ x ∂unitMeasure, lpMul unitMeasure (lpInd unitMeasure Ek hEkm) a x = Ek.indicator a x :=
    fun a => by
      filter_upwards [lpMul_ae unitMeasure (lpInd unitMeasure Ek hEkm) a,
        lpInd_ae unitMeasure Ek hEkm] with x k1 k2
      rw [k1, k2]; by_cases h : x ∈ Ek <;> simp [h]
  have hZEk_sep : TopologicalSpace.SeparableSpace ZEk := TopologicalSpace.IsSeparable.separableSpace hsep
  obtain ⟨D0, hD0cnt, hD0dense⟩ := TopologicalSpace.exists_countable_dense ZEk
  let D : Set (Lp ℝ ⊤ unitMeasure) := Subtype.val '' D0
  have hDcnt : D.Countable := hD0cnt.image _
  have hDsub : D ⊆ ZEk := by rintro _ ⟨d, _, rfl⟩; exact d.2
  have hDdense : ZEk ⊆ closure D := fun z hz => Metric.mem_closure_iff.mpr fun ε hε =>
    let ⟨d, hd0, hdε⟩ := Metric.mem_closure_iff.mp
      (hD0dense ⟨z, hz⟩) ε hε
    ⟨d.1, ⟨d, hd0, rfl⟩, hdε⟩
  have hDne : D.Nonempty := by
    have h0mem : (0 : Lp ℝ ⊤ unitMeasure) ∈ ZEk := ⟨0, zero_mem_A unitMeasure hA, by
      filter_upwards [coeFn_zero' unitMeasure ℝ ⊤] with x hx; rw [hx]; by_cases h : x ∈ Ek <;> simp [h]⟩
    obtain ⟨d, hd, _⟩ := Metric.mem_closure_iff.mp (hDdense h0mem) 1 zero_lt_one
    exact ⟨d, hd⟩
  obtain ⟨dseq, hdseq_range⟩ := hDcnt.exists_eq_range hDne
  have hdseq_A : ∀ n : ℕ, ∃ a ∈ A,
      ∀ᵐ x ∂unitMeasure, dseq n x = Ek.indicator a x := fun n =>
    hDsub (hdseq_range ▸ Set.mem_range_self n)
  choose an han_mem han_ae using hdseq_A
  have han_dense : ∀ (a : Lp ℝ ⊤ unitMeasure), a ∈ A → ∀ {δ : ℝ}, 0 < δ →
      ∃ n : ℕ, ‖lpMul unitMeasure (lpInd unitMeasure Ek hEkm) (a - an n)‖ < δ := by
    intro a ha δ hδ
    have hz : lpMul unitMeasure (lpInd unitMeasure Ek hEkm) a ∈ ZEk :=
      ⟨a, ha, hmul_Ek_ae a⟩
    obtain ⟨d, hdD, hdist⟩ := Metric.mem_closure_iff.mp (hDdense hz) δ hδ
    rw [hdseq_range] at hdD
    rcases hdD with ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    have heq : lpMul unitMeasure (lpInd unitMeasure Ek hEkm) a - dseq n =
        lpMul unitMeasure (lpInd unitMeasure Ek hEkm) (a - an n) := Lp.ext_iff.mpr (by
      filter_upwards [coeFn_sub' unitMeasure (lpMul unitMeasure (lpInd unitMeasure Ek hEkm) a)
        (dseq n), hmul_Ek_ae a, han_ae n, hmul_Ek_ae (a - an n),
        coeFn_sub' unitMeasure a (an n)] with x k1 k2 k3 k4 k5
      rw [k1, k2, k3, k4]
      by_cases hx : x ∈ Ek
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, k5]
      · simp [Set.indicator_of_notMem hx])
    rwa [dist_eq_norm, heq] at hdist
  -- Normalized sequence bn n ∈ A with ‖bn n‖ ≤ 1
  let scale : ℕ → ℝ := fun n => (1 + ‖an n‖)⁻¹
  have hscale_pos : ∀ n, 0 < scale n := fun n => inv_pos.mpr (by positivity)
  let bn : ℕ → Lp ℝ ⊤ unitMeasure := fun n => scale n • an n
  have hbn_mem : ∀ n, bn n ∈ A := fun n => hA.2.2.2.1 (scale n) (an n) (han_mem n)
  have hbn_norm : ∀ n, ‖bn n‖ ≤ 1 := fun n => by
    simp only [bn, norm_smul, Real.norm_of_nonneg (hscale_pos n).le, scale]
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [norm_nonneg (an n)]
  -- Tychonoff cube Q = ℕ → Icc (-1 : ℝ) 1
  let I1 : Type := Icc (-1 : ℝ) 1
  let Q : Type := ℕ → I1
  -- Continuous injective map gMap : K → Q
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hGbn_bd : ∀ n (φ : GelfandSpectrum unitMeasure A),
      G.toFun ⟨bn n, hbn_mem n⟩ φ ∈ Icc (-1 : ℝ) 1 := fun n φ =>
    abs_le.mp (((ContinuousMap.norm_coe_le_norm _ φ).trans
      (G.norm_eq ⟨bn n, hbn_mem n⟩).le).trans (hbn_norm n))
  let gMap : K → Q := fun φ n => ⟨G.toFun ⟨bn n, hbn_mem n⟩ φ.1, hGbn_bd n φ.1⟩
  have hgMap_cont : Continuous gMap := continuous_pi fun n =>
    Continuous.subtype_mk ((G.toFun ⟨bn n, hbn_mem n⟩).continuous.comp continuous_subtype_val) _
  have hgMap_inj : Function.Injective gMap := fun φ₁ φ₂ heq => by
    by_contra hne
    have hne1 : φ₁.1 ≠ φ₂.1 := fun h => hne (Subtype.ext h)
    obtain ⟨u, hu0, hu1, _⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton : IsClosed {φ₁.1}) (isClosed_singleton : IsClosed {φ₂.1})
      (Set.disjoint_singleton.mpr hne1)
    let a := G.invFun u
    obtain ⟨n, hn⟩ := han_dense a.1 a.2 (δ := 1 / 3) (by norm_num)
    have hsubA := sub_mem_A unitMeasure hA a.2 (han_mem n)
    have hGsub : ∀ φ, G.toFun ⟨a.1 - an n, hsubA⟩ φ =
        u φ - G.toFun ⟨an n, han_mem n⟩ φ := fun φ => by
      have hneg := neg_mem_A unitMeasure hA (han_mem n)
      have heq1 : (⟨a.1 - an n, hsubA⟩ : {z // z ∈ A}) =
          ⟨a.1 + -an n, hA.2.2.1 _ a.2 _ hneg⟩ := Subtype.ext (sub_eq_add_neg _ _)
      have heq2 : (⟨-an n, hneg⟩ : {z // z ∈ A}) =
          ⟨(-1 : ℝ) • an n, hA.2.2.2.1 (-1) _ (han_mem n)⟩ :=
        Subtype.ext (neg_one_smul ℝ _).symm
      rw [heq1, G.map_add a ⟨-an n, hneg⟩, ContinuousMap.add_apply, G.right_inv,
        heq2, G.map_smul (-1) ⟨an n, han_mem n⟩]
      simp [sub_eq_add_neg]
    have hb1 := (hsup_K_le _ hsubA φ₁.1 φ₁.2).trans_lt hn
    have hb2 := (hsup_K_le _ hsubA φ₂.1 φ₂.2).trans_lt hn
    rw [hGsub] at hb1 hb2
    have hu0' : u φ₁.1 = 0 := hu0 (mem_singleton _)
    have hu1' : u φ₂.1 = 1 := hu1 (mem_singleton _)
    rw [hu0', zero_sub, abs_neg] at hb1
    rw [hu1'] at hb2
    have hsame_b : G.toFun ⟨bn n, hbn_mem n⟩ φ₁.1 = G.toFun ⟨bn n, hbn_mem n⟩ φ₂.1 :=
      congr_arg Subtype.val (congr_fun heq n)
    have hbn_eq : ∀ φ, G.toFun ⟨bn n, hbn_mem n⟩ φ =
        scale n * G.toFun ⟨an n, han_mem n⟩ φ := fun φ => by
      change G.toFun ⟨scale n • an n, _⟩ φ = _
      rw [G.map_smul (scale n) ⟨an n, han_mem n⟩]; rfl
    rw [hbn_eq, hbn_eq] at hsame_b
    have hsame_a : G.toFun ⟨an n, han_mem n⟩ φ₁.1 = G.toFun ⟨an n, han_mem n⟩ φ₂.1 :=
      mul_left_cancel₀ (hscale_pos n).ne' hsame_b
    linarith [(abs_lt.mp hb1).2, (abs_lt.mp hb2).2]
  let Rg : Set Q := Set.range gMap
  have hRgc : IsCompact Rg := isCompact_range hgMap_cont
  let gEquiv : K ≃ Rg := Equiv.ofInjective gMap hgMap_inj
  have hgEquiv_cont : Continuous gEquiv := Continuous.subtype_mk hgMap_cont _
  let gHomeo : K ≃ₜ Rg := hgEquiv_cont.homeoOfEquivCompactToT2
  -- Measurable representatives fn n and fMap : UnitInterval → Q
  let fn : ℕ → UnitInterval → ℝ := fun n x =>
    max (-1) (min 1 ((Lp.aestronglyMeasurable (bn n)).mk (bn n) x))
  have hfn_m : ∀ n, Measurable (fn n) := fun n =>
    measurable_const.max (measurable_const.min
      (Lp.aestronglyMeasurable (bn n)).stronglyMeasurable_mk.measurable)
  have hfn_bd : ∀ n x, fn n x ∈ Icc (-1 : ℝ) 1 := fun n x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hfn_ae : ∀ n, ∀ᵐ x ∂unitMeasure, bn n x = fn n x := fun n => by
    filter_upwards [(Lp.aestronglyMeasurable (bn n)).ae_eq_mk,
      ae_norm_le_lp_top unitMeasure (bn n)] with x k1 k2
    have hbd := abs_le.mp (by simpa [Real.norm_eq_abs] using k2.trans (hbn_norm n))
    simp only [fn, ← k1, min_eq_right hbd.2, max_eq_right hbd.1]
  let fMap : UnitInterval → Q := fun x n => ⟨fn n x, hfn_bd n x⟩
  have hfMap_m : Measurable fMap :=
    measurable_pi_lambda _ fun n => (hfn_m n).subtype_mk
  -- Compare pushforward finite Borel measures ν₁ and ν₂ on compact metrizable Q
  let μK : Measure K := Measure.comap Subtype.val μ
  have hμK_apply : ∀ s : Set K, MeasurableSet s → μK s = μ (Subtype.val '' s) := fun s hs =>
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ ht => MeasurableSet.subtype_image hKm ht) μ hs
  let ν₁ : Measure Q := (unitMeasure.restrict E).map fMap
  let ν₂ : Measure Q := μK.map gMap
  have hfin_μK : IsFiniteMeasure μK := ⟨by
    rw [hμK_apply Set.univ MeasurableSet.univ, Subtype.coe_image_univ]
    exact measure_lt_top μ K⟩
  have hfin_ν₁ : IsFiniteMeasure ν₁ := by
    refine ⟨?_⟩
    rw [Measure.map_apply hfMap_m MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    exact measure_lt_top _ _
  have hfin_ν₂ : IsFiniteMeasure ν₂ := ⟨by
    rw [Measure.map_apply hgMap_cont.measurable MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top μK _⟩
  have hreg_ν₁ : ν₁.Regular := inferInstance
  have hreg_ν₂ : ν₂.Regular := inferInstance
  -- Polynomial coordinate subalgebra PAlg ⊆ C(Q, ℝ) (dense by Stone-Weierstrass)
  let coord : ℕ → C(Q, ℝ) := fun n =>
    ⟨fun q => (q n).1, continuous_subtype_val.comp (continuous_apply n)⟩
  let PAlg : Subalgebra ℝ C(Q, ℝ) := Algebra.adjoin ℝ (Set.range coord)
  have hPAlg_sep : PAlg.SeparatesPoints := fun q₁ q₂ hne => by
    have : ∃ n, q₁ n ≠ q₂ n := by by_contra hall; push Not at hall; exact hne (funext hall)
    rcases this with ⟨n, hn⟩
    exact ⟨coord n, ⟨coord n, Algebra.subset_adjoin (Set.mem_range_self n), rfl⟩,
      fun h => hn (Subtype.ext h)⟩
  have hPAlg_top : PAlg.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints PAlg hPAlg_sep
  have hPAlg_realize : ∀ p : C(Q, ℝ), p ∈ PAlg →
      ∃ (a : Lp ℝ ⊤ unitMeasure) (ha : a ∈ A),
        (∀ᵐ x ∂unitMeasure, a x = p (fMap x)) ∧
        (∀ φ : K, G.toFun ⟨a, ha⟩ φ.1 = p (gMap φ)) := fun p hp => by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨n, rfl⟩
      exact ⟨bn n, hbn_mem n, hfn_ae n, fun _ => rfl⟩
    · intro c
      have hcA := hA.2.2.2.1 c _ (lpOne_mem_A unitMeasure hA)
      refine ⟨c • lpOne unitMeasure ℝ, hcA, ?_, fun φ => ?_⟩
      · filter_upwards [coeFn_smul' unitMeasure c (lpOne unitMeasure ℝ),
          lpOne_ae unitMeasure ℝ] with x k1 k2
        rw [k1, k2, smul_eq_mul, mul_one]; rfl
      · rw [G.map_smul c ⟨lpOne unitMeasure ℝ, lpOne_mem_A unitMeasure hA⟩,
          G.map_one (lpOne_mem_A unitMeasure hA)]
        simp [Algebra.algebraMap_eq_smul_one]
    · rintro p₁ p₂ _ _ ⟨a₁, ha₁, hf₁, hg₁⟩ ⟨a₂, ha₂, hf₂, hg₂⟩
      refine ⟨a₁ + a₂, hA.2.2.1 _ ha₁ _ ha₂, ?_, fun φ => ?_⟩
      · filter_upwards [coeFn_add' unitMeasure a₁ a₂, hf₁, hf₂] with x k1 k2 k3
        rw [k1, k2, k3]; rfl
      · rw [G.map_add ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩]; exact congr_arg₂ (· + ·) (hg₁ φ) (hg₂ φ)
    · rintro p₁ p₂ _ _ ⟨a₁, ha₁, hf₁, hg₁⟩ ⟨a₂, ha₂, hf₂, hg₂⟩
      refine ⟨lpMul unitMeasure a₁ a₂, lpMul_mem_A unitMeasure hA ha₁ ha₂, ?_, fun φ => ?_⟩
      · filter_upwards [lpMul_ae unitMeasure a₁ a₂, hf₁, hf₂] with x k1 k2 k3
        rw [k1, k2, k3]; rfl
      · rw [G.map_mul ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩]; exact congr_arg₂ (· * ·) (hg₁ φ) (hg₂ φ)
  -- Integral over μK equals set integral over K in μ
  have hint_μK : ∀ u : GelfandSpectrum unitMeasure A → ℝ,
      Measurable u → ∫ φ : K, u φ.1 ∂μK = ∫ φ in K, u φ ∂μ := fun u hum => by
    have hmap : μK.map Subtype.val = μ.restrict K := by
      ext S hS
      rw [Measure.map_apply measurable_subtype_coe hS,
        hμK_apply _ (hS.preimage measurable_subtype_coe),
        Subtype.image_preimage_coe, Measure.restrict_apply hS, Set.inter_comm]
    rw [← hmap, integral_map measurable_subtype_coe.aemeasurable hum.aestronglyMeasurable]
  have hint_E_K : ∀ (a : Lp ℝ ⊤ unitMeasure) (ha : a ∈ A),
      ∫ x in E, a x ∂unitMeasure = ∫ φ in K, G.toFun ⟨a, ha⟩ φ ∂μ := fun a ha => by
    have h1 : ∫ x in E, a x ∂unitMeasure =
        ∫ x, lpMul unitMeasure (lpInd unitMeasure E hEm) a x ∂unitMeasure := by
      rw [← integral_indicator hEm]
      refine integral_congr_ae ?_
      filter_upwards [lpMul_ae unitMeasure (lpInd unitMeasure E hEm) a,
        lpInd_ae unitMeasure E hEm] with x k1 k2
      rw [k1, k2]; by_cases h : x ∈ E <;> simp [h]
    have h2 : ∫ φ in K, G.toFun ⟨a, ha⟩ φ ∂μ =
        ∫ φ, Φ (lpMul unitMeasure (lpInd unitMeasure E hEm) a) φ ∂μ := by
      rw [hΦ_mul_eq, hΦE, ← integral_indicator hKm]
      refine integral_congr_ae ?_
      filter_upwards [lpMul_ae μ (lpInd μ K hKm) (Φ a), lpInd_ae μ K hKm, hΦ_A a ha]
        with φ k1 k2 k3
      rw [k1, k2, k3]; by_cases h : φ ∈ K
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
    rw [h1, h2, hΦ_int]
  have hν_eq_PAlg : ∀ p : C(Q, ℝ), p ∈ PAlg → ∫ q, p q ∂ν₁ = ∫ q, p q ∂ν₂ := fun p hp => by
    obtain ⟨a, ha, hfa, hga⟩ := hPAlg_realize p hp
    have h1 : ∫ q, p q ∂ν₁ = ∫ x in E, a x ∂unitMeasure := by
      rw [integral_map hfMap_m.aemeasurable p.continuous.aestronglyMeasurable]
      exact setIntegral_congr_ae hEm (hfa.mono fun _ hx _ => hx.symm)
    have h2 : ∫ q, p q ∂ν₂ = ∫ φ in K, G.toFun ⟨a, ha⟩ φ ∂μ := by
      rw [integral_map hgMap_cont.measurable.aemeasurable p.continuous.aestronglyMeasurable,
        ← hint_μK (G.toFun ⟨a, ha⟩) (G.toFun ⟨a, ha⟩).continuous.measurable]
      exact integral_congr_ae (Eventually.of_forall fun φ => (hga φ).symm)
    rw [h1, h2, hint_E_K a ha]
  have hν₁_le : ν₁.real Set.univ ≤ 1 := by
    rw [Measure.real, Measure.map_apply hfMap_m MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hν₂_le : ν₂.real Set.univ ≤ 1 := by
    rw [Measure.real, Measure.map_apply hgMap_cont.measurable MeasurableSet.univ,
      Set.preimage_univ, hμK_apply Set.univ MeasurableSet.univ, Subtype.coe_image_univ]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hν_eq : ν₁ = ν₂ :=
    measure_eq_of_subalgebra_eq PAlg hPAlg_top ν₁ ν₂ hν₁_le hν₂_le hν_eq_PAlg
  have hrat_null := cube_rational_cut_null hA hμ Φ hΦ_mul hΦ_mul_eq hΦ_A hΦ_int
    hEm hKc hKm hΦE fMap hfMap_m gMap hgMap_cont hgMap_inj μK hint_μK inferInstance inferInstance hν_eq
    PAlg hPAlg_top hPAlg_realize
  choose Bq hBqm hBq_null using hrat_null
  let Nall : Set UnitInterval :=
    ⋃ q : ℚ, symmDiff (E ∩ fMap ⁻¹' Bq q) (E ∩ {x : UnitInterval | x.1 ≤ (q : ℝ)})
  have hNall_m : MeasurableSet Nall := MeasurableSet.iUnion fun q =>
    (hEm.inter (hBqm q |>.preimage hfMap_m)).symmDiff
      (hEm.inter (measurableSet_le measurable_subtype_coe measurable_const))
  have hNall_0 : unitMeasure Nall = 0 := measure_iUnion_null hBq_null
  let X' : Set UnitInterval := (E ∩ fMap ⁻¹' Rg) \ Nall
  have hX'm : MeasurableSet X' :=
    (hEm.inter (hRgc.isClosed.measurableSet.preimage hfMap_m)).diff hNall_m
  have hX'E : X' ⊆ E := Set.sdiff_subset.trans Set.inter_subset_left
  have hEX'_0 : unitMeasure (E \ X') = 0 := by
    have hRg_0 : unitMeasure (E \ fMap ⁻¹' Rg) = 0 := by
      have h1 : ν₁ Rgᶜ = 0 := by
        rw [hν_eq, Measure.map_apply hgMap_cont.measurable hRgc.isClosed.measurableSet.compl]
        have : gMap ⁻¹' Rgᶜ = ∅ := by ext φ; simp [Rg]
        simp [this]
      rw [Measure.map_apply hfMap_m hRgc.isClosed.measurableSet.compl,
        Measure.restrict_apply (hRgc.isClosed.measurableSet.compl.preimage hfMap_m)] at h1
      have : fMap ⁻¹' Rgᶜ ∩ E = E \ fMap ⁻¹' Rg := by ext x; exact and_comm
      rwa [this] at h1
    have hsub : E \ X' ⊆ (E \ fMap ⁻¹' Rg) ∪ Nall := fun x ⟨hxE, hxX'⟩ => by
      by_cases hxR : fMap x ∈ Rg
      · exact Or.inr (by by_contra hN; exact hxX' ⟨⟨hxE, hxR⟩, hN⟩)
      · exact Or.inl ⟨hxE, hxR⟩
    exact measure_mono_null hsub (measure_union_null hRg_0 hNall_0)
  have hX'_inj : Set.InjOn fMap X' := fun x₁ hx₁ x₂ hx₂ heq => by
    apply Subtype.ext
    refine le_antisymm ?_ ?_
    · by_contra hgt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_of_not_ge hgt)
      have hn1 : x₁ ∉ symmDiff (E ∩ fMap ⁻¹' Bq q) (E ∩ {x | x.1 ≤ (q : ℝ)}) :=
        fun h => hx₁.2 (mem_iUnion.mpr ⟨q, h⟩)
      have hn2 : x₂ ∉ symmDiff (E ∩ fMap ⁻¹' Bq q) (E ∩ {x | x.1 ≤ (q : ℝ)}) :=
        fun h => hx₂.2 (mem_iUnion.mpr ⟨q, h⟩)
      have hx₂I : x₂ ∈ E ∩ {x | x.1 ≤ (q : ℝ)} := ⟨hX'E hx₂, hq1.le⟩
      have hx₂B : x₂ ∈ E ∩ fMap ⁻¹' Bq q := by
        by_contra h; exact hn2 (Or.inr ⟨hx₂I, h⟩)
      have hx₁B : x₁ ∈ E ∩ fMap ⁻¹' Bq q := ⟨hX'E hx₁, by change fMap x₁ ∈ Bq q; rw [heq]; exact hx₂B.2⟩
      have hx₁I : x₁ ∈ E ∩ {x | x.1 ≤ (q : ℝ)} := by
        by_contra h; exact hn1 (Or.inl ⟨hx₁B, h⟩)
      exact not_lt_of_ge hx₁I.2 hq2
    · by_contra hgt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_of_not_ge hgt)
      have hn1 : x₁ ∉ symmDiff (E ∩ fMap ⁻¹' Bq q) (E ∩ {x | x.1 ≤ (q : ℝ)}) :=
        fun h => hx₁.2 (mem_iUnion.mpr ⟨q, h⟩)
      have hn2 : x₂ ∉ symmDiff (E ∩ fMap ⁻¹' Bq q) (E ∩ {x | x.1 ≤ (q : ℝ)}) :=
        fun h => hx₂.2 (mem_iUnion.mpr ⟨q, h⟩)
      have hx₁I : x₁ ∈ E ∩ {x | x.1 ≤ (q : ℝ)} := ⟨hX'E hx₁, hq1.le⟩
      have hx₁B : x₁ ∈ E ∩ fMap ⁻¹' Bq q := by
        by_contra h; exact hn1 (Or.inr ⟨hx₁I, h⟩)
      have hx₂B : x₂ ∈ E ∩ fMap ⁻¹' Bq q := ⟨hX'E hx₂, by change fMap x₂ ∈ Bq q; rw [← heq]; exact hx₁B.2⟩
      have hx₂I : x₂ ∈ E ∩ {x | x.1 ≤ (q : ℝ)} := by
        by_contra h; exact hn2 (Or.inl ⟨hx₂B, h⟩)
      exact not_lt_of_ge hx₂I.2 hq2
  -- σ-compact Lusin exhaustion of X'
  obtain ⟨M, hMc, hMX', hMdisj, hMcont_n, hX'M_0⟩ :=
    exhaust_lusin_compact_seq hX'm fn hfn_m hfn_bd
  have hMcont : ∀ j, ContinuousOn fMap (M j) := fun j =>
    continuousOn_pi.mpr fun n => continuousOn_iff_continuous_domRestrict.mpr
      (Continuous.subtype_mk (hMcont_n j n).domRestrict fun x => hfn_bd n x.1)
  let Xp : Set UnitInterval := ⋃ j, M j
  have hXpm : MeasurableSet Xp := MeasurableSet.iUnion fun j => (hMc j).isClosed.measurableSet
  have hXpX' : Xp ⊆ X' := Set.iUnion_subset hMX'
  have hXpE : Xp ⊆ E := hXpX'.trans hX'E
  have hEXp_0 : unitMeasure (E \ Xp) = 0 :=
    measure_mono_null (fun x ⟨hxE, hxXp⟩ =>
      by by_cases hx : x ∈ X'; exacts [Or.inr ⟨hx, hxXp⟩, Or.inl ⟨hxE, hx⟩])
      (measure_union_null hEX'_0 hX'M_0)
  -- Map τ : Xp → K sending x ↦ gHomeo.symm ⟨fMap x.1, ...⟩
  have hfXp_Rg : ∀ x : UnitInterval, x ∈ Xp → fMap x ∈ Rg :=
    fun x hx => (hXpX' hx).1.2
  let τ : ∀ x : UnitInterval, x ∈ Xp → K := fun x hx => gHomeo.symm ⟨fMap x, hfXp_Rg x hx⟩
  have hgMap_τ : ∀ x (hx : x ∈ Xp), gMap (τ x hx) = fMap x := fun x hx =>
    congr_arg Subtype.val (gHomeo.apply_symm_apply ⟨fMap x, hfXp_Rg x hx⟩)
  have hτ_inj : ∀ x₁ (h₁ : x₁ ∈ Xp) x₂ (h₂ : x₂ ∈ Xp),
      (τ x₁ h₁).1 = (τ x₂ h₂).1 → x₁ = x₂ := fun x₁ h₁ x₂ h₂ heq =>
    hX'_inj (hXpX' h₁) (hXpX' h₂) (by
      rw [← hgMap_τ x₁ h₁, ← hgMap_τ x₂ h₂, Subtype.ext heq])
  let N : ℕ → Set (GelfandSpectrum unitMeasure A) := fun j =>
    Subtype.val '' (gHomeo.symm '' {q : Rg | q.1 ∈ fMap '' M j})
  have hNc : ∀ j, IsCompact (N j) := fun j => by
    have h1 : IsCompact (fMap '' M j) := (hMc j).image_of_continuousOn (hMcont j)
    have : CompactSpace Rg := isCompact_iff_compactSpace.mp hRgc
    have h2 : IsClosed {q : Rg | q.1 ∈ fMap '' M j} :=
      h1.isClosed.preimage continuous_subtype_val
    exact (h2.isCompact.image gHomeo.symm.continuous).image continuous_subtype_val
  let Sp : Set (GelfandSpectrum unitMeasure A) := ⋃ j, N j
  have hSpm : MeasurableSet Sp := MeasurableSet.iUnion fun j => (hNc j).isClosed.measurableSet
  have hSpK : Sp ⊆ K := Set.iUnion_subset fun j => by
    rintro _ ⟨φ, _, rfl⟩; exact φ.2
  have hτ_mem_N : ∀ j x (hxM : x ∈ M j),
      (τ x (mem_iUnion.mpr ⟨j, hxM⟩)).1 ∈ N j := fun j x hxM =>
    ⟨τ x (mem_iUnion.mpr ⟨j, hxM⟩),
     ⟨⟨fMap x, hfXp_Rg x (mem_iUnion.mpr ⟨j, hxM⟩)⟩, ⟨x, hxM, rfl⟩, rfl⟩, rfl⟩
  have hτ_surj : ∀ φ ∈ Sp, ∃ x, ∃ hx : x ∈ Xp, (τ x hx).1 = φ := by
    intro φ hφ
    obtain ⟨j, _, ⟨q, ⟨x, hxM, hxq⟩, rfl⟩, rfl⟩ := mem_iUnion.mp hφ
    refine ⟨x, mem_iUnion.mpr ⟨j, hxM⟩, ?_⟩
    dsimp only [τ]; exact congr_arg Subtype.val (congr_arg gHomeo.symm (Subtype.ext hxq))
  let ep : Xp ≃ Sp := Equiv.ofBijective
    (fun x => ⟨(τ x.1 x.2).1, by
      obtain ⟨j, hxj⟩ := mem_iUnion.mp x.2
      exact mem_iUnion.mpr ⟨j, hτ_mem_N j x.1 hxj⟩⟩)
    ⟨fun x₁ x₂ heq => Subtype.ext (hτ_inj x₁.1 x₁.2 x₂.1 x₂.2 (congr_arg (Subtype.val : Sp → _) heq)),
     fun y => by
       obtain ⟨x, hx, heq⟩ := hτ_surj y.1 y.2
       exact ⟨⟨x, hx⟩, Subtype.ext heq⟩⟩
  -- For any subset V ⊆ M j, ep acts via a homeomorphism M j ≃ₜ N j, and preserves measure!
  have hpiece_j : ∀ j (V : Set UnitInterval), V ⊆ M j →
      (MeasurableSet V ↔ MeasurableSet (Subtype.val '' (ep '' {x : Xp | x.1 ∈ V}))) ∧
      (MeasurableSet V →
        unitMeasure V = μ (Subtype.val '' (ep '' {x : Xp | x.1 ∈ V}))) := by
    intro j V hVM
    have : CompactSpace (M j) := isCompact_iff_compactSpace.mp (hMc j)
    let η : M j → N j := fun x =>
      ⟨(τ x.1 (mem_iUnion.mpr ⟨j, x.2⟩)).1, hτ_mem_N j x.1 x.2⟩
    have hη_cont : Continuous η := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_subtype_val.comp (gHomeo.symm.continuous.comp ?_)
      exact Continuous.subtype_mk (hMcont j).domRestrict _
    have hη_bij : Function.Bijective η :=
      ⟨fun x₁ x₂ heq => Subtype.ext (hτ_inj x₁.1 (mem_iUnion.mpr ⟨j, x₁.2⟩)
        x₂.1 (mem_iUnion.mpr ⟨j, x₂.2⟩) (congr_arg (Subtype.val : N j → _) heq)),
       fun y => by
         rcases y.2 with ⟨φ, ⟨q, ⟨x, hxM, hxq⟩, hqφ⟩, hφy⟩
         refine ⟨⟨x, hxM⟩, Subtype.ext ?_⟩
         dsimp only [η, τ]
         rw [← hφy, ← hqφ]
         exact congr_arg Subtype.val (congr_arg gHomeo.symm (Subtype.ext hxq))⟩
    let ηHomeo : M j ≃ₜ N j :=
      (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective η hη_bij) hη_cont)
    let VM : Set (M j) := Subtype.val ⁻¹' V
    have hVM_img : Subtype.val '' VM = V := Subtype.image_preimage_coe (M j) V ▸
      Set.inter_eq_right.mpr hVM
    have hep_img : Subtype.val '' (ep '' {x : Xp | x.1 ∈ V}) = Subtype.val '' (ηHomeo '' VM) := by
      ext φ; constructor
      · rintro ⟨_, ⟨⟨x, hxXp⟩, hxV, rfl⟩, rfl⟩
        exact ⟨ηHomeo ⟨x, hVM hxV⟩, ⟨⟨x, hVM hxV⟩, hxV, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨x, hxM⟩, hxV, rfl⟩, rfl⟩
        exact ⟨ep ⟨x, mem_iUnion.mpr ⟨j, hxM⟩⟩,
          ⟨⟨x, mem_iUnion.mpr ⟨j, hxM⟩⟩, hxV, rfl⟩, rfl⟩
    have hm_iff : MeasurableSet V ↔ MeasurableSet (Subtype.val '' (ηHomeo '' VM)) := by
      constructor
      · intro hVm
        have h1 : MeasurableSet VM := hVm.preimage measurable_subtype_coe
        have h2 : MeasurableSet (ηHomeo '' VM) :=
          (ηHomeo.measurableEmbedding.measurableSet_image).mpr h1
        exact MeasurableSet.subtype_image (hNc j).isClosed.measurableSet h2
      · intro hWm
        have h2 : MeasurableSet (ηHomeo '' VM) := by
          have : Subtype.val ⁻¹' (Subtype.val '' (ηHomeo '' VM)) = ηHomeo '' VM :=
            Set.preimage_image_eq _ Subtype.val_injective
          rw [← this]; exact hWm.preimage measurable_subtype_coe
        have h1 : MeasurableSet VM :=
          (ηHomeo.measurableEmbedding.measurableSet_image).mp h2
        have h3 := MeasurableSet.subtype_image (hMc j).isClosed.measurableSet h1
        rwa [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hVM] at h3
    rw [hep_img]
    refine ⟨hm_iff, fun hVm => ?_⟩
    -- Compute measure via fMap '' V and ν₁ = ν₂
    let W : Set (GelfandSpectrum unitMeasure A) := Subtype.val '' (ηHomeo '' VM)
    have hWm : MeasurableSet W := hm_iff.mp hVm
    let UQ : Set Q := fMap '' V
    have hUQ_eq : UQ = Subtype.val '' (gHomeo '' (Subtype.val ⁻¹' W)) := by
      ext q; constructor
      · rintro ⟨x, hxV, rfl⟩
        let φK : K := τ x (mem_iUnion.mpr ⟨j, hVM hxV⟩)
        have hφW : φK.1 ∈ W := ⟨ηHomeo ⟨x, hVM hxV⟩, ⟨⟨x, hVM hxV⟩, hxV, rfl⟩, rfl⟩
        exact ⟨gHomeo φK, ⟨φK, hφW, rfl⟩, hgMap_τ x (mem_iUnion.mpr ⟨j, hVM hxV⟩)⟩
      · rintro ⟨_, ⟨φK, ⟨_, ⟨⟨x, hxM⟩, hxV, rfl⟩, hφeq⟩, rfl⟩, rfl⟩
        have hφK_eq : φK = τ x (mem_iUnion.mpr ⟨j, hxM⟩) := Subtype.ext hφeq.symm
        exact ⟨x, hxV, by rw [hφK_eq]; exact (hgMap_τ x (mem_iUnion.mpr ⟨j, hxM⟩)).symm⟩
    have hUQm : MeasurableSet UQ := by
      rw [hUQ_eq]
      exact MeasurableSet.subtype_image hRgc.isClosed.measurableSet
        ((gHomeo.measurableEmbedding.measurableSet_image).mpr
          (hWm.preimage measurable_subtype_coe))
    have hν₁_UQ : ν₁ UQ = unitMeasure V := by
      rw [Measure.map_apply hfMap_m hUQm, Measure.restrict_apply (hUQm.preimage hfMap_m)]
      have hVE : V ⊆ fMap ⁻¹' UQ ∩ E := fun x hx =>
        ⟨⟨x, hx, rfl⟩, hXpE (mem_iUnion.mpr ⟨j, hVM hx⟩)⟩
      have hdiff_sub : (fMap ⁻¹' UQ ∩ E) \ V ⊆ E \ X' := by
        rintro x ⟨⟨⟨x', hx'V, heq⟩, hxE⟩, hxV⟩
        refine ⟨hxE, fun hxX' => hxV ?_⟩
        have : x = x' := hX'_inj hxX' (hMX' j (hVM hx'V)) heq.symm
        rwa [this]
      have hdiff0 : unitMeasure ((fMap ⁻¹' UQ ∩ E) \ V) = 0 :=
        measure_mono_null hdiff_sub hEX'_0
      have hun : fMap ⁻¹' UQ ∩ E = V ∪ ((fMap ⁻¹' UQ ∩ E) \ V) :=
        (Set.union_sdiff_cancel hVE).symm
      rw [hun, measure_union disjoint_sdiff_self_right
        ((hUQm.preimage hfMap_m |>.inter hEm).diff hVm), hdiff0, add_zero]
    have hν₂_UQ : ν₂ UQ = μ W := by
      rw [Measure.map_apply hgMap_cont.measurable hUQm]
      have hpre : gMap ⁻¹' UQ = Subtype.val ⁻¹' W := by
        rw [hUQ_eq]; ext φ; constructor
        · rintro ⟨_, ⟨φ', hφ'W, rfl⟩, heq⟩
          have : φ = φ' := hgMap_inj heq.symm
          rwa [this]
        · intro hφ; exact ⟨gHomeo φ, ⟨φ, hφ, rfl⟩, rfl⟩
      have hWK : W ⊆ K := by
        rintro _ ⟨y, _, rfl⟩; exact hSpK (mem_iUnion.mpr ⟨j, y.2⟩)
      rw [hpre, hμK_apply _ (hWm.preimage measurable_subtype_coe),
        Subtype.image_preimage_coe, Set.inter_eq_right.mpr hWK]
    rw [← hν₁_UQ, hν_eq, hν₂_UQ]
  have hNdisj : Pairwise (Function.onFun Disjoint N) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro φ hφi hφj
    rcases hφi with ⟨_, ⟨qi, ⟨xi, hxiM, hqxi⟩, rfl⟩, rfl⟩
    rcases hφj with ⟨_, ⟨qj, ⟨xj, hxjM, hqxj⟩, rfl⟩, heq⟩
    have hqeq : qi = qj := gHomeo.symm.injective (Subtype.ext heq.symm)
    have hfeq : fMap xi = fMap xj := by
      rw [hqxi, hqxj]; exact congr_arg Subtype.val hqeq
    have hxeq : xi = xj := hX'_inj (hMX' i hxiM) (hMX' j hxjM) hfeq
    exact Set.disjoint_left.mp (hMdisj hij) hxiM (hxeq ▸ hxjM)
  have hN_eq : ∀ j, Subtype.val '' (ep '' {x : Xp | x.1 ∈ M j}) = N j := fun j => by
    ext φ; constructor
    · rintro ⟨_, ⟨⟨x, _⟩, hxM, rfl⟩, rfl⟩; exact hτ_mem_N j x hxM
    · rintro ⟨_, ⟨q, ⟨x, hxM, hxq⟩, rfl⟩, rfl⟩
      refine ⟨ep ⟨x, mem_iUnion.mpr ⟨j, hxM⟩⟩,
        ⟨⟨x, mem_iUnion.mpr ⟨j, hxM⟩⟩, hxM, rfl⟩, ?_⟩
      change (τ x (mem_iUnion.mpr ⟨j, hxM⟩)).1 = _
      dsimp only [τ]; exact congr_arg Subtype.val (congr_arg gHomeo.symm (Subtype.ext hxq))
  have hmeas_W : ∀ W : Set Xp,
      MeasurableSet (Subtype.val '' W) ↔ MeasurableSet (Subtype.val '' (ep '' W)) := fun W => by
    have hdecompX : Subtype.val '' W = ⋃ j, ((Subtype.val '' W) ∩ M j) := by
      ext x; constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp w.2
        exact mem_iUnion.mpr ⟨j, ⟨w, hw, rfl⟩, hj⟩
      · intro hx; rcases mem_iUnion.mp hx with ⟨_, h, _⟩; exact h
    have hpart : ∀ j, {x : Xp | x.1 ∈ (Subtype.val '' W) ∩ M j} =
        W ∩ {x : Xp | x.1 ∈ M j} := fun j => by
      ext x; constructor
      · rintro ⟨⟨w, hw, hwx⟩, hxM⟩
        exact ⟨(show x = w from Subtype.ext hwx.symm) ▸ hw, hxM⟩
      · rintro ⟨hxW, hxM⟩; exact ⟨⟨x, hxW, rfl⟩, hxM⟩
    have hpartS : ∀ j, Subtype.val '' (ep '' {x : Xp | x.1 ∈ (Subtype.val '' W) ∩ M j}) =
        (Subtype.val '' (ep '' W)) ∩ N j := fun j => by
      rw [hpart j, Set.image_inter ep.injective, Set.image_inter Subtype.val_injective, hN_eq j]
    have hdecompS : Subtype.val '' (ep '' W) = ⋃ j, ((Subtype.val '' (ep '' W)) ∩ N j) := by
      ext φ; constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp y.2
        exact mem_iUnion.mpr ⟨j, ⟨y, hy, rfl⟩, hj⟩
      · intro hφ; rcases mem_iUnion.mp hφ with ⟨_, h, _⟩; exact h
    constructor
    · intro hWm
      rw [hdecompS]
      refine MeasurableSet.iUnion fun j => ?_
      rw [← hpartS j]
      exact ((hpiece_j j _ Set.inter_subset_right).1).mp
        (hWm.inter (hMc j).isClosed.measurableSet)
    · intro hSm
      rw [hdecompX]
      refine MeasurableSet.iUnion fun j => ?_
      refine ((hpiece_j j _ Set.inter_subset_right).1).mpr ?_
      rw [hpartS j]
      exact hSm.inter (hNc j).isClosed.measurableSet
  have hmp_W : ∀ W : Set Xp, MeasurableSet (Subtype.val '' W) →
      unitMeasure (Subtype.val '' W) = μ (Subtype.val '' (ep '' W)) := fun W hWm => by
    have hdecompX : Subtype.val '' W = ⋃ j, ((Subtype.val '' W) ∩ M j) := by
      ext x; constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp w.2
        exact mem_iUnion.mpr ⟨j, ⟨w, hw, rfl⟩, hj⟩
      · intro hx; rcases mem_iUnion.mp hx with ⟨_, h, _⟩; exact h
    have hpartS : ∀ j, Subtype.val '' (ep '' {x : Xp | x.1 ∈ (Subtype.val '' W) ∩ M j}) =
        (Subtype.val '' (ep '' W)) ∩ N j := fun j => by
      have hp : {x : Xp | x.1 ∈ (Subtype.val '' W) ∩ M j} = W ∩ {x : Xp | x.1 ∈ M j} := by
        ext x; exact ⟨fun ⟨⟨w, hw, hwx⟩, hxM⟩ => ⟨Subtype.ext hwx.symm ▸ hw, hxM⟩,
          fun ⟨hxW, hxM⟩ => ⟨⟨x, hxW, rfl⟩, hxM⟩⟩
      rw [hp, Set.image_inter ep.injective, Set.image_inter Subtype.val_injective, hN_eq j]
    have hdecompS : Subtype.val '' (ep '' W) = ⋃ j, ((Subtype.val '' (ep '' W)) ∩ N j) := by
      ext φ; constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp y.2
        exact mem_iUnion.mpr ⟨j, ⟨y, hy, rfl⟩, hj⟩
      · intro hφ; rcases mem_iUnion.mp hφ with ⟨_, h, _⟩; exact h
    have hSm := (hmeas_W W).mp hWm
    have hdisX : Pairwise (Function.onFun Disjoint fun j => (Subtype.val '' W) ∩ M j) :=
      fun i j hij => (hMdisj hij).mono Set.inter_subset_right Set.inter_subset_right
    have hdisS : Pairwise (Function.onFun Disjoint fun j => (Subtype.val '' (ep '' W)) ∩ N j) :=
      fun i j hij => (hNdisj hij).mono Set.inter_subset_right Set.inter_subset_right
    calc unitMeasure (Subtype.val '' W)
        = ∑' j, unitMeasure ((Subtype.val '' W) ∩ M j) := by
          conv_lhs => rw [hdecompX]
          exact measure_iUnion hdisX fun j => hWm.inter (hMc j).isClosed.measurableSet
      _ = ∑' j, μ ((Subtype.val '' (ep '' W)) ∩ N j) := by
          congr 1; ext j
          rw [← hpartS j]
          exact (hpiece_j j _ Set.inter_subset_right).2
            (hWm.inter (hMc j).isClosed.measurableSet)
      _ = μ (Subtype.val '' (ep '' W)) := by
          symm; conv_lhs => rw [hdecompS]
          exact measure_iUnion hdisS fun j => hSm.inter (hNc j).isClosed.measurableSet
  have hKSp_0 : μ (K \ Sp) = 0 := by
    have hμSp : μ Sp = unitMeasure Xp := by
      have h := hmp_W Set.univ (by simpa using hXpm)
      simpa [Set.image_univ, ep.range_eq_univ] using h.symm
    have hmXp : unitMeasure Xp = unitMeasure E := by
      have : unitMeasure E = unitMeasure Xp + unitMeasure (E \ Xp) := by
        rw [← measure_union disjoint_sdiff_self_right (hEm.diff hXpm), Set.union_sdiff_cancel hXpE]
      rw [this, hEXp_0, add_zero]
    rw [measure_sdiff hSpK hSpm.nullMeasurableSet (measure_ne_top _ _), hμSp, hmXp, hmE_μK,
      tsub_self]
  -- Pointwise a.e. intertwining for every a ∈ A
  have han_inter : ∀ n, ∀ᵐ x ∂unitMeasure, ∀ hx : x ∈ Xp,
      an n x = G.toFun ⟨an n, han_mem n⟩ (ep ⟨x, hx⟩).1 := fun n => by
    filter_upwards [hfn_ae n, coeFn_smul' unitMeasure (scale n) (an n)] with x k1 k2 hx
    have h1 : scale n * an n x = fn n x := by simpa [bn, k2] using k1
    have h2 : fn n x = G.toFun ⟨bn n, hbn_mem n⟩ (τ x hx).1 := by
      have hgf := congr_arg Subtype.val (congr_fun (hgMap_τ x hx) n)
      exact hgf.symm
    have h3 : G.toFun ⟨bn n, hbn_mem n⟩ (τ x hx).1 =
        scale n * G.toFun ⟨an n, han_mem n⟩ (τ x hx).1 := by
      change G.toFun ⟨scale n • an n, _⟩ _ = _
      rw [G.map_smul (scale n) ⟨an n, han_mem n⟩]; rfl
    exact mul_left_cancel₀ (hscale_pos n).ne' (h1.trans (h2.trans h3))
  have ha_inter : ∀ (a : Lp ℝ ⊤ unitMeasure) (ha : a ∈ A),
      ∀ᵐ x ∂unitMeasure, ∀ hx : x ∈ Xp, a x = G.toFun ⟨a, ha⟩ (ep ⟨x, hx⟩).1 := fun a ha => by
    have happrox : ∀ l : ℕ, ∀ᵐ x ∂unitMeasure, ∀ hx : x ∈ Xp,
        |a x - G.toFun ⟨a, ha⟩ (ep ⟨x, hx⟩).1| ≤ 2 / ((l : ℝ) + 1) := fun l => by
      set δ : ℝ := 1 / ((l : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      obtain ⟨n, hn⟩ := han_dense a ha hδ
      have hsubA := sub_mem_A unitMeasure hA ha (han_mem n)
      have hGsub : ∀ φ, G.toFun ⟨a - an n, hsubA⟩ φ =
          G.toFun ⟨a, ha⟩ φ - G.toFun ⟨an n, han_mem n⟩ φ := fun φ => by
        have hneg := neg_mem_A unitMeasure hA (han_mem n)
        have heq1 : (⟨a - an n, hsubA⟩ : {z // z ∈ A}) =
            ⟨a + -an n, hA.2.2.1 _ ha _ hneg⟩ := Subtype.ext (sub_eq_add_neg _ _)
        have heq2 : (⟨-an n, hneg⟩ : {z // z ∈ A}) =
            ⟨(-1 : ℝ) • an n, hA.2.2.2.1 (-1) _ (han_mem n)⟩ :=
          Subtype.ext (neg_one_smul ℝ _).symm
        rw [heq1, G.map_add ⟨a, ha⟩ ⟨-an n, hneg⟩, ContinuousMap.add_apply,
          heq2, G.map_smul (-1) ⟨an n, han_mem n⟩]
        simp [sub_eq_add_neg]
      filter_upwards [han_inter n,
        ae_norm_le_lp_top unitMeasure (lpMul unitMeasure (lpInd unitMeasure Ek hEkm) (a - an n)),
        hmul_Ek_ae (a - an n), coeFn_sub' unitMeasure a (an n)] with x k1 k2 k3 k4 hx
      have hxEk : x ∈ Ek := hEEk (hXpE hx)
      rw [k3, indicator_of_mem hxEk, k4, Real.norm_eq_abs] at k2
      have hd1 : |a x - an n x| ≤ δ := k2.trans hn.le
      have hφK : (ep ⟨x, hx⟩).1 ∈ K := hSpK (ep ⟨x, hx⟩).2
      have hd2 : |G.toFun ⟨a, ha⟩ (ep ⟨x, hx⟩).1 - G.toFun ⟨an n, han_mem n⟩ (ep ⟨x, hx⟩).1| ≤ δ := by
        rw [← hGsub]
        exact (hsup_K_le _ hsubA _ hφK).trans hn.le
      rw [k1 hx] at hd1
      have htri := abs_sub_le (a x) (G.toFun ⟨an n, han_mem n⟩ (ep ⟨x, hx⟩).1)
        (G.toFun ⟨a, ha⟩ (ep ⟨x, hx⟩).1)
      rw [abs_sub_comm (G.toFun ⟨an n, han_mem n⟩ _)] at htri
      have h2δ : δ + δ = 2 / ((l : ℝ) + 1) := by simp only [δ]; ring
      linarith
    filter_upwards [ae_all_iff.mpr happrox] with x hall hx
    refine sub_eq_zero.mp (abs_nonpos_iff.mp ?_)
    have htend : Tendsto (fun l : ℕ => 2 / ((l : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact ge_of_tendsto' htend (fun l => hall l hx)
  exact ⟨Xp, Sp, ep, hXpm, hXpE, hEXp_0, hSpm, hSpK, hKSp_0, hmeas_W, hmp_W, ha_inter⟩

/-- Backward direction of `main.3`: if `A` is weak-* dense and locally norm-separable, then
`(UnitInterval, unitMeasure.completion)` and `(GelfandSpectrum unitMeasure A, μ.completion)` are
naturally isomorphic. -/
lemma glue_borel_pieces_completedIso {A : Set (Lp ℝ ⊤ unitMeasure)}
    (hA : IsClosedRealSubalgebra unitMeasure A)
    {μ : Measure (GelfandSpectrum unitMeasure A)} [IsProbabilityMeasure μ]
    (Xp : ℕ × ℕ → Set UnitInterval) (Sp : ℕ × ℕ → Set (GelfandSpectrum unitMeasure A))
    (ep : ∀ p, Xp p ≃ Sp p)
    (hXpm : ∀ p, MeasurableSet (Xp p)) (hSpm : ∀ p, MeasurableSet (Sp p))
    (hXp_disj : Pairwise (Function.onFun Disjoint Xp))
    (hSp_disj : Pairwise (Function.onFun Disjoint Sp))
    (hmeas_p : ∀ p (W : Set (Xp p)),
      MeasurableSet (Subtype.val '' W) ↔ MeasurableSet (Subtype.val '' (ep p '' W)))
    (hmp_p : ∀ p (W : Set (Xp p)), MeasurableSet (Subtype.val '' W) →
      unitMeasure (Subtype.val '' W) = μ (Subtype.val '' (ep p '' W)))
    (hinter_p : ∀ p (a : Lp ℝ ⊤ unitMeasure) (ha : a ∈ A), ∀ᵐ x ∂unitMeasure,
      ∀ hx : x ∈ Xp p,
        a x = (CAlg.realGelfand (m := unitMeasure) hA).toFun ⟨a, ha⟩ (ep p ⟨x, hx⟩).1)
    (hX₀m : MeasurableSet (⋃ p, Xp p)) (hS₀m : MeasurableSet (⋃ p, Sp p))
    (hX₀_compl : unitMeasure (⋃ p, Xp p)ᶜ = 0) (hS₀_compl : μ (⋃ p, Sp p)ᶜ = 0) :
    AreNaturallyIsomorphicCompleted unitMeasure A μ := by
  let G := CAlg.realGelfand (m := unitMeasure) hA
  have := G.compactS
  have := G.t2S
  let X₀ : Set UnitInterval := ⋃ p, Xp p
  let S₀ : Set (GelfandSpectrum unitMeasure A) := ⋃ p, Sp p
  -- Glue bijections ep p : Xp p ≃ Sp p into e : X₀ ≃ S₀
  classical
  have hfindX : ∀ x : X₀, ∃! p : ℕ × ℕ, x.1 ∈ Xp p := fun x => by
    obtain ⟨p, hp⟩ := mem_iUnion.mp x.2
    exact ⟨p, hp, fun q hq => by
      by_contra hne; exact Set.disjoint_left.mp (hXp_disj hne) hq hp⟩
  have hfindS : ∀ y : S₀, ∃! p : ℕ × ℕ, y.1 ∈ Sp p := fun y => by
    obtain ⟨p, hp⟩ := mem_iUnion.mp y.2
    exact ⟨p, hp, fun q hq => by
      by_contra hne; exact Set.disjoint_left.mp (hSp_disj hne) hq hp⟩
  let eTo : X₀ → S₀ := fun x =>
    let p := (hfindX x).choose
    let hp : x.1 ∈ Xp p := (hfindX x).choose_spec.1
    ⟨(ep p ⟨x.1, hp⟩).1, mem_iUnion.mpr ⟨p, (ep p ⟨x.1, hp⟩).2⟩⟩
  let eInv : S₀ → X₀ := fun y =>
    let p := (hfindS y).choose
    let hp : y.1 ∈ Sp p := (hfindS y).choose_spec.1
    ⟨((ep p).symm ⟨y.1, hp⟩).1, mem_iUnion.mpr ⟨p, ((ep p).symm ⟨y.1, hp⟩).2⟩⟩
  have heTo_spec : ∀ (p : ℕ × ℕ) (x : X₀) (hx : x.1 ∈ Xp p),
      (eTo x).1 = (ep p ⟨x.1, hx⟩).1 := fun p x hx => by
    have hpeq : (hfindX x).choose = p := ((hfindX x).choose_spec.2 p hx).symm
    dsimp only [eTo]
    generalize_proofs h1
    cases hpeq; rfl
  have heInv_spec : ∀ (p : ℕ × ℕ) (y : S₀) (hy : y.1 ∈ Sp p),
      (eInv y).1 = ((ep p).symm ⟨y.1, hy⟩).1 := fun p y hy => by
    have hpeq : (hfindS y).choose = p := ((hfindS y).choose_spec.2 p hy).symm
    dsimp only [eInv]
    generalize_proofs h1
    cases hpeq; rfl
  let e : X₀ ≃ S₀ :=
    { toFun := eTo
      invFun := eInv
      left_inv := fun x => by
        obtain ⟨p, hp⟩ := mem_iUnion.mp x.2
        apply Subtype.ext
        have h1 := heTo_spec p x hp
        have hy : (eTo x).1 ∈ Sp p := h1.symm ▸ (ep p ⟨x.1, hp⟩).2
        rw [heInv_spec p (eTo x) hy]
        have : (⟨(eTo x).1, hy⟩ : Sp p) = ep p ⟨x.1, hp⟩ := Subtype.ext h1
        rw [this, Equiv.symm_apply_apply]
      right_inv := fun y => by
        obtain ⟨p, hp⟩ := mem_iUnion.mp y.2
        apply Subtype.ext
        have h1 := heInv_spec p y hp
        have hx : (eInv y).1 ∈ Xp p := h1.symm ▸ ((ep p).symm ⟨y.1, hp⟩).2
        rw [heTo_spec p (eInv y) hx]
        have : (⟨(eInv y).1, hx⟩ : Xp p) = (ep p).symm ⟨y.1, hp⟩ := Subtype.ext h1
        rw [this, Equiv.apply_symm_apply] }
  have hslice_eq : ∀ (p : ℕ × ℕ) (E : Set X₀),
      Subtype.val '' (ep p '' {z : Xp p | ∃ h : z.1 ∈ X₀, ⟨z.1, h⟩ ∈ E}) =
        (Subtype.val '' (e '' E)) ∩ Sp p := fun p E => by
    ext φ; constructor
    · rintro ⟨_, ⟨z, ⟨hzX, hzE⟩, rfl⟩, rfl⟩
      refine ⟨⟨e ⟨z.1, hzX⟩, ⟨⟨z.1, hzX⟩, hzE, rfl⟩, (heTo_spec p ⟨z.1, hzX⟩ z.2)⟩,
        (ep p z).2⟩
    · rintro ⟨⟨_, ⟨x, hxE, rfl⟩, rfl⟩, hφS⟩
      obtain ⟨q, hxq⟩ := mem_iUnion.mp x.2
      have hφq : (e x).1 ∈ Sp q := (heTo_spec q x hxq).symm ▸ (ep q ⟨x.1, hxq⟩).2
      have hpq : q = p := by
        by_contra hne; exact Set.disjoint_left.mp (hSp_disj hne) hφq hφS
      subst hpq
      exact ⟨ep q ⟨x.1, hxq⟩, ⟨⟨x.1, hxq⟩, ⟨x.2, hxE⟩, rfl⟩, (heTo_spec q x hxq).symm⟩
  have hsliceX_eq : ∀ (p : ℕ × ℕ) (E : Set X₀),
      Subtype.val '' ({z : Xp p | ∃ h : z.1 ∈ X₀, ⟨z.1, h⟩ ∈ E} : Set (Xp p)) =
        (Subtype.val '' E) ∩ Xp p := fun p E => by
    ext x; constructor
    · rintro ⟨z, ⟨hzX, hzE⟩, rfl⟩; exact ⟨⟨⟨z.1, hzX⟩, hzE, rfl⟩, z.2⟩
    · rintro ⟨⟨w, hwE, rfl⟩, hwP⟩; exact ⟨⟨w.1, hwP⟩, ⟨w.2, hwE⟩, rfl⟩
  -- e preserves Borel sets and Borel measures
  have he_borel : ∀ E : Set X₀,
      MeasurableSet (Subtype.val '' E) ↔ MeasurableSet (Subtype.val '' (e '' E)) := fun E => by
    have hdX : Subtype.val '' E = ⋃ p, ((Subtype.val '' E) ∩ Xp p) := by
      ext x; constructor
      · rintro ⟨w, hw, rfl⟩; obtain ⟨p, hp⟩ := mem_iUnion.mp w.2
        exact mem_iUnion.mpr ⟨p, ⟨w, hw, rfl⟩, hp⟩
      · intro h; rcases mem_iUnion.mp h with ⟨_, hx, _⟩; exact hx
    have hdS : Subtype.val '' (e '' E) = ⋃ p, ((Subtype.val '' (e '' E)) ∩ Sp p) := by
      ext φ; constructor
      · rintro ⟨y, hy, rfl⟩; obtain ⟨p, hp⟩ := mem_iUnion.mp y.2
        exact mem_iUnion.mpr ⟨p, ⟨y, hy, rfl⟩, hp⟩
      · intro h; rcases mem_iUnion.mp h with ⟨_, hφ, _⟩; exact hφ
    constructor
    · intro hEm
      rw [hdS]; refine MeasurableSet.iUnion fun p => ?_
      rw [← hslice_eq p E]
      exact (hmeas_p p _).mp ((hsliceX_eq p E).symm ▸ hEm.inter (hXpm p))
    · intro hSm
      rw [hdX]; refine MeasurableSet.iUnion fun p => ?_
      rw [← hsliceX_eq p E]
      exact (hmeas_p p _).mpr ((hslice_eq p E).symm ▸ hSm.inter (hSpm p))
  have he_borel_mp : ∀ E : Set X₀, MeasurableSet (Subtype.val '' E) →
      unitMeasure (Subtype.val '' E) = μ (Subtype.val '' (e '' E)) := fun E hEm => by
    have hSm := (he_borel E).mp hEm
    have hdX : Subtype.val '' E = ⋃ p, ((Subtype.val '' E) ∩ Xp p) := by
      ext x; refine ⟨?_, fun h => let ⟨_, hx, _⟩ := mem_iUnion.mp h; hx⟩
      rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hp⟩ := mem_iUnion.mp w.2
      exact mem_iUnion.mpr ⟨p, ⟨w, hw, rfl⟩, hp⟩
    have hdS : Subtype.val '' (e '' E) = ⋃ p, ((Subtype.val '' (e '' E)) ∩ Sp p) := by
      ext φ; refine ⟨?_, fun h => let ⟨_, hφ, _⟩ := mem_iUnion.mp h; hφ⟩
      rintro ⟨y, hy, rfl⟩
      obtain ⟨p, hp⟩ := mem_iUnion.mp y.2
      exact mem_iUnion.mpr ⟨p, ⟨y, hy, rfl⟩, hp⟩
    calc unitMeasure (Subtype.val '' E)
        = ∑' p, unitMeasure ((Subtype.val '' E) ∩ Xp p) := by
          conv_lhs => rw [hdX]
          exact measure_iUnion
            (fun p q hpq => (hXp_disj hpq).mono Set.inter_subset_right Set.inter_subset_right)
            fun p => hEm.inter (hXpm p)
      _ = ∑' p, μ ((Subtype.val '' (e '' E)) ∩ Sp p) := by
          congr 1; ext p
          rw [← hsliceX_eq p E, ← hslice_eq p E]
          exact hmp_p p _ ((hsliceX_eq p E).symm ▸ hEm.inter (hXpm p))
      _ = μ (Subtype.val '' (e '' E)) := by
          symm; conv_lhs => rw [hdS]
          exact measure_iUnion
            (fun p q hpq => (hSp_disj hpq).mono Set.inter_subset_right Set.inter_subset_right)
            fun p => hSm.inter (hSpm p)
  -- Upgrade from Borel to NullMeasurableSet (squeeze between Borel sub/supersets in X₀, S₀)
  have he_null_fwd : ∀ E : Set X₀, unitMeasure (Subtype.val '' E) = 0 →
      μ (Subtype.val '' (e '' E)) = 0 := fun E h0 => by
    let U := toMeasurable unitMeasure (Subtype.val '' E) ∩ X₀
    have hUm : MeasurableSet U := (measurableSet_toMeasurable _ _).inter hX₀m
    have hU0 : unitMeasure U = 0 := measure_mono_null Set.inter_subset_left
      ((measure_toMeasurable _).trans h0)
    let EU : Set X₀ := {x : X₀ | x.1 ∈ U}
    have himgU : Subtype.val '' EU = U := by
      ext x; exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hx => ⟨⟨x, hx.2⟩, hx, rfl⟩⟩
    have hsub : E ⊆ EU := fun x hx =>
      ⟨subset_toMeasurable _ _ ⟨x, hx, rfl⟩, x.2⟩
    refine measure_mono_null (Set.image_mono (Set.image_mono hsub)) ?_
    rw [← he_borel_mp EU (himgU ▸ hUm), himgU, hU0]
  have he_null_bwd : ∀ E : Set X₀, μ (Subtype.val '' (e '' E)) = 0 →
      unitMeasure (Subtype.val '' E) = 0 := fun E h0 => by
    let V := toMeasurable μ (Subtype.val '' (e '' E)) ∩ S₀
    have hVm : MeasurableSet V := (measurableSet_toMeasurable _ _).inter hS₀m
    have hV0 : μ V = 0 := measure_mono_null Set.inter_subset_left
      ((measure_toMeasurable _).trans h0)
    let EV : Set X₀ := {x : X₀ | (e x).1 ∈ V}
    have himgV : Subtype.val '' (e '' EV) = V := by
      ext φ; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hx
      · intro hφ; exact ⟨⟨φ, hφ.2⟩, ⟨e.symm ⟨φ, hφ.2⟩,
          by change (e (e.symm ⟨φ, hφ.2⟩)).1 ∈ V; rw [e.apply_symm_apply]; exact hφ, e.apply_symm_apply _⟩, rfl⟩
    have hsub : E ⊆ EV := fun x hx =>
      ⟨subset_toMeasurable _ _ ⟨e x, ⟨x, hx, rfl⟩, rfl⟩, (e x).2⟩
    refine measure_mono_null (Set.image_mono hsub) ?_
    rw [he_borel_mp EV ((he_borel EV).mpr (himgV ▸ hVm)), himgV, hV0]
  have he_nm : ∀ E : Set X₀,
      NullMeasurableSet (Subtype.val '' E) unitMeasure ↔
        NullMeasurableSet (Subtype.val '' (e '' E)) μ := fun E => by
    constructor
    · intro hEnm
      obtain ⟨B, hBsub, hBm, hBae⟩ := hEnm.exists_measurable_subset_ae_eq
      let EB : Set X₀ := {x : X₀ | x.1 ∈ B}
      have hEBsub : EB ⊆ E := fun x hx => by
        rcases hBsub hx with ⟨w, hw, hwx⟩
        exact (show x = w from Subtype.ext hwx.symm) ▸ hw
      have himgB : Subtype.val '' EB = B := by
        ext x; exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw,
          fun hx => let ⟨w, _, hwx⟩ := hBsub hx; ⟨w, show w.1 ∈ B from hwx.symm ▸ hx, hwx⟩⟩
      have hdiff0 : unitMeasure (Subtype.val '' (E \ EB)) = 0 := by
        rw [Set.image_sdiff Subtype.val_injective, himgB]
        have : ((Subtype.val '' E) \ B : Set UnitInterval) =ᵐ[unitMeasure] (∅ : Set UnitInterval) := by
          filter_upwards [hBae] with x hx
          have hiff : x ∈ B ↔ x ∈ Subtype.val '' E := of_eq hx; exact propext ⟨fun h => h.2 (hiff.mpr h.1), False.elim⟩
        simpa using measure_congr this
      have hSdiff0 : μ (Subtype.val '' (e '' (E \ EB))) = 0 := he_null_fwd (E \ EB) hdiff0
      have hun : Subtype.val '' (e '' E) =
          Subtype.val '' (e '' EB) ∪ Subtype.val '' (e '' (E \ EB)) := by
        rw [← Set.image_union, ← Set.image_union, Set.union_sdiff_cancel hEBsub]
      rw [hun]
      exact ((he_borel EB).mp (himgB ▸ hBm)).nullMeasurableSet.union
        (NullMeasurableSet.of_null hSdiff0)
    · intro hSnm
      obtain ⟨B, hBsub, hBm, hBae⟩ := hSnm.exists_measurable_subset_ae_eq
      let EB : Set X₀ := {x : X₀ | (e x).1 ∈ B}
      have hEBsub : EB ⊆ E := fun x hx => by
        rcases hBsub hx with ⟨_, ⟨w, hw, rfl⟩, hwx⟩
        exact (show x = w from e.injective (Subtype.ext hwx.symm)) ▸ hw
      have himgB : Subtype.val '' (e '' EB) = B := by
        ext φ; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hx
        · intro hφ; rcases hBsub hφ with ⟨_, ⟨w, _, rfl⟩, hwφ⟩
          exact ⟨e w, ⟨w, show (e w).1 ∈ B from hwφ.symm ▸ hφ, rfl⟩, hwφ⟩
      have hSdiff0 : μ (Subtype.val '' (e '' (E \ EB))) = 0 := by
        rw [Set.image_sdiff e.injective, Set.image_sdiff Subtype.val_injective, himgB]
        have : ((Subtype.val '' (e '' E)) \ B : Set _) =ᵐ[μ] (∅ : Set _) := by
          filter_upwards [hBae] with φ hφ
          have hiff : φ ∈ B ↔ φ ∈ Subtype.val '' (e '' E) := of_eq hφ; exact propext ⟨fun h => h.2 (hiff.mpr h.1), False.elim⟩
        simpa using measure_congr this
      have hXdiff0 : unitMeasure (Subtype.val '' (E \ EB)) = 0 := he_null_bwd (E \ EB) hSdiff0
      have hun : Subtype.val '' E = Subtype.val '' EB ∪ Subtype.val '' (E \ EB) := by
        rw [← Set.image_union, Set.union_sdiff_cancel hEBsub]
      rw [hun]
      exact ((he_borel EB).mpr (himgB ▸ hBm)).nullMeasurableSet.union
        (NullMeasurableSet.of_null hXdiff0)
  have he_mp : ∀ E : Set X₀, NullMeasurableSet (Subtype.val '' E) unitMeasure →
      unitMeasure.completion (Subtype.val '' E) =
        μ.completion (Subtype.val '' (e '' E)) := fun E hEnm => by
    change unitMeasure (Subtype.val '' E) = μ (Subtype.val '' (e '' E))
    obtain ⟨B, hBsub, hBm, hBae⟩ := hEnm.exists_measurable_subset_ae_eq
    let EB : Set X₀ := {x : X₀ | x.1 ∈ B}
    have hEBsub : EB ⊆ E := fun x hx => by
      rcases hBsub hx with ⟨w, hw, hwx⟩; exact Subtype.ext hwx.symm ▸ hw
    have himgB : Subtype.val '' EB = B := by
      ext x; exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw,
        fun hx => let ⟨w, _, hwx⟩ := hBsub hx; ⟨w, show w.1 ∈ B from hwx.symm ▸ hx, hwx⟩⟩
    have hdiff0 : unitMeasure (Subtype.val '' (E \ EB)) = 0 := by
      rw [Set.image_sdiff Subtype.val_injective, himgB]
      have : ((Subtype.val '' E) \ B : Set UnitInterval) =ᵐ[unitMeasure] (∅ : Set UnitInterval) := by
        filter_upwards [hBae] with x hx
        have hiff : x ∈ B ↔ x ∈ Subtype.val '' E := of_eq hx; exact propext ⟨fun h => h.2 (hiff.mpr h.1), False.elim⟩
      simpa using measure_congr this
    have hSdiff0 : μ (Subtype.val '' (e '' (E \ EB))) = 0 := he_null_fwd (E \ EB) hdiff0
    have hm1 : unitMeasure (Subtype.val '' E) = unitMeasure (Subtype.val '' EB) := by
      rw [himgB]; exact measure_congr hBae.symm
    have hm2 : μ (Subtype.val '' (e '' E)) = μ (Subtype.val '' (e '' EB)) := by
      have hun : Subtype.val '' (e '' E) =
          Subtype.val '' (e '' EB) ∪ Subtype.val '' (e '' (E \ EB)) := by
        rw [← Set.image_union, ← Set.image_union, Set.union_sdiff_cancel hEBsub]
      conv_lhs => rw [hun]
      exact le_antisymm ((measure_union_le _ _).trans (by simp [hSdiff0])) (measure_mono Set.subset_union_left)
    rw [hm1, hm2, he_borel_mp EB (himgB ▸ hBm)]
  -- Set-integral preservation on A and complexify A
  have he_int_real : ∀ (a : Lp ℝ ⊤ unitMeasure) (ha : a ∈ A) (E : Set X₀),
      NullMeasurableSet (Subtype.val '' E) unitMeasure →
      ∫ x in Subtype.val '' E, a x ∂unitMeasure =
        ∫ φ in Subtype.val '' (e '' E), G.toFun ⟨a, ha⟩ φ ∂μ := fun a ha E hEnm => by
    have hae_a : ∀ᵐ x ∂unitMeasure, ∀ hx : x ∈ X₀,
        a x = G.toFun ⟨a, ha⟩ (e ⟨x, hx⟩).1 := by
      filter_upwards [ae_all_iff.mpr (fun p => hinter_p p a ha)] with x hall hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      rw [hall p hp]; congr 1; exact (heTo_spec p ⟨x, hx⟩ hp).symm
    let u := G.toFun ⟨a, ha⟩
    refine eq_of_abs_sub_nonpos (le_of_forall_pos_lt_add fun ε hε => ?_)
    rw [zero_add]
    set M := ‖u‖ + 1
    have hM : 0 < M := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * M / ε)
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 => by
      simp [h0] at hN; linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hM) hε]
    set st : ℝ := 2 * M / (N : ℝ)
    have hst : 0 < st := div_pos (mul_pos two_pos hM) (Nat.cast_pos.mpr hNpos)
    let Fk : ℕ → Set (GelfandSpectrum unitMeasure A) := fun k =>
      {φ | -M + (k : ℝ) * st ≤ u φ ∧ u φ < -M + ((k : ℝ) + 1) * st}
    have hFkm' : ∀ k, MeasurableSet (Fk k) := fun k =>
      (measurableSet_le measurable_const u.continuous.measurable).inter
        (measurableSet_lt u.continuous.measurable measurable_const)
    let ck : ℕ → ℝ := fun k => -M + (k : ℝ) * st
    let stepS : GelfandSpectrum unitMeasure A → ℝ := fun φ =>
      ∑ k ∈ Finset.range N, ck k * (Fk k).indicator (fun _ => (1 : ℝ)) φ
    have hstep_le : ∀ φ, |u φ - stepS φ| ≤ st := fun φ => by
      have huφ := abs_le.mp (ContinuousMap.norm_coe_le_norm u φ)
      set k0 := Nat.floor ((u φ + M) / st)
      have hnn : 0 ≤ (u φ + M) / st := div_nonneg (by linarith [huφ.1]) hst.le
      have hk0 : k0 < N := by
        rw [Nat.floor_lt hnn, div_lt_iff₀ hst]
        have : (N : ℝ) * st = 2 * M := mul_div_cancel₀ _ (Nat.cast_pos.mpr hNpos).ne'
        linarith [huφ.2]
      have hm0 : φ ∈ Fk k0 :=
        ⟨by linarith [(le_div_iff₀ hst).mp (Nat.floor_le hnn)],
         by linarith [(div_lt_iff₀ hst).mp (Nat.lt_floor_add_one ((u φ + M) / st))]⟩
      have hdis : ∀ k, k ≠ k0 → φ ∉ Fk k := fun k hne hk => by
        rcases lt_trichotomy k k0 with hlt | heq | hgt
        · have : ((k : ℝ) + 1) ≤ k0 := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [mul_le_mul_of_nonneg_right this hst.le, hk.2, hm0.1]
        · exact hne heq
        · have : ((k0 : ℝ) + 1) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [mul_le_mul_of_nonneg_right this hst.le, hm0.2, hk.1]
      have hsv : stepS φ = ck k0 := by
        simp only [stepS]
        rw [Finset.sum_eq_single k0 (fun k _ hne => by simp [indicator_of_notMem (hdis k hne)])
          (fun hn => absurd (Finset.mem_range.mpr hk0) hn)]
        simp [indicator_of_mem hm0]
      rw [hsv]; exact abs_le.mpr ⟨by linarith [hm0.1, hm0.2], by linarith [hm0.1, hm0.2]⟩
    let Ek' : ℕ → Set X₀ := fun k => {x ∈ E | (e x).1 ∈ Fk k}
    have himgSk : ∀ k, Subtype.val '' (e '' Ek' k) = (Subtype.val '' (e '' E)) ∩ Fk k := fun k => by
      ext φ; constructor
      · rintro ⟨_, ⟨x, ⟨hxE, hxF⟩, rfl⟩, rfl⟩; exact ⟨⟨e x, ⟨x, hxE, rfl⟩, rfl⟩, hxF⟩
      · rintro ⟨⟨_, ⟨x, hxE, rfl⟩, rfl⟩, hxF⟩; exact ⟨e x, ⟨x, ⟨hxE, hxF⟩, rfl⟩, rfl⟩
    have hEk'_nm : ∀ k, NullMeasurableSet (Subtype.val '' Ek' k) unitMeasure := fun k =>
      (he_nm (Ek' k)).mpr (himgSk k ▸ ((he_nm E).mp hEnm).inter (hFkm' k).nullMeasurableSet)
    let stepX : UnitInterval → ℝ := fun x =>
      ∑ k ∈ Finset.range N, ck k * (Subtype.val '' Ek' k).indicator (fun _ => (1 : ℝ)) x
    have hstep_int_eq : ∫ x in Subtype.val '' E, stepX x ∂unitMeasure =
        ∫ φ in Subtype.val '' (e '' E), stepS φ ∂μ := by
      have hSnm := (he_nm E).mp hEnm
      simp only [stepX, stepS]
      rw [integral_finsetSum _ (fun k _ =>
        ((integrable_const (1 : ℝ)).indicator₀ (hEk'_nm k)).const_mul (ck k) |>.integrableOn),
        integral_finsetSum _ (fun k _ =>
          ((integrable_const (1 : ℝ)).indicator (hFkm' k)).const_mul (ck k) |>.integrableOn)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_const_mul]; congr 1
      have h1 : ∫ x in Subtype.val '' E,
          (Subtype.val '' Ek' k).indicator (fun _ => (1 : ℝ)) x ∂unitMeasure =
          unitMeasure.real (Subtype.val '' Ek' k) := by
        have hsub : Subtype.val '' Ek' k ⊆ Subtype.val '' E :=
          Set.image_mono fun _ hx => hx.1
        rw [← integral_indicator₀ hEnm]
        have heq : (Subtype.val '' E).indicator
            ((Subtype.val '' Ek' k).indicator (fun _ => (1 : ℝ))) =
            (Subtype.val '' Ek' k).indicator (fun _ => (1 : ℝ)) := by
          ext x; by_cases h : x ∈ Subtype.val '' Ek' k
          · simp [indicator_of_mem h, indicator_of_mem (hsub h)]
          · by_cases h2 : x ∈ Subtype.val '' E <;> simp [h, h2]
        rw [heq, integral_indicator₀ (hEk'_nm k)]; simp
      have h2 : ∫ φ in Subtype.val '' (e '' E), (Fk k).indicator (fun _ => (1 : ℝ)) φ ∂μ =
          μ.real (Subtype.val '' (e '' Ek' k)) := by
        rw [← integral_indicator₀ hSnm]
        have heq : (Subtype.val '' (e '' E)).indicator ((Fk k).indicator (fun _ => (1 : ℝ))) =
            ((Subtype.val '' (e '' E)) ∩ Fk k).indicator (fun _ => (1 : ℝ)) := by
          ext φ; by_cases a1 : φ ∈ Subtype.val '' (e '' E) <;> by_cases a2 : φ ∈ Fk k <;>
            simp [a1, a2]
        rw [heq, ← himgSk k, integral_indicator₀ ((he_nm (Ek' k)).mp (hEk'_nm k))]; simp
      rw [h1, h2, Measure.real, Measure.real]
      have hm := he_mp (Ek' k) (hEk'_nm k)
      change unitMeasure (Subtype.val '' Ek' k) = μ (Subtype.val '' (e '' Ek' k)) at hm
      rw [hm]
    have hae_diffX : ∀ᵐ x ∂(unitMeasure.restrict (Subtype.val '' E)),
        ‖a x - stepX x‖ ≤ st := by
      rw [ae_restrict_iff'₀ hEnm]
      filter_upwards [hae_a] with x hax hxE
      rcases hxE with ⟨w, hwE, rfl⟩
      have heq_s : stepX w.1 = stepS (e w).1 := by
        simp only [stepX, stepS]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        have hiff : w.1 ∈ Subtype.val '' Ek' k ↔ (e w).1 ∈ Fk k :=
          ⟨fun ⟨w', hw', hww'⟩ => (show w = w' from Subtype.ext hww'.symm) ▸ hw'.2,
           fun hF => ⟨w, ⟨hwE, hF⟩, rfl⟩⟩
        by_cases h : (e w).1 ∈ Fk k
        · simp [indicator_of_mem h, indicator_of_mem (hiff.mpr h)]
        · simp [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hiff.mp h'))]
      rw [Real.norm_eq_abs, hax w.2, heq_s]
      exact hstep_le (e w).1
    have hi_a : IntegrableOn a (Subtype.val '' E) unitMeasure :=
      (lp_integrable unitMeasure a).integrableOn
    have hi_sX : IntegrableOn stepX (Subtype.val '' E) unitMeasure :=
      (integrable_finsetSum _ fun k _ =>
        ((integrable_const (1 : ℝ)).indicator₀ (hEk'_nm k)).const_mul (ck k)).integrableOn
    have hi_u : IntegrableOn u (Subtype.val '' (e '' E)) μ :=
      (u.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace u)).integrableOn
    have hi_sS : IntegrableOn stepS (Subtype.val '' (e '' E)) μ :=
      (integrable_finsetSum _ fun k _ =>
        ((integrable_const (1 : ℝ)).indicator (hFkm' k)).const_mul (ck k)).integrableOn
    have hd1 : |(∫ x in Subtype.val '' E, a x ∂unitMeasure) -
        (∫ x in Subtype.val '' E, stepX x ∂unitMeasure)| ≤ st := by
      rw [← integral_sub hi_a hi_sX]
      calc |∫ x in Subtype.val '' E, (a x - stepX x) ∂unitMeasure|
          ≤ ∫ x in Subtype.val '' E, ‖a x - stepX x‖ ∂unitMeasure :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Subtype.val '' E, st ∂unitMeasure :=
            integral_mono_ae (hi_a.sub hi_sX).norm (integrableOn_const (hs := measure_ne_top _ _))
              hae_diffX
        _ = st * unitMeasure.real (Subtype.val '' E) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ st * 1 := mul_le_mul_of_nonneg_left (Measure.real_def _ _ ▸ ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one) hst.le
        _ = st := mul_one _
    have hd2 : |(∫ φ in Subtype.val '' (e '' E), u φ ∂μ) -
        (∫ φ in Subtype.val '' (e '' E), stepS φ ∂μ)| ≤ st := by
      rw [← integral_sub hi_u hi_sS]
      calc |∫ φ in Subtype.val '' (e '' E), (u φ - stepS φ) ∂μ|
          ≤ ∫ φ in Subtype.val '' (e '' E), ‖u φ - stepS φ‖ ∂μ :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Subtype.val '' (e '' E), st ∂μ :=
            integral_mono (hi_u.sub hi_sS).norm (integrableOn_const (hs := measure_ne_top _ _))
              fun φ => by rw [Real.norm_eq_abs]; exact hstep_le φ
        _ = st * μ.real (Subtype.val '' (e '' E)) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ st * 1 := mul_le_mul_of_nonneg_left (Measure.real_def _ _ ▸ ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one) hst.le
        _ = st := mul_one _
    rw [hstep_int_eq] at hd1
    have h2st : 2 * st < ε := by
      have : 2 * st = 4 * M / (N : ℝ) := by simp only [st]; ring
      rw [this, div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
      linarith [(div_lt_iff₀ hε).mp hN]
    have a1 := abs_le.mp hd1; have a2 := abs_le.mp hd2
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt h2st
  refine ⟨X₀, S₀, e, hX₀_compl, hS₀_compl,
    he_nm, he_mp, fun f E hEnm => ?_⟩
  have hSnm := (he_nm E).mp hEnm
  have hcl := setIntegral_completion_eq unitMeasure hEnm (fun x => f.1 x)
    (Lp.aestronglyMeasurable f.1)
  have hcr := setIntegral_completion_eq μ hSnm (fun φ => φ.1 f)
    ((continuous_apply f).comp continuous_subtype_val).aestronglyMeasurable
  refine hcl.trans (Eq.trans ?_ hcr.symm)
  rcases (mem_complexify_iff unitMeasure f.1).mp f.2 with ⟨hre, him⟩
  let a : {z : Lp ℝ ⊤ unitMeasure // z ∈ A} := ⟨lpRe unitMeasure f.1, hre⟩
  let b : {z : Lp ℝ ⊤ unitMeasure // z ∈ A} := ⟨lpIm unitMeasure f.1, him⟩
  let fa : complexify unitMeasure A :=
    ⟨lpOfReal unitMeasure a.1, lpOfReal_mem_complexify unitMeasure hA a.2⟩
  let fb : complexify unitMeasure A :=
    ⟨lpOfReal unitMeasure b.1, lpOfReal_mem_complexify unitMeasure hA b.2⟩
  let ifb : complexify unitMeasure A :=
    ⟨Complex.I • fb.1, complexify_smul_mem unitMeasure hA Complex.I fb.2⟩
  have hfS : ∀ φ : GelfandSpectrum unitMeasure A,
      φ.1 f = ((G.toFun a φ : ℝ) : ℂ) + Complex.I * ((G.toFun b φ : ℝ) : ℂ) := fun φ => by
    rw [φ.2.2.2.1 fa ifb f (lp_decomp_re_im unitMeasure f.1),
      φ.2.2.2.2.1 Complex.I fb ifb rfl,
      ← G.eval_eq a fa (lpOfReal_ae unitMeasure a.1) φ,
      ← G.eval_eq b fb (lpOfReal_ae unitMeasure b.1) φ]
  have hfX : ∀ᵐ x ∂unitMeasure,
      f.1 x = ((a.1 x : ℝ) : ℂ) + Complex.I * ((b.1 x : ℝ) : ℂ) := by
    filter_upwards [lpRe_ae unitMeasure f.1, lpIm_ae unitMeasure f.1] with x k1 k2
    change f.1 x = ((lpRe unitMeasure f.1 x : ℝ) : ℂ) +
      Complex.I * ((lpIm unitMeasure f.1 x : ℝ) : ℂ)
    rw [k1, k2]; simpa [mul_comm] using (Complex.re_add_im (f.1 x)).symm
  have hia : Integrable (fun x => ((a.1 x : ℝ) : ℂ)) unitMeasure :=
    Complex.ofRealCLM.integrable_comp (lp_integrable unitMeasure a.1)
  have hib : Integrable (fun x => ((b.1 x : ℝ) : ℂ)) unitMeasure :=
    Complex.ofRealCLM.integrable_comp (lp_integrable unitMeasure b.1)
  have hiu : Integrable (fun φ => ((G.toFun a φ : ℝ) : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp ((G.toFun a).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hiv : Integrable (fun φ => ((G.toFun b φ : ℝ) : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp ((G.toFun b).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [setIntegral_congr_ae₀ hEnm (hfX.mono fun _ hx _ => hx),
    integral_add hia.integrableOn (hib.const_mul Complex.I).integrableOn,
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    he_int_real a.1 a.2 E hEnm, he_int_real b.1 b.2 E hEnm]
  simp_rw [hfS]
  rw [integral_add hiu.integrableOn (hiv.const_mul Complex.I).integrableOn,
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]

lemma partition_local_separable {A : Set (Lp ℝ ⊤ unitMeasure)}
    {μ : Measure (GelfandSpectrum unitMeasure A)} [IsProbabilityMeasure μ]
    (Φ : Lp ℝ ⊤ unitMeasure ≃ₗᵢ[ℝ] Lp ℝ ⊤ μ)
    (hΦ_mul : ∀ f g h : Lp ℝ ⊤ unitMeasure, (∀ᵐ x ∂unitMeasure, h x = f x * g x) →
      ∀ᵐ φ ∂μ, Φ h φ = Φ f φ * Φ g φ)
    (hΦ_mul_eq : ∀ f g : Lp ℝ ⊤ unitMeasure, Φ (lpMul unitMeasure f g) = lpMul μ (Φ f) (Φ g))
    (hΦ_int : ∀ f : Lp ℝ ⊤ unitMeasure, ∫ φ, Φ f φ ∂μ = ∫ x, f x ∂unitMeasure)
    (hloc : IsLocallyNormSeparable unitMeasure A) :
    ∃ (Ek : ℕ → Set UnitInterval) (hEkm : ∀ k, MeasurableSet (Ek k))
      (Bk : ℕ → Set (GelfandSpectrum unitMeasure A)) (hBkm : ∀ k, MeasurableSet (Bk k)),
      Pairwise (Function.onFun Disjoint Ek) ∧
      (∀ k, TopologicalSpace.IsSeparable
        {h : Lp ℝ ⊤ unitMeasure | ∃ a ∈ A, ∀ᵐ x ∂unitMeasure, h x = (Ek k).indicator a x}) ∧
      Pairwise (Function.onFun Disjoint Bk) ∧
      (∀ k, Φ (lpInd unitMeasure (Ek k) (hEkm k)) = lpInd μ (Bk k) (hBkm k)) ∧
      μ (⋃ k, Bk k)ᶜ = 0 := by
  -- Step 1: Disjoint measurable partition Ek covering UnitInterval up to null, with A|_{Ek} separable
  have hFk_ex : ∀ k : ℕ, ∃ F : Set UnitInterval, MeasurableSet F ∧
      unitMeasure Fᶜ ≤ 1 / ((k : ℝ≥0∞) + 1) ∧
      TopologicalSpace.IsSeparable
        {h : Lp ℝ ⊤ unitMeasure | ∃ a ∈ A, ∀ᵐ x ∂unitMeasure, h x = F.indicator a x} :=
    fun k => hloc (1 / ((k : ℝ≥0∞) + 1)) (ENNReal.div_pos one_ne_zero (by simp))
  choose Fk hFkm hFk_compl hFk_sep using hFk_ex
  let Ek : ℕ → Set UnitInterval := fun k => Fk k \ ⋃ j ∈ Finset.range k, Fk j
  have hEkm : ∀ k, MeasurableSet (Ek k) := fun k =>
    (hFkm k).diff (Finset.measurableSet_biUnion _ fun j _ => hFkm j)
  have hEk_disj : Pairwise (Function.onFun Disjoint Ek) := fun i j hij => by
    rw [Function.onFun, Set.disjoint_left]
    rcases lt_trichotomy i j with hlt | heq | hgt
    · intro x hxi hxj; exact hxj.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hlt, hxi.1⟩)
    · exact absurd heq hij
    · intro x hxi hxj; exact hxi.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hgt, hxj.1⟩)
  have hEk_cover : unitMeasure (⋃ k, Ek k)ᶜ = 0 := by
    have hun : (⋃ k, Ek k) = (⋃ k, Fk k) := by
      ext x; constructor
      · intro hx; rcases mem_iUnion.mp hx with ⟨k, hk, _⟩; exact mem_iUnion.mpr ⟨k, hk⟩
      · intro hx
        classical
        let k0 := Nat.find (mem_iUnion.mp hx)
        refine mem_iUnion.mpr ⟨k0, Nat.find_spec (mem_iUnion.mp hx), ?_⟩
        simp only [mem_iUnion, Finset.mem_range]; rintro ⟨j, hjk, hxj⟩
        exact Nat.find_min (mem_iUnion.mp hx) hjk hxj
    rw [hun]
    have hle : ∀ k : ℕ, unitMeasure (⋃ n, Fk n)ᶜ ≤ 1 / ((k : ℝ≥0∞) + 1) := fun k =>
      (measure_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion Fk k))).trans (hFk_compl k)
    have htend : Tendsto (fun k : ℕ => (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
      simp_rw [one_div]
      exact (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun k => by simp
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hle)
  have hEk_sep : ∀ k, TopologicalSpace.IsSeparable
      {h : Lp ℝ ⊤ unitMeasure | ∃ a ∈ A, ∀ᵐ x ∂unitMeasure, h x = (Ek k).indicator a x} :=
    fun k => by
      rcases hFk_sep k with ⟨D, hDcnt, hDdense⟩
      let cut : Lp ℝ ⊤ unitMeasure → Lp ℝ ⊤ unitMeasure :=
        fun f => lpMul unitMeasure (lpInd unitMeasure (Ek k) (hEkm k)) f
      have hcut_lip : ∀ f g, dist (cut f) (cut g) ≤ dist f g := fun f g => by
        rw [dist_eq_norm, dist_eq_norm]
        refine lp_top_norm_le_of_ae unitMeasure (norm_nonneg (f - g)) ?_
        filter_upwards [coeFn_sub' unitMeasure (cut f) (cut g),
          lpMul_ae unitMeasure (lpInd unitMeasure (Ek k) (hEkm k)) f,
          lpMul_ae unitMeasure (lpInd unitMeasure (Ek k) (hEkm k)) g,
          lpInd_ae unitMeasure (Ek k) (hEkm k),
          coeFn_sub' unitMeasure f g, ae_norm_le_lp_top unitMeasure (f - g)]
          with x k1 k2 k3 k4 k5 k6
        rw [k1, k2, k3, k4]
        by_cases hx : x ∈ Ek k
        · rw [Set.indicator_of_mem hx, one_mul, one_mul, ← k5]
          exact k6
        · simp [indicator_of_notMem hx, norm_nonneg (f - g)]
      refine ⟨cut '' D, hDcnt.image cut, ?_⟩
      rintro h ⟨a, ha, hha⟩
      rw [Metric.mem_closure_iff]
      intro δ hδ
      let z := lpMul unitMeasure (lpInd unitMeasure (Fk k) (hFkm k)) a
      have hz : z ∈ {w : Lp ℝ ⊤ unitMeasure |
          ∃ b ∈ A, ∀ᵐ x ∂unitMeasure, w x = (Fk k).indicator b x} := ⟨a, ha, by
        filter_upwards [lpMul_ae unitMeasure (lpInd unitMeasure (Fk k) (hFkm k)) a,
          lpInd_ae unitMeasure (Fk k) (hFkm k)] with x k1 k2
        rw [k1, k2]; by_cases hx : x ∈ Fk k <;> simp [hx]⟩
      obtain ⟨d, hdD, hzd⟩ := Metric.mem_closure_iff.mp (hDdense hz) δ hδ
      have hcz : cut z = h := Lp.ext_iff.mpr (by
        filter_upwards [lpMul_ae unitMeasure (lpInd unitMeasure (Ek k) (hEkm k)) z,
          lpInd_ae unitMeasure (Ek k) (hEkm k),
          lpMul_ae unitMeasure (lpInd unitMeasure (Fk k) (hFkm k)) a,
          lpInd_ae unitMeasure (Fk k) (hFkm k), hha] with x k1 k2 k3 k4 k5
        rw [k1, k2, k3, k4, k5]
        by_cases hx : x ∈ Ek k
        · simp [indicator_of_mem hx, indicator_of_mem hx.1]
        · simp [indicator_of_notMem hx])
      refine ⟨cut d, ⟨d, hdD, rfl⟩, ?_⟩
      rw [← hcz]; exact (hcut_lip z d).trans_lt hzd
  -- Step 2: Push Ek forward to pairwise disjoint Borel Bk ⊆ S with Φ(1_{Ek k}) = 1_{Bk k}
  have hBk0_ex : ∀ k, ∃ (B : Set (GelfandSpectrum unitMeasure A)) (hB : MeasurableSet B),
      lpInd μ B hB = Φ (lpInd unitMeasure (Ek k) (hEkm k)) := fun k =>
    idempotent_borel_set μ _ (by
      refine (hΦ_mul _ _ _ ?_).mono fun _ h => h.symm
      filter_upwards [lpInd_ae unitMeasure (Ek k) (hEkm k)] with x hx
      rw [hx]; by_cases h : x ∈ Ek k <;> simp [h])
  choose Bk0 hBk0m hBk0_eq using hBk0_ex
  have hBk0_inter0 : ∀ i j, i ≠ j → μ (Bk0 i ∩ Bk0 j) = 0 := fun i j hij => by
    have h0 : lpMul unitMeasure (lpInd unitMeasure (Ek i) (hEkm i))
        (lpInd unitMeasure (Ek j) (hEkm j)) = 0 := Lp.ext_iff.mpr (by
      filter_upwards [lpMul_ae unitMeasure (lpInd unitMeasure (Ek i) (hEkm i))
        (lpInd unitMeasure (Ek j) (hEkm j)),
        lpInd_ae unitMeasure (Ek i) (hEkm i), lpInd_ae unitMeasure (Ek j) (hEkm j),
        coeFn_zero' unitMeasure ℝ ⊤] with x k1 k2 k3 k4
      rw [k1, k2, k3, k4]
      by_cases h : x ∈ Ek i
      · simp [indicator_of_mem h, indicator_of_notMem (Set.disjoint_left.mp (hEk_disj hij) h)]
      · simp [indicator_of_notMem h])
    have h1 : lpMul μ (lpInd μ (Bk0 i) (hBk0m i)) (lpInd μ (Bk0 j) (hBk0m j)) = 0 := by
      rw [hBk0_eq i, hBk0_eq j, ← hΦ_mul_eq, h0, map_zero]
    suffices h : ∀ᵐ φ ∂μ, ¬ (φ ∈ Bk0 i ∧ φ ∈ Bk0 j) from measure_mono_null (fun φ hφ => fun h' : ¬ (φ ∈ Bk0 i ∧ φ ∈ Bk0 j) => h' hφ) (ae_iff.mp h)
    filter_upwards [Lp.ext_iff.mp h1, lpMul_ae μ (lpInd μ (Bk0 i) (hBk0m i))
      (lpInd μ (Bk0 j) (hBk0m j)), lpInd_ae μ (Bk0 i) (hBk0m i), lpInd_ae μ (Bk0 j) (hBk0m j),
      coeFn_zero' μ ℝ ⊤] with φ k1 k2 k3 k4 k5 hmem
    rw [k2, k3, k4, k5, indicator_of_mem hmem.1, indicator_of_mem hmem.2] at k1
    norm_num at k1
  let Bk : ℕ → Set (GelfandSpectrum unitMeasure A) :=
    fun k => Bk0 k \ ⋃ j ∈ Finset.range k, Bk0 j
  have hBkm : ∀ k, MeasurableSet (Bk k) := fun k =>
    (hBk0m k).diff (Finset.measurableSet_biUnion _ fun j _ => hBk0m j)
  have hBk_disj : Pairwise (Function.onFun Disjoint Bk) := fun i j hij => by
    rw [Function.onFun, Set.disjoint_left]
    rcases lt_trichotomy i j with hlt | heq | hgt
    · intro φ h1 h2; exact h2.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hlt, h1.1⟩)
    · exact absurd heq hij
    · intro φ h1 h2; exact h1.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hgt, h2.1⟩)
  have hΦEk : ∀ k, Φ (lpInd unitMeasure (Ek k) (hEkm k)) = lpInd μ (Bk k) (hBkm k) := fun k => by
    rw [← hBk0_eq k]
    have hdiff0 : μ (Bk0 k \ Bk k) = 0 := by
      have hsub : Bk0 k \ Bk k ⊆ ⋃ j ∈ Finset.range k, (Bk0 k ∩ Bk0 j) := fun φ ⟨h1, h2⟩ => by
        have : φ ∈ ⋃ j ∈ Finset.range k, Bk0 j := by by_contra h; exact h2 ⟨h1, h⟩
        rcases mem_iUnion₂.mp this with ⟨j, hj, hφj⟩
        exact mem_iUnion₂.mpr ⟨j, hj, h1, hφj⟩
      refine measure_mono_null hsub (nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le _ _).trans_eq ?_))
      exact Finset.sum_eq_zero fun j hj => hBk0_inter0 k j (ne_of_gt (Finset.mem_range.mp hj))
    exact Lp.ext_iff.mpr (by
      filter_upwards [lpInd_ae μ (Bk0 k) (hBk0m k), lpInd_ae μ (Bk k) (hBkm k),
        (compl_mem_ae_iff.mpr hdiff0)] with φ k1 k2 k3
      rw [k1, k2]
      by_cases h : φ ∈ Bk k
      · simp [indicator_of_mem h, indicator_of_mem h.1]
      · have h0 : φ ∉ Bk0 k := fun h' => k3 ⟨h', h⟩
        simp [indicator_of_notMem h, indicator_of_notMem h0])
  have hBk_meas : ∀ k, μ (Bk k) = unitMeasure (Ek k) := fun k => by
    have h := hΦ_int (lpInd unitMeasure (Ek k) (hEkm k))
    rw [hΦEk k, integral_congr_ae (lpInd_ae μ (Bk k) (hBkm k)),
      integral_congr_ae (lpInd_ae unitMeasure (Ek k) (hEkm k)),
      integral_indicator_const _ (hBkm k), integral_indicator_const _ (hEkm k)] at h
    simp only [smul_eq_mul, mul_one, Measure.real] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h
  have hBk_cover : μ (⋃ k, Bk k)ᶜ = 0 := by
    have h1 : μ (⋃ k, Bk k) = 1 := by
      rw [measure_iUnion hBk_disj hBkm]
      simp_rw [hBk_meas]
      rw [← measure_iUnion hEk_disj hEkm]
      exact prob_compl_eq_zero_iff (MeasurableSet.iUnion hEkm) |>.mp hEk_cover
    exact (prob_compl_eq_zero_iff (MeasurableSet.iUnion hBkm)).mpr h1
  exact ⟨Ek, hEkm, Bk, hBkm, hEk_disj, hEk_sep, hBk_disj, hΦEk, hBk_cover⟩

theorem completedIso_of_weakStarDense_and_locallySeparable
    {A : Set (Lp ℝ ⊤ unitMeasure)} (hA : IsClosedRealSubalgebra unitMeasure A)
    {μ : Measure (GelfandSpectrum unitMeasure A)}
    (hμ : IsInducedGelfandMeasure unitMeasure A μ)
    (hwd : IsWeakStarDense unitMeasure A)
    (hloc : IsLocallyNormSeparable unitMeasure A) :
    AreNaturallyIsomorphicCompleted unitMeasure A μ := by
  have := hμ.1
  have := hμ.2.1
  let G := CAlg.realGelfand (m := unitMeasure) hA
  have := G.compactS
  have := G.t2S
  obtain ⟨Φ, hΦ_one, hΦ_mul, hΦ_A_C, hΦ_int⟩ :=
    linftyIso_of_weakStarDense unitMeasure hA hμ hwd
  have hΦ_A : ∀ (a : Lp ℝ ⊤ unitMeasure) (ha : a ∈ A),
      ∀ᵐ φ ∂μ, Φ a φ = G.toFun ⟨a, ha⟩ φ := fun a ha => by
    let fa : complexify unitMeasure A :=
      ⟨lpOfReal unitMeasure a, lpOfReal_mem_complexify unitMeasure hA ha⟩
    filter_upwards [hΦ_A_C a ha fa (lpOfReal_ae unitMeasure a)] with φ hφ
    exact Complex.ofReal_injective
      (hφ.trans (G.eval_eq ⟨a, ha⟩ fa (lpOfReal_ae unitMeasure a) φ).symm)
  have hΦ_mul_eq : ∀ f g, Φ (lpMul unitMeasure f g) = lpMul μ (Φ f) (Φ g) := fun f g =>
    Lp.ext_iff.mpr (by
      filter_upwards [hΦ_mul f g (lpMul unitMeasure f g) (lpMul_ae unitMeasure f g),
        lpMul_ae μ (Φ f) (Φ g)] with φ k1 k2; rw [k1, k2])
  have hΨ_mul_eq : ∀ p q, Φ.symm (lpMul μ p q) = lpMul unitMeasure (Φ.symm p) (Φ.symm q) :=
    fun p q => Φ.injective (by rw [hΦ_mul_eq, Φ.apply_symm_apply, Φ.apply_symm_apply,
      Φ.apply_symm_apply])
  obtain ⟨Ek, hEkm, Bk, hBkm, hEk_disj, hEk_sep, hBk_disj, hΦEk, hBk_cover⟩ :=
    partition_local_separable Φ hΦ_mul hΦ_mul_eq hΦ_int hloc
  -- Step 3: Exhaust each Bk k by pairwise disjoint self-supporting compact sets Kkr k r
  choose Kkr hKkrc hKkr_sub hKkr_disj hKkr_supp hKkr_null using
    fun k => exhaust_selfSupporting_compact μ (hBkm k)
  -- Pull back Kkr k r to pairwise disjoint Borel Ekr k r ⊆ Ek k
  have hEkr0_ex : ∀ k r, ∃ (E : Set UnitInterval) (hE : MeasurableSet E),
      lpInd unitMeasure E hE =
        Φ.symm (lpInd μ (Kkr k r) (hKkrc k r).isClosed.measurableSet) := fun k r =>
    idempotent_borel_set unitMeasure _ (by
      have hm : lpMul μ (lpInd μ (Kkr k r) (hKkrc k r).isClosed.measurableSet)
          (lpInd μ (Kkr k r) (hKkrc k r).isClosed.measurableSet) =
          lpInd μ (Kkr k r) (hKkrc k r).isClosed.measurableSet := Lp.ext_iff.mpr (by
        filter_upwards [lpMul_ae μ (lpInd μ (Kkr k r) (hKkrc k r).isClosed.measurableSet)
          (lpInd μ (Kkr k r) (hKkrc k r).isClosed.measurableSet),
          lpInd_ae μ (Kkr k r) (hKkrc k r).isClosed.measurableSet] with φ k1 k2
        rw [k1, k2]; by_cases h : φ ∈ Kkr k r <;> simp [h])
      have h2 := congr_arg Φ.symm hm
      rw [hΨ_mul_eq] at h2
      filter_upwards [Lp.ext_iff.mp h2, lpMul_ae unitMeasure
        (Φ.symm (lpInd μ (Kkr k r) (hKkrc k r).isClosed.measurableSet))
        (Φ.symm (lpInd μ (Kkr k r) (hKkrc k r).isClosed.measurableSet))] with x k1 k2
      rw [← k2, k1])
  choose Ekr0 hEkr0m hEkr0_eq using hEkr0_ex
  let Ekr : ℕ → ℕ → Set UnitInterval := fun k r =>
    (Ekr0 k r ∩ Ek k) \ ⋃ j ∈ Finset.range r, Ekr0 k j
  have hEkrm : ∀ k r, MeasurableSet (Ekr k r) := fun k r =>
    ((hEkr0m k r).inter (hEkm k)).diff (Finset.measurableSet_biUnion _ fun j _ => hEkr0m k j)
  have hΦEkr : ∀ k r, Φ (lpInd unitMeasure (Ekr k r) (hEkrm k r)) =
      lpInd μ (Kkr k r) (hKkrc k r).isClosed.measurableSet := fun k r => by
    have hKm := (hKkrc k r).isClosed.measurableSet
    have h1 : lpInd unitMeasure (Ekr0 k r ∩ Ek k) ((hEkr0m k r).inter (hEkm k)) =
        lpInd unitMeasure (Ekr0 k r) (hEkr0m k r) := by
      have hmul : lpInd unitMeasure (Ekr0 k r ∩ Ek k) ((hEkr0m k r).inter (hEkm k)) =
          lpMul unitMeasure (lpInd unitMeasure (Ekr0 k r) (hEkr0m k r))
            (lpInd unitMeasure (Ek k) (hEkm k)) := Lp.ext_iff.mpr (by
        filter_upwards [lpInd_ae unitMeasure (Ekr0 k r ∩ Ek k) ((hEkr0m k r).inter (hEkm k)),
          lpMul_ae unitMeasure (lpInd unitMeasure (Ekr0 k r) (hEkr0m k r))
            (lpInd unitMeasure (Ek k) (hEkm k)),
          lpInd_ae unitMeasure (Ekr0 k r) (hEkr0m k r),
          lpInd_ae unitMeasure (Ek k) (hEkm k)] with x k1 k2 k3 k4
        rw [k1, k2, k3, k4]
        by_cases a1 : x ∈ Ekr0 k r <;> by_cases a2 : x ∈ Ek k <;> simp [a1, a2])
      rw [hmul, hEkr0_eq k r]
      apply Φ.injective
      rw [hΦ_mul_eq, Φ.apply_symm_apply, hΦEk k]
      exact Lp.ext_iff.mpr (by
        filter_upwards [lpMul_ae μ (lpInd μ (Kkr k r) hKm) (lpInd μ (Bk k) (hBkm k)),
          lpInd_ae μ (Kkr k r) hKm, lpInd_ae μ (Bk k) (hBkm k)] with φ k1 k2 k3
        rw [k1, k2, k3]
        by_cases h : φ ∈ Kkr k r
        · simp [indicator_of_mem h, indicator_of_mem (hKkr_sub k r h)]
        · simp [indicator_of_notMem h])
    have hinter0 : ∀ j < r, unitMeasure (Ekr0 k r ∩ Ekr0 k j) = 0 := fun j hj => by
      have hKj := (hKkrc k j).isClosed.measurableSet
      have h0 : lpMul μ (lpInd μ (Kkr k r) hKm) (lpInd μ (Kkr k j) hKj) = 0 :=
        Lp.ext_iff.mpr (by
          filter_upwards [lpMul_ae μ (lpInd μ (Kkr k r) hKm) (lpInd μ (Kkr k j) hKj),
            lpInd_ae μ (Kkr k r) hKm, lpInd_ae μ (Kkr k j) hKj, coeFn_zero' μ ℝ ⊤]
            with φ k1 k2 k3 k4
          rw [k1, k2, k3, k4]
          by_cases h : φ ∈ Kkr k r
          · simp [indicator_of_mem h,
              indicator_of_notMem (Set.disjoint_left.mp (hKkr_disj k (ne_of_gt hj)) h)]
          · simp [indicator_of_notMem h])
      have h2 : lpMul unitMeasure (lpInd unitMeasure (Ekr0 k r) (hEkr0m k r))
          (lpInd unitMeasure (Ekr0 k j) (hEkr0m k j)) = 0 := by
        rw [hEkr0_eq k r, hEkr0_eq k j, ← hΨ_mul_eq, h0, map_zero]
      suffices h : ∀ᵐ x ∂unitMeasure, ¬ (x ∈ Ekr0 k r ∧ x ∈ Ekr0 k j) from measure_mono_null (fun x hx => fun h' : ¬ (x ∈ Ekr0 k r ∧ x ∈ Ekr0 k j) => h' hx) (ae_iff.mp h)
      filter_upwards [Lp.ext_iff.mp h2,
        lpMul_ae unitMeasure (lpInd unitMeasure (Ekr0 k r) (hEkr0m k r))
          (lpInd unitMeasure (Ekr0 k j) (hEkr0m k j)),
        lpInd_ae unitMeasure (Ekr0 k r) (hEkr0m k r),
        lpInd_ae unitMeasure (Ekr0 k j) (hEkr0m k j),
        coeFn_zero' unitMeasure ℝ ⊤] with x k1 k2 k3 k4 k5 hm
      rw [k2, k3, k4, k5, indicator_of_mem hm.1, indicator_of_mem hm.2] at k1
      norm_num at k1
    have hdiff0 : unitMeasure ((Ekr0 k r ∩ Ek k) \ Ekr k r) = 0 := by
      have hsub : (Ekr0 k r ∩ Ek k) \ Ekr k r ⊆
          ⋃ j ∈ Finset.range r, (Ekr0 k r ∩ Ekr0 k j) := fun x ⟨hx1, hx2⟩ => by
        have : x ∈ ⋃ j ∈ Finset.range r, Ekr0 k j := by by_contra h; exact hx2 ⟨hx1, h⟩
        rcases mem_iUnion₂.mp this with ⟨j, hj, hxj⟩
        exact mem_iUnion₂.mpr ⟨j, hj, hx1.1, hxj⟩
      exact measure_mono_null hsub (nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le _ _).trans_eq
        (Finset.sum_eq_zero fun j hj => hinter0 j (Finset.mem_range.mp hj))))
    have h2 : lpInd unitMeasure (Ekr k r) (hEkrm k r) =
        lpInd unitMeasure (Ekr0 k r ∩ Ek k) ((hEkr0m k r).inter (hEkm k)) := Lp.ext_iff.mpr (by
      filter_upwards [lpInd_ae unitMeasure (Ekr k r) (hEkrm k r),
        lpInd_ae unitMeasure (Ekr0 k r ∩ Ek k) ((hEkr0m k r).inter (hEkm k)),
        (compl_mem_ae_iff.mpr hdiff0)] with x k1 k2 k3
      rw [k1, k2]
      by_cases h : x ∈ Ekr k r
      · simp [indicator_of_mem h, indicator_of_mem h.1]
      · have h0 : x ∉ Ekr0 k r ∩ Ek k := fun h' => k3 ⟨h', h⟩
        simp [indicator_of_notMem h, indicator_of_notMem h0])
    rw [h2, h1, hEkr0_eq k r, Φ.apply_symm_apply]
  -- Step 4: Apply local_piece_borel_iso on every pair p = (k, r) : ℕ × ℕ and glue!
  choose Xp Sp ep hXpm hXp_sub hXp_null hSpm hSp_sub hSp_null hmeas_p hmp_p hinter_p using
    fun p : ℕ × ℕ => local_piece_borel_iso hA hμ Φ hΦ_mul hΦ_A hΦ_int
      (hEkm p.1) (hEkrm p.1 p.2) (Set.sdiff_subset.trans Set.inter_subset_right) (hEk_sep p.1)
      (hBkm p.1) (hKkrc p.1 p.2) (hKkr_sub p.1 p.2) (hKkr_supp p.1 p.2)
      (hΦEk p.1) (hΦEkr p.1 p.2)
  have hEkr_disj : Pairwise (Function.onFun Disjoint fun p : ℕ × ℕ => Ekr p.1 p.2) := by
    rintro ⟨k1, r1⟩ ⟨k2, r2⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    by_cases hk : k1 = k2
    · subst hk
      have hr : r1 ≠ r2 := fun h => hne (Prod.ext rfl h)
      rcases lt_trichotomy r1 r2 with hlt | heq | hgt
      · exact hx2.2 (mem_iUnion₂.mpr ⟨r1, Finset.mem_range.mpr hlt, hx1.1.1⟩)
      · exact hr heq
      · exact hx1.2 (mem_iUnion₂.mpr ⟨r2, Finset.mem_range.mpr hgt, hx2.1.1⟩)
    · exact Set.disjoint_left.mp (hEk_disj hk) hx1.1.2 hx2.1.2
  have hKkr_disj_all : Pairwise (Function.onFun Disjoint fun p : ℕ × ℕ => Kkr p.1 p.2) := by
    rintro ⟨k1, r1⟩ ⟨k2, r2⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro φ h1 h2
    by_cases hk : k1 = k2
    · subst hk
      exact Set.disjoint_left.mp (hKkr_disj k1 fun h => hne (Prod.ext rfl h)) h1 h2
    · exact Set.disjoint_left.mp (hBk_disj hk) (hKkr_sub k1 r1 h1) (hKkr_sub k2 r2 h2)
  have hXp_disj : Pairwise (Function.onFun Disjoint Xp) :=
    fun p q hpq => (hEkr_disj hpq).mono (hXp_sub p) (hXp_sub q)
  have hSp_disj : Pairwise (Function.onFun Disjoint Sp) :=
    fun p q hpq => (hKkr_disj_all hpq).mono (hSp_sub p) (hSp_sub q)
  let X₀ : Set UnitInterval := ⋃ p : ℕ × ℕ, Xp p
  let S₀ : Set (GelfandSpectrum unitMeasure A) := ⋃ p : ℕ × ℕ, Sp p
  have hX₀m : MeasurableSet X₀ := MeasurableSet.iUnion hXpm
  have hS₀m : MeasurableSet S₀ := MeasurableSet.iUnion hSpm
  have hS₀_compl : μ S₀ᶜ = 0 := by
    have hsub : S₀ᶜ ⊆ (⋃ k, Bk k)ᶜ ∪ (⋃ k, (Bk k \ ⋃ r, Kkr k r)) ∪
        (⋃ p : ℕ × ℕ, (Kkr p.1 p.2 \ Sp p)) := fun φ hφ => by
      by_cases h1 : φ ∈ ⋃ k, Bk k
      · rcases mem_iUnion.mp h1 with ⟨k, hφB⟩
        by_cases h2 : φ ∈ ⋃ r, Kkr k r
        · rcases mem_iUnion.mp h2 with ⟨r, hφK⟩
          exact Or.inr (mem_iUnion.mpr ⟨(k, r), hφK, fun hS => hφ (mem_iUnion.mpr ⟨(k, r), hS⟩)⟩)
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hφB, h2⟩))
      · exact Or.inl (Or.inl h1)
    exact measure_mono_null hsub (measure_union_null
      (measure_union_null hBk_cover (measure_iUnion_null hKkr_null))
      (measure_iUnion_null hSp_null))
  have hX₀_compl : unitMeasure X₀ᶜ = 0 := by
    have hmX₀ : unitMeasure X₀ = 1 := by
      rw [measure_iUnion hXp_disj hXpm]
      have heq : ∀ p : ℕ × ℕ, unitMeasure (Xp p) = μ (Sp p) := fun p => by
        have h := hmp_p p Set.univ (by simpa using hXpm p); simpa [Set.image_univ, (ep p).range_eq_univ] using h
      simp_rw [heq, ← measure_iUnion hSp_disj hSpm]
      exact (prob_compl_eq_zero_iff hS₀m).mp hS₀_compl
    exact (prob_compl_eq_zero_iff hX₀m).mpr hmX₀
  exact glue_borel_pieces_completedIso hA Xp Sp ep hXpm hSpm hXp_disj hSp_disj
    hmeas_p hmp_p hinter_p hX₀m hS₀m hX₀_compl hS₀_compl

end CompletedBackward

theorem main_proof :
    (∀ A : Set (Lp ℝ ⊤ unitMeasure), IsClosedRealSubalgebra unitMeasure A →
      ∃! μ, IsInducedGelfandMeasure unitMeasure A μ) ∧
    (∀ A : Set (Lp ℝ ⊤ unitMeasure), IsClosedRealSubalgebra unitMeasure A →
      ∀ μ, IsInducedGelfandMeasure unitMeasure A μ →
        (AreNaturallyIsomorphicLinfty unitMeasure A μ ↔ IsWeakStarDense unitMeasure A)) ∧
    (∀ A : Set (Lp ℝ ⊤ unitMeasure), IsClosedRealSubalgebra unitMeasure A →
      ∀ μ, IsInducedGelfandMeasure unitMeasure A μ →
        (AreNaturallyIsomorphicCompleted unitMeasure A μ ↔
          IsWeakStarDense unitMeasure A ∧ IsLocallyNormSeparable unitMeasure A)) ∧
    (¬ ∀ A : Set (Lp ℝ ⊤ unitMeasure),
        IsClosedRealSubalgebra unitMeasure A →
        SeparatesPointsContinuously unitMeasure A →
        ∀ μ, IsInducedGelfandMeasure unitMeasure A μ →
          AreNaturallyIsomorphicCompleted unitMeasure A μ) ∧
    (∀ A : Set (Lp ℝ ⊤ unitMeasure),
      IsClosedRealSubalgebra unitMeasure A →
      SeparatesPointsContinuously unitMeasure A →
      ∀ μ, IsInducedGelfandMeasure unitMeasure A μ →
        AreNaturallyIsomorphicLinfty unitMeasure A μ) :=
  ⟨fun _ hA => existsUnique_inducedGelfandMeasure unitMeasure hA,
   fun _ hA _ hμ => linftyIso_iff_weakStarDense unitMeasure hA hμ,
   fun _ hA _ hμ =>
     ⟨weakStarDense_and_locallySeparable_of_completedIso hA hμ,
      fun ⟨hwd, hloc⟩ => completedIso_of_weakStarDense_and_locallySeparable hA hμ hwd hloc⟩,
   not_forall_separatesPoints_completedIso,
   fun _ hA hsep _ hμ =>
     (linftyIso_iff_weakStarDense unitMeasure hA hμ).mpr
       (weakStarDense_of_separatesPointsContinuously unitMeasure hA hsep)⟩


end MO314625

/-- Solution to MathOverflow 314625. -/
theorem OMA.solution : type_of% @OMA.S_mo_314625.main :=
  MO314625.main_proof

end
