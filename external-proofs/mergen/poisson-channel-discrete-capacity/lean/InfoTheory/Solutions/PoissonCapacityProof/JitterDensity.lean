import InfoTheory.Problems.PoissonChannelDiscreteCapacity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Real

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

/-- In the variance-stabilized coordinate the count `y` occupies this interval. -/
noncomputable def jitterCell (y : ℕ) : Set ℝ :=
  Ico (2 * Real.sqrt (y : ℝ)) (2 * Real.sqrt ((y : ℝ) + 1))

noncomputable def jitterWidth (y : ℕ) : ℝ :=
  2 * Real.sqrt ((y : ℝ) + 1) - 2 * Real.sqrt (y : ℝ)

theorem jitterWidth_pos (y : ℕ) : 0 < jitterWidth y := by
  unfold jitterWidth
  have h := Real.sqrt_lt_sqrt (show 0 ≤ (y : ℝ) by positivity)
    (show (y : ℝ) < (y : ℝ) + 1 by linarith)
  linarith

theorem measurableSet_jitterCell (y : ℕ) : MeasurableSet (jitterCell y) :=
  measurableSet_Ico

theorem volume_jitterCell (y : ℕ) : volume (jitterCell y) = ENNReal.ofReal (jitterWidth y) :=
  Real.volume_Ico

theorem volumeReal_jitterCell (y : ℕ) : volume.real (jitterCell y) = jitterWidth y := by
  rw [Measure.real, volume_jitterCell, ENNReal.toReal_ofReal (jitterWidth_pos y).le]

theorem mem_jitterCell_iff {t : ℝ} {y : ℕ} :
    t ∈ jitterCell y ↔ 0 ≤ t ∧ ⌊(t / 2) ^ 2⌋₊ = y := by
  have h₁ := Real.sq_sqrt (show 0 ≤ (y : ℝ) by positivity)
  have h₂ := Real.sq_sqrt (show 0 ≤ (y : ℝ) + 1 by positivity)
  have hl := Real.sqrt_nonneg (y : ℝ)
  have hr := Real.sqrt_nonneg ((y : ℝ) + 1)
  rw [Nat.floor_eq_iff (sq_nonneg _)]
  change (2 * Real.sqrt (y : ℝ) ≤ t ∧ t < 2 * Real.sqrt ((y : ℝ) + 1)) ↔ _
  constructor
  · rintro ⟨hlo, hhi⟩
    have ht : 0 ≤ t := by linarith
    have hlo' : Real.sqrt (y : ℝ) ≤ t / 2 := by linarith
    have hhi' : t / 2 < Real.sqrt ((y : ℝ) + 1) := by linarith
    refine ⟨ht, ?_, ?_⟩
    · rw [← h₁]
      exact pow_le_pow_left₀ hl hlo' 2
    · rw [← h₂]
      exact pow_lt_pow_left₀ hhi' (by positivity) (by decide)
  · rintro ⟨ht, hlo, hhi⟩
    rw [← h₁] at hlo
    rw [← h₂] at hhi
    have hlo' : Real.sqrt (y : ℝ) ≤ t / 2 := by
      by_contra! h
      exact (not_lt_of_ge hlo) (pow_lt_pow_left₀ h (by positivity) (by decide))
    have hhi' : t / 2 < Real.sqrt ((y : ℝ) + 1) := by
      by_contra! h
      exact (not_le_of_gt hhi) (pow_le_pow_left₀ hr h 2)
    constructor <;> linarith

theorem pairwiseDisjoint_jitterCell : Pairwise (Disjoint on jitterCell) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro t hi hj
  exact hij ((mem_jitterCell_iff.1 hi).2.symm.trans (mem_jitterCell_iff.1 hj).2)

theorem iUnion_jitterCell : (⋃ y : ℕ, jitterCell y) = Ici (0 : ℝ) := by
  ext t
  constructor
  · intro ht
    obtain ⟨y, hy⟩ := mem_iUnion.1 ht
    exact (mem_jitterCell_iff.1 hy).1
  · intro ht
    exact mem_iUnion.2 ⟨⌊(t / 2) ^ 2⌋₊, mem_jitterCell_iff.2 ⟨ht, rfl⟩⟩

/-- The coefficient (c_y) extended as a step function on the stabilized coordinate. -/
noncomputable def jitterStep (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then c ⌊(t / 2) ^ 2⌋₊ else 0

theorem jitterStep_eq_on (c : ℕ → ℝ) {t : ℝ} {y : ℕ} (hy : t ∈ jitterCell y) :
    jitterStep c t = c y := by
  obtain ⟨ht, hy⟩ := mem_jitterCell_iff.1 hy
  simp [jitterStep, ht, hy]

theorem jitterStep_eq_zero (c : ℕ → ℝ) {t : ℝ} (ht : t < 0) :
    jitterStep c t = 0 := by simp [jitterStep, not_le.mpr ht]

theorem integrate_eq_tsum_jitterCell {f : ℝ → ℝ}
    (hzero : ∀ t < 0, f t = 0)
    (hint : ∀ y, IntegrableOn f (jitterCell y))
    (hsum : Summable fun y => ∫ t in jitterCell y, ‖f t‖) :
    Integrable f ∧ HasSum (fun y => ∫ t in jitterCell y, f t) (∫ t, f t) := by
  have h := integrableOn_iUnion_of_summable_integral_norm hint hsum
  have hind : (Ici (0 : ℝ)).indicator f = f := by
    ext t
    by_cases ht : 0 ≤ t
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht, hzero t (lt_of_not_ge ht)]
  constructor
  · rw [← hind, integrable_indicator_iff measurableSet_Ici, ← iUnion_jitterCell]
    exact h
  · have hh := hasSum_integral_iUnion measurableSet_jitterCell pairwiseDisjoint_jitterCell h
    rwa [iUnion_jitterCell, ← integral_indicator measurableSet_Ici, hind] at hh

theorem jitterStep_integral_cell (c : ℕ → ℝ) (y : ℕ) :
    (∫ t in jitterCell y, jitterStep c t) = jitterWidth y * c y := by
  rw [setIntegral_congr_fun (measurableSet_jitterCell y) (fun _ ht => jitterStep_eq_on c ht),
    setIntegral_const, smul_eq_mul, volumeReal_jitterCell]

theorem jitterStep_integrable_hasSum (c : ℕ → ℝ)
    (h : Summable (fun y => jitterWidth y * c y)) :
    Integrable (jitterStep c) ∧ HasSum (fun y => jitterWidth y * c y) (∫ t, jitterStep c t) := by
  have hcell (y : ℕ) : IntegrableOn (jitterStep c) (jitterCell y) :=
    by
      have hc : IntegrableOn (fun _ : ℝ => c y) (jitterCell y) :=
        integrableOn_const (by rw [volume_jitterCell]; exact ENNReal.ofReal_ne_top)
      exact hc.congr_fun (fun _ ht => (jitterStep_eq_on c ht).symm) (measurableSet_jitterCell y)
  have hnorm (y : ℕ) :
      (∫ t in jitterCell y, ‖jitterStep c t‖) = ‖jitterWidth y * c y‖ := by
    rw [setIntegral_congr_fun (measurableSet_jitterCell y)
      (fun _ ht => congrArg norm (jitterStep_eq_on c ht)), setIntegral_const, volumeReal_jitterCell,
      smul_eq_mul, norm_mul, Real.norm_of_nonneg (jitterWidth_pos y).le]
  have hs := integrate_eq_tsum_jitterCell (fun _ ht => jitterStep_eq_zero c ht) hcell
    (by simpa only [hnorm] using h.norm)
  simpa only [jitterStep_integral_cell] using hs

/-- The count distribution `p` spread uniformly within its stabilized cells. -/
noncomputable def jitterDensity (p : ℕ → ℝ) : ℝ → ℝ :=
  jitterStep (fun y => p y / jitterWidth y)

theorem jitterDensity_nonneg {p : ℕ → ℝ} (hp : ∀ y, 0 ≤ p y) (t : ℝ) :
    0 ≤ jitterDensity p t := by
  by_cases ht : 0 ≤ t
  · simp only [jitterDensity, jitterStep, ite_true, ht]
    exact div_nonneg (hp _) (jitterWidth_pos _).le
  · simp [jitterDensity, jitterStep, ht]

theorem jitterDensity_eq_on (p : ℕ → ℝ) {t : ℝ} {y : ℕ} (hy : t ∈ jitterCell y) :
    jitterDensity p t = p y / jitterWidth y :=
  jitterStep_eq_on _ hy

theorem jitterDensity_integrable_integral {p : ℕ → ℝ} (hp : Summable p) :
    Integrable (jitterDensity p) ∧ (∫ t, jitterDensity p t) = ∑' y, p y := by
  have h (y : ℕ) : jitterWidth y * (p y / jitterWidth y) = p y := by
    rw [mul_div_cancel₀ _ (jitterWidth_pos y).ne']
  have hh := jitterStep_integrable_hasSum (fun y => p y / jitterWidth y)
    (by simpa only [h] using hp)
  rw [jitterDensity]
  exact ⟨hh.1, by simpa only [h] using hh.2.tsum_eq.symm⟩

theorem jitterDensity_integral_one {p : ℕ → ℝ} (hp : HasSum p 1) :
    (∫ t, jitterDensity p t) = 1 :=
  (jitterDensity_integrable_integral hp.summable).2.trans hp.tsum_eq

theorem jitterDensity_eq_zero (p : ℕ → ℝ) {t : ℝ} (ht : t < 0) :
    jitterDensity p t = 0 :=
  jitterStep_eq_zero _ ht

theorem jitterDensity_abs_sub (p q : ℕ → ℝ) (t : ℝ) :
    |jitterDensity p t - jitterDensity q t| =
      jitterDensity (fun y => |p y - q y|) t := by
  by_cases ht : 0 ≤ t
  · simp only [jitterDensity, jitterStep, ht, ite_true]
    rw [← sub_div, abs_div, abs_of_pos (jitterWidth_pos _)]
  · simp [jitterDensity, jitterStep, ht]

/-- Uniform jitter preserves the output (L^1) distance exactly. -/
theorem jitterDensity_integral_abs_sub {p q : ℕ → ℝ}
    (hp : Summable p) (hq : Summable q) :
    (∫ t, |jitterDensity p t - jitterDensity q t|) = ∑' y, |p y - q y| := by
  simp_rw [jitterDensity_abs_sub]
  exact (jitterDensity_integrable_integral (by simpa [Real.norm_eq_abs] using (hp.sub hq).norm)).2

theorem jitter_entropy_coefficient (p : ℝ) (y : ℕ) :
    jitterWidth y * (-(p / jitterWidth y) * Real.log (p / jitterWidth y)) =
      -p * Real.log p + p * Real.log (jitterWidth y) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [Real.log_div hp (jitterWidth_pos y).ne']
  rw [show jitterWidth y * (-(p / jitterWidth y) *
      (Real.log p - Real.log (jitterWidth y))) =
      -(jitterWidth y * (p / jitterWidth y)) *
        (Real.log p - Real.log (jitterWidth y)) by ring]
  rw [mul_div_cancel₀ _ (jitterWidth_pos y).ne']
  ring

/-- The differential entropy of the jitter adds the expected log of the cell width
to the discrete entropy in nats. -/
theorem jitterDensity_entropy {p : ℕ → ℝ}
    (hp : Summable (fun y => -p y * Real.log (p y)))
    (hw : Summable (fun y => p y * Real.log (jitterWidth y))) :
    Integrable (fun t => -jitterDensity p t * Real.log (jitterDensity p t)) ∧
    (∫ t, -jitterDensity p t * Real.log (jitterDensity p t)) =
      (∑' y, -p y * Real.log (p y)) + ∑' y, p y * Real.log (jitterWidth y) := by
  let c (y : ℕ) := -(p y / jitterWidth y) * Real.log (p y / jitterWidth y)
  have heq (t : ℝ) : -jitterDensity p t * Real.log (jitterDensity p t) = jitterStep c t := by
    by_cases ht : 0 ≤ t <;> simp [jitterDensity, jitterStep, c, ht]
  have hcoeff (y : ℕ) : jitterWidth y * c y =
      -p y * Real.log (p y) + p y * Real.log (jitterWidth y) :=
    jitter_entropy_coefficient _ _
  have hs := jitterStep_integrable_hasSum c (by simpa only [hcoeff] using hp.add hw)
  simp_rw [heq]
  exact ⟨hs.1, by simpa only [hcoeff, hp.tsum_add hw] using hs.2.tsum_eq.symm⟩

theorem jitterDensity_finsetSum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (p : ι → ℕ → ℝ) (t : ℝ) :
    jitterDensity (fun y => ∑ i ∈ s, w i * p i y) t =
      ∑ i ∈ s, w i * jitterDensity (p i) t := by
  by_cases ht : 0 ≤ t
  · simp only [jitterDensity, jitterStep, ht, ite_true, Finset.sum_div, mul_div_assoc]
  · simp [jitterDensity, jitterStep, ht]

theorem log_gaussianPDFReal_one (center t : ℝ) :
    Real.log (ProbabilityTheory.gaussianPDFReal center 1 t) =
      -Real.log (Real.sqrt (2 * Real.pi)) - (t - center) ^ 2 / 2 := by
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one]
  rw [Real.log_mul (inv_ne_zero hpi.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  ring

/-- Relative entropy to a variance-one Gaussian is determined by the differential
entropy and second moment around the Gaussian center. -/
theorem jitterDensity_relativeEntropy_gaussian {p : ℕ → ℝ} (hp : HasSum p 1)
    (he : Summable (fun y => -p y * Real.log (p y)))
    (hw : Summable (fun y => p y * Real.log (jitterWidth y)))
    (center : ℝ) (hm : Integrable (fun t => jitterDensity p t * (t - center) ^ 2)) :
    let f := jitterDensity p
    let g := ProbabilityTheory.gaussianPDFReal center 1
    Integrable (fun t => f t * (Real.log (f t) - Real.log (g t)) - f t + g t) ∧
      (∫ t, f t * (Real.log (f t) - Real.log (g t)) - f t + g t) =
        Real.log (Real.sqrt (2 * Real.pi)) + (∫ t, f t * (t - center) ^ 2) / 2 -
          ((∑' y, -p y * Real.log (p y)) + ∑' y, p y * Real.log (jitterWidth y)) := by
  dsimp only
  let f := jitterDensity p
  let g := ProbabilityTheory.gaussianPDFReal center 1
  let a := Real.log (Real.sqrt (2 * Real.pi))
  have hf : Integrable f := (jitterDensity_integrable_integral hp.summable).1
  have hf1 : (∫ t, f t) = 1 := jitterDensity_integral_one hp
  have hg : Integrable g := ProbabilityTheory.integrable_gaussianPDFReal center 1
  have hg1 : (∫ t, g t) = 1 :=
    ProbabilityTheory.integral_gaussianPDFReal_eq_one center one_ne_zero
  have hentropy := jitterDensity_entropy he hw
  have heq (t : ℝ) :
      f t * (Real.log (f t) - Real.log (g t)) - f t + g t =
        -(-f t * Real.log (f t)) + a * f t + (f t * (t - center) ^ 2) / 2 - f t + g t := by
    rw [log_gaussianPDFReal_one]
    dsimp only [a]
    ring
  change Integrable (fun t => f t * (Real.log (f t) - Real.log (g t)) - f t + g t) ∧
    (∫ t, f t * (Real.log (f t) - Real.log (g t)) - f t + g t) =
      a + (∫ t, f t * (t - center) ^ 2) / 2 -
        ((∑' y, -p y * Real.log (p y)) + ∑' y, p y * Real.log (jitterWidth y))
  simp_rw [heq]
  have ha : Integrable (fun t => a * f t) := hf.const_mul _
  have hm' : Integrable (fun t => f t * (t - center) ^ 2 / 2) := hm.div_const _
  have h₁ : Integrable (fun t => -(-f t * Real.log (f t))) := hentropy.1.neg
  have h₂ : Integrable (fun t => -(-f t * Real.log (f t)) + a * f t) := h₁.add ha
  have h₃ := h₂.add hm'
  have h₄ := h₃.sub hf
  refine ⟨h₄.add hg, ?_⟩
  have h_add := integral_add h₄ hg
  have h_sub := integral_sub h₃ hf
  have h_second := integral_add h₂ hm'
  have h_first := integral_add h₁ ha
  simp only [Pi.add_apply, Pi.sub_apply] at h_add h_sub h_second h_first
  rw [h_add, h_sub, h_second, h_first, integral_neg, integral_const_mul, integral_div, hf1, hg1]
  rw [show (∫ t, -f t * Real.log (f t)) = _ from hentropy.2]
  ring

theorem jitterWidth_sum_range (N : ℕ) :
    (∑ y ∈ Finset.range N, jitterWidth y) = 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    unfold jitterWidth
    ring

/-- Count probabilities obtained by binning the uniform law at a cell boundary. -/
noncomputable def uniformJitterMass (N y : ℕ) : ℝ :=
  if y < N then jitterWidth y / (2 * Real.sqrt (N : ℝ)) else 0

theorem uniformJitterMass_hasSum {N : ℕ} (hN : 0 < N) : HasSum (uniformJitterMass N) 1 := by
  have hne : 2 * Real.sqrt (N : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have hsupport (y : ℕ) (hy : y ∉ Finset.range N) : uniformJitterMass N y = 0 :=
    ite_eq_right_iff.mpr fun h => False.elim (hy (Finset.mem_range.mpr h))
  have h : HasSum (uniformJitterMass N) (∑ y ∈ Finset.range N, uniformJitterMass N y) :=
    hasSum_sum_of_ne_finset_zero hsupport
  have hh : (∑ y ∈ Finset.range N, uniformJitterMass N y) = 1 := by
    calc
      _ = ∑ y ∈ Finset.range N, jitterWidth y / (2 * Real.sqrt (N : ℝ)) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        simp [uniformJitterMass, Finset.mem_range.mp hy]
      _ = 1 := by rw [← Finset.sum_div, jitterWidth_sum_range, div_self hne]
  exact hh ▸ h

theorem jitterDensity_uniformJitterMass (N : ℕ) :
    jitterDensity (uniformJitterMass N) =
      (Ico 0 (2 * Real.sqrt (N : ℝ))).indicator (fun _ => (2 * Real.sqrt (N : ℝ))⁻¹) := by
  ext t
  by_cases ht : 0 ≤ t
  · have hfloor : ⌊(t / 2) ^ 2⌋₊ < N ↔ t < 2 * Real.sqrt (N : ℝ) := by
      rw [Nat.floor_lt (sq_nonneg _)]
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
      have ht' : 0 ≤ t / 2 := by positivity
      have hs : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      constructor
      · intro h
        rw [← hsq] at h
        by_contra! h'
        have hl : Real.sqrt (N : ℝ) ≤ t / 2 := by linarith
        exact (not_lt_of_ge (pow_le_pow_left₀ hs hl 2)) h
      · intro h
        rw [← hsq]
        exact pow_lt_pow_left₀ (by linarith : t / 2 < Real.sqrt (N : ℝ)) ht' (by decide)
    by_cases hu : t < 2 * Real.sqrt (N : ℝ)
    · have hmem : t ∈ Ico 0 (2 * Real.sqrt (N : ℝ)) := ⟨ht, hu⟩
      simp only [jitterDensity, jitterStep, ht, ite_true, uniformJitterMass, hfloor.mpr hu,
        indicator_of_mem hmem]
      rw [div_right_comm, div_self (jitterWidth_pos _).ne', one_div]
    · have hmem : t ∉ Ico 0 (2 * Real.sqrt (N : ℝ)) := fun h => hu h.2
      simp [jitterDensity, jitterStep, uniformJitterMass, ht, hfloor, hu, hmem]
  · rw [jitterDensity_eq_zero _ (lt_of_not_ge ht)]
    symm
    have hn : t ∉ Ico 0 (2 * Real.sqrt (N : ℝ)) := fun h => ht h.1
    exact indicator_of_notMem hn _

/-- The (L^1) cost of replacing the components of a mixture is at most the
weight-averaged component cost. -/
theorem integral_abs_finsetSum_sub_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (f g : ι → ℝ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, Integrable (f i)) (hg : ∀ i ∈ s, Integrable (g i)) :
    (∫ t, |(∑ i ∈ s, w i * f i t) - ∑ i ∈ s, w i * g i t|) ≤
      ∑ i ∈ s, w i * ∫ t, |f i t - g i t| := by
  have hmeas₁ := integrable_finsetSum s (fun i hi => (hf i hi).const_mul (w i))
  have hmeas₂ := integrable_finsetSum s (fun i hi => (hg i hi).const_mul (w i))
  have hint (i : ι) (hi : i ∈ s) :
      Integrable (fun t => w i * |f i t - g i t|) :=
    ((hf i hi).sub (hg i hi)).abs.const_mul _
  have h (t : ℝ) : |(∑ i ∈ s, w i * f i t) - ∑ i ∈ s, w i * g i t| ≤
      ∑ i ∈ s, w i * |f i t - g i t| := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ s, |w i * f i t - w i * g i t| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := Finset.sum_congr rfl fun i hi => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
  calc
    _ ≤ ∫ t, ∑ i ∈ s, w i * |f i t - g i t| :=
      integral_mono (hmeas₁.sub hmeas₂).abs (integrable_finsetSum s hint) h
    _ = _ := by
      rw [integral_finsetSum s hint]
      simp_rw [integral_const_mul]

theorem integral_abs_sub_le_two {f g : ℝ → ℝ} (hf : Integrable f)
    (hg : Integrable g) (hf₀ : ∀ t, 0 ≤ f t) (hg₀ : ∀ t, 0 ≤ g t)
    (hf₁ : (∫ t, f t) = 1) (hg₁ : (∫ t, g t) = 1) :
    (∫ t, |f t - g t|) ≤ 2 := by
  calc
    _ ≤ ∫ t, f t + g t :=
      integral_mono (hf.sub hg).abs (hf.add hg) (fun t => by
        change |f t - g t| ≤ f t + g t
        rw [abs_le]
        constructor <;> linarith [hf₀ t, hg₀ t])
    _ = 2 := by rw [integral_add hf hg, hf₁, hg₁]; norm_num

theorem integral_abs_sub_triangle {f g h : ℝ → ℝ} (hf : Integrable f)
    (hg : Integrable g) (hh : Integrable h) :
    (∫ t, |f t - h t|) ≤ (∫ t, |f t - g t|) + (∫ t, |g t - h t|) := by
  have hfg : Integrable (fun t => |f t - g t|) := (hf.sub hg).abs
  have hgh : Integrable (fun t => |g t - h t|) := (hg.sub hh).abs
  calc
    _ ≤ ∫ t, |f t - g t| + |g t - h t| :=
      integral_mono (hf.sub hh).abs (hfg.add hgh) (fun t => abs_sub_le (f t) (g t) (h t))
    _ = _ := integral_add hfg hgh

/-- Large-intensity components can be approximated uniformly, and the total weight of
the remaining components controls their contribution. -/
theorem jitterDensity_gaussianMixture_l1_le {ι : Type*} [Fintype ι]
    (w : InfoTheory.ProbDist ι) (p : ι → ℕ → ℝ)
    (hp : ∀ i, HasSum (p i) 1) (hp₀ : ∀ i y, 0 ≤ p i y)
    (center : ι → ℝ) (bad : Finset ι) {ε : ℝ} (hε : 0 ≤ ε)
    (hgood : ∀ i ∉ bad,
      (∫ t, |jitterDensity (p i) t - ProbabilityTheory.gaussianPDFReal (center i) 1 t|) ≤ ε) :
    (∫ t, |jitterDensity (fun y => ∑ i, w.pmf i * p i y) t -
      ∑ i, w.pmf i * ProbabilityTheory.gaussianPDFReal (center i) 1 t|) ≤
      ε + 2 * ∑ i ∈ bad, w.pmf i := by
  classical
  let f (i : ι) := jitterDensity (p i)
  let g (i : ι) := ProbabilityTheory.gaussianPDFReal (center i) 1
  have hf (i : ι) : Integrable (f i) := (jitterDensity_integrable_integral (hp i).summable).1
  have hg (i : ι) : Integrable (g i) := ProbabilityTheory.integrable_gaussianPDFReal _ _
  have hbad (i : ι) : (∫ t, |f i t - g i t|) ≤ 2 :=
    integral_abs_sub_le_two (hf i) (hg i) (jitterDensity_nonneg (hp₀ i))
      (ProbabilityTheory.gaussianPDFReal_nonneg _ _) (jitterDensity_integral_one (hp i))
      (ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero)
  simp_rw [jitterDensity_finsetSum]
  calc
    _ ≤ ∑ i, w.pmf i * ∫ t, |f i t - g i t| :=
      integral_abs_finsetSum_sub_le Finset.univ w.pmf f g (fun i _ => w.nonneg i)
        (fun i _ => hf i) (fun i _ => hg i)
    _ ≤ ∑ i, w.pmf i * (ε + if i ∈ bad then 2 else 0) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (w.nonneg i)
      by_cases hi : i ∈ bad
      · simpa [hi] using (hbad i).trans (le_add_of_nonneg_left hε)
      · simpa [hi] using hgood i hi
    _ = _ := by
      have heq (i : ι) : w.pmf i * (if i ∈ bad then (2 : ℝ) else 0) =
          if i ∈ bad then 2 * w.pmf i else 0 := by
        split <;> ring
      have hfilter : Finset.univ.filter (· ∈ bad) = bad := by ext i; simp
      simp only [mul_add, Finset.sum_add_distrib, heq]
      rw [← Finset.sum_mul, w.sum_one, one_mul, ← Finset.sum_filter, hfilter, Finset.mul_sum]

/-- A one-component limit implies the same approximation for mixtures whose mass
at bounded intensities tends to zero. -/
theorem tendsto_jitterDensity_gaussianMixture_l1
    (k : ℕ → ℕ) (w : ∀ m : ℕ, InfoTheory.ProbDist (Fin (k m)))
    (x : ∀ m : ℕ, Fin (k m) → ℝ) (hx : ∀ m i, 0 ≤ x m i)
    (p : ℝ → ℕ → ℝ) (hp : ∀ x, 0 ≤ x → HasSum (p x) 1)
    (hp₀ : ∀ x, 0 ≤ x → ∀ y, 0 ≤ p x y) (center : ℝ → ℝ)
    (hrow : Tendsto (fun x : ℝ =>
      ∫ t, |jitterDensity (p x) t - ProbabilityTheory.gaussianPDFReal (center x) 1 t|)
      atTop (𝓝 0))
    (hsmall : ∀ R : ℝ, Tendsto (fun m : ℕ =>
      ∑ i ∈ Finset.univ.filter (fun i => x m i < R), (w m).pmf i) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ =>
      ∫ t, |jitterDensity (fun y => ∑ i, (w m).pmf i * p (x m i) y) t -
        ∑ i, (w m).pmf i * ProbabilityTheory.gaussianPDFReal (center (x m i)) 1 t|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hrow (ε / 2) (by positivity))
  have hsmall' := Metric.tendsto_nhds.1 (hsmall R) (ε / 4) (by positivity)
  filter_upwards [hsmall'] with m hm
  let bad := Finset.univ.filter (fun i => x m i < R)
  have hgood : ∀ i ∉ bad,
      (∫ t, |jitterDensity (p (x m i)) t -
        ProbabilityTheory.gaussianPDFReal (center (x m i)) 1 t|) ≤ ε / 2 := by
    intro i hi
    have hi' : R ≤ x m i := by simpa [bad] using hi
    have hr := hR (x m i) hi'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hr
    exact hr.le
  have hbound := jitterDensity_gaussianMixture_l1_le (w m) (fun i => p (x m i))
    (fun i => hp _ (hx m i)) (fun i => hp₀ _ (hx m i)) (fun i => center (x m i))
    bad (show 0 ≤ ε / 2 by positivity) hgood
  change dist (∑ i ∈ bad, (w m).pmf i) 0 < ε / 4 at hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ => (w m).nonneg i)] at hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
