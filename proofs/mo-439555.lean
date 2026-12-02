import OMAStatements.S_mo_439555

namespace OMA.Mo439555

open OMA.S_mo_439555 MeasureTheory ProbabilityTheory Filter Set Finset Real
open scoped ENNReal NNReal Topology

local instance : IsProbabilityMeasure standard := by unfold standard; infer_instance

private theorem continuous_largest (n : ℕ) :
    Continuous (@largest n) := by
  unfold largest
  exact Continuous.finset_sup'_apply _ (fun i _ => continuous_apply i)

private theorem continuous_second (n : ℕ) :
    Continuous (@second n) := by
  unfold second
  apply Continuous.finset_sup'_apply _
  intro ij _
  split
  · exact (continuous_apply _).min (continuous_apply _)
  · exact (continuous_apply _).min (continuous_apply _)

private theorem second_ge_min {n : ℕ} (x : Fin (n + 2) → ℝ)
    {i j : Fin (n + 2)} (hij : i ≠ j) : min (x i) (x j) ≤ second x := by
  unfold second
  have h := Finset.le_sup' (s := (univ : Finset (Fin (n + 2) × Fin (n + 2))))
    (f := fun ij => if ij.1 = ij.2 then min (x 0) (x 1) else min (x ij.1) (x ij.2))
    (mem_univ (i, j))
  simpa only [Prod.fst, Prod.snd, if_neg hij] using h

private theorem coordinate_le_largest {n : ℕ} (x : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    x i ≤ largest x := Finset.le_sup' (s := univ) x (mem_univ i)

private theorem second_le_largest {n : ℕ} (x : Fin (n + 2) → ℝ) :
    second x ≤ largest x := by
  apply Finset.sup'_le
  rintro ⟨i, j⟩ _
  split
  · exact (min_le_left _ _).trans (coordinate_le_largest x 0)
  · exact (min_le_left _ _).trans (coordinate_le_largest x i)

private theorem has_largest {n : ℕ} (x : Fin (n + 2) → ℝ) :
    ∃ i, largest x = x i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty x
  exact ⟨i, hi⟩

private def wins {n : ℕ} (i : Fin (n + 2)) (t : ℝ) :
    Set (Fin (n + 2) → ℝ) := {x | ∀ j ≠ i, x j < x i - t}

private theorem measurableSet_wins {n : ℕ} (i : Fin (n + 2)) (t : ℝ) :
    MeasurableSet (wins i t) := by
  have h : wins i t = ⋂ j : {j : Fin (n + 2) // j ≠ i}, {x | x j < x i - t} := by
    ext x
    simp [wins, Subtype.forall]
  rw [h]
  exact MeasurableSet.iInter fun j =>
    measurableSet_lt (f := fun x : Fin (n + 2) → ℝ => x j) (g := fun x => x i - t)
      (by fun_prop) (by fun_prop)

private theorem gap_iff_wins {n : ℕ} (x : Fin (n + 2) → ℝ) {t : ℝ} (_ht : 0 ≤ t) :
    t < gap x ↔ ∃ i, x ∈ wins i t := by
  constructor
  · intro hg
    obtain ⟨i, hi⟩ := has_largest x
    refine ⟨i, fun j hij => ?_⟩
    have hmax : x j ≤ x i := hi ▸ coordinate_le_largest x j
    have hsec := second_ge_min x hij
    rw [min_eq_left hmax] at hsec
    unfold gap at hg
    linarith
  · rintro ⟨i, hi⟩
    have ho : ∀ j ≠ i, x j < x i - t := hi
    have hl : x i ≤ largest x := coordinate_le_largest x i
    have hs : second x < x i - t := by
      rw [second, Finset.sup'_lt_iff]
      rintro ⟨j, k⟩ _
      split
      · by_cases h0 : (0 : Fin (n + 2)) = i
        · have h1 : (1 : Fin (n + 2)) ≠ i := by rw [← h0]; intro H; have h := congrArg Fin.val H; simp at h
          exact (min_le_right _ _).trans_lt (ho 1 h1)
        · exact (min_le_left _ _).trans_lt (ho 0 h0)
      · rename_i hjk
        by_cases hji : j = i
        · exact (min_le_right _ _).trans_lt (ho k (fun hki => hjk (hji.trans hki.symm)))
        · exact (min_le_left _ _).trans_lt (ho j hji)
    unfold gap
    linarith

private theorem disjoint_wins {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {i j : Fin (n + 2)} (hij : i ≠ j) :
    Disjoint (@wins n i t) (wins j t) := by
  refine Set.disjoint_left.2 fun x hx hy => ?_
  have h1 : x j < x i - t := hx j hij.symm
  have h2 : x i < x j - t := hy i hij
  linarith

private theorem measure_wins {n : ℕ} (i : Fin (n + 2)) (t : ℝ) :
    sample n (wins i t) = ∫⁻ y : ℝ, Φ (y - t) ^ (n + 1) ∂standard := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i
  let other : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ => standard
  have he : MeasurePreserving e (sample n) (standard.prod other) :=
    measurePreserving_piFinSuccAbove (fun _ => standard) i
  let s : Set (ℝ × (Fin (n + 1) → ℝ)) := {p | ∀ j, p.2 j < p.1 - t}
  have hs : MeasurableSet s := by
    have h : s = ⋂ j : Fin (n + 1), {p : ℝ × (Fin (n + 1) → ℝ) | p.2 j < p.1 - t} := by
      ext; simp [s]
    rw [h]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) (measurable_fst.sub_const t)
  have hpre : e ⁻¹' s = wins i t := by
    ext x
    change (∀ j : Fin (n + 1), x (i.succAbove j) < x i - t) ↔ ∀ j ≠ i, x j < x i - t
    constructor
    · intro h j hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      exact h k
    · exact fun h j => h _ (Fin.succAbove_ne i j)
  rw [← hpre, ← Measure.map_apply he.measurable hs, he.map_eq, Measure.prod_apply hs]
  apply lintegral_congr
  intro y
  have hfiber : Prod.mk y ⁻¹' s = Set.pi univ (fun _ : Fin (n + 1) => Iio (y - t)) := by
    ext x
    simp [s, Set.mem_pi]
  rw [hfiber, Measure.pi_pi]
  simp [Φ]

private theorem Φ_mono : Monotone Φ :=
  fun _ _ h => measure_mono (Iio_subset_Iio h)

private theorem Φ_le_one (x : ℝ) : Φ x ≤ 1 := by
  unfold Φ
  exact prob_le_one

private theorem Φ_measurable : Measurable Φ := Φ_mono.measurable

-- The winning-coordinate events are disjoint for nonnegative thresholds.
-- Integrating out the other observations gives a power of the Gaussian CDF.
private theorem survival (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    sample n {x | t < gap x} =
      (n + 2 : ℝ≥0∞) * ∫⁻ y : ℝ, Φ y ^ (n + 1) * gaussianPDF 0 1 (y + t) := by
  have hu : {x : Fin (n + 2) → ℝ | t < gap x} = ⋃ i ∈ (univ : Finset (Fin (n + 2))), wins i t := by
    ext x
    simp [gap_iff_wins x ht]
  rw [hu, measure_biUnion_finset (fun _ _ _ _ hij => disjoint_wins ht hij)
    (fun i _ => measurableSet_wins i t)]
  simp only [measure_wins, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
  congr 1
  rw [standard, gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (show Measurable (fun y : ℝ => Φ (y - t) ^ (n + 1)) from
        (Φ_measurable.comp (measurable_id.sub_const t)).pow_const _)]
  let f : ℝ → ℝ≥0∞ := fun y => Φ y ^ (n + 1) * gaussianPDF 0 1 (y + t)
  calc
    (∫⁻ y : ℝ, gaussianPDF 0 1 y * Φ (y - t) ^ (n + 1)) =
        ∫⁻ y : ℝ, f (y - t) := by
      apply lintegral_congr
      intro y
      simp [f, mul_comm]
    _ = ∫⁻ y : ℝ, f y := by
      simpa [sub_eq_add_neg] using lintegral_add_right_eq_self f (-t)

private theorem gaussian_shift (y t : ℝ) :
    gaussianPDF 0 1 (y + t) =
      gaussianPDF 0 1 y * ENNReal.ofReal (exp (-(t * y) - t ^ 2 / 2)) := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

private theorem gaussian_pdf_mass (t : ℝ) : (∫⁻ y : ℝ, gaussianPDF 0 1 (y + t)) = 1 := by
  rw [lintegral_add_right_eq_self]
  exact lintegral_gaussianPDFReal_eq_one 0 one_ne_zero

private theorem gaussian_upper {x : ℝ} (hx : 0 ≤ x) :
    standard (Ici x) ≤ ENNReal.ofReal (exp (-x ^ 2 / 2)) := by
  have hi : Integrable (fun y : ℝ => exp (x * y)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal x
  have hu := measure_ge_le_exp_mul_mgf (μ := standard) (X := fun y : ℝ => y) x hx hi
  change (standard (Ici x)).toReal ≤ _ at hu
  rw [standard, mgf_fun_id_gaussianReal, ← exp_add] at hu
  have hEq : -x * x + ((0 : ℝ) * x + (↑(1 : ℝ≥0) : ℝ) * x ^ 2 / 2) = -x ^ 2 / 2 := by
    push_cast
    ring
  rw [hEq] at hu
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hu

private theorem gaussian_lower {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (gaussianPDFReal 0 1 (x + 1)) ≤ standard (Ici x) := by
  rw [standard, gaussianReal_apply _ one_ne_zero]
  calc
    _ = ∫⁻ _ : ℝ in Icc x (x + 1), ENNReal.ofReal (gaussianPDFReal 0 1 (x + 1)) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      simp
    _ ≤ ∫⁻ y in Icc x (x + 1), gaussianPDF 0 1 y := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      apply ENNReal.ofReal_le_ofReal
      simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
      gcongr <;> linarith [hy.1, hy.2]
    _ ≤ _ := lintegral_mono_set Icc_subset_Ici_self

private theorem tie_null {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j) :
    sample n {x | x i = x j} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i
  let other : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ => standard
  have he : MeasurePreserving e (sample n) (standard.prod other) :=
    measurePreserving_piFinSuccAbove (fun _ => standard) i
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  let s : Set (ℝ × (Fin (n + 1) → ℝ)) := {p | p.1 = p.2 k}
  have hs : MeasurableSet s :=
    measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
  have hpre : e ⁻¹' s = {x | x i = x j} := by
    ext x
    change x i = x (i.succAbove k) ↔ x i = x j
    rw [hk]
  rw [← hpre, ← Measure.map_apply he.measurable hs, he.map_eq, Measure.prod_apply_symm hs]
  have hzero (f : Fin (n + 1) → ℝ) :
      standard ((fun a : ℝ => (a, f)) ⁻¹' s) = 0 := by
    change standard ({f k} : Set ℝ) = 0
    rw [standard, gaussianReal_apply _ one_ne_zero]
    simp
  simp [hzero]

private theorem survival_zero (n : ℕ) : sample n {x | 0 < gap x} = 1 := by
  have hties : ∀ᵐ x ∂sample n, ∀ i j : Fin (n + 2), i ≠ j → x i ≠ x j := by
    simp only [eventually_all]
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij, ae_iff] using tie_null (n := n) hij
  have hg : ∀ᵐ x ∂sample n, 0 < gap x := by
    filter_upwards [hties] with x hx
    obtain ⟨i, hi⟩ := has_largest x
    refine (gap_iff_wins x le_rfl).mpr ⟨i, fun j hj => ?_⟩
    simp only [sub_zero]
    exact lt_of_le_of_ne (hi ▸ coordinate_le_largest x j) (hx j i hj)
  have heq : {x : Fin (n + 2) → ℝ | 0 < gap x} =ᵐ[sample n] univ :=
    hg.mono fun x hx => propext (iff_of_true hx (mem_univ x))
  have : IsProbabilityMeasure (sample n) := by unfold sample; infer_instance
  simpa using measure_congr heq

-- Translating the density rewrites the survival probability as an exponential
-- tilt of this probability measure for the unshifted maximum.
private noncomputable def weighted (n : ℕ) : Measure ℝ :=
  (n + 2 : ℝ≥0∞) • standard.withDensity (fun y => Φ y ^ (n + 1))

private theorem weighted_formula (n : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, g y ∂weighted n) =
      (n + 2 : ℝ≥0∞) * ∫⁻ y, Φ y ^ (n + 1) * (gaussianPDF 0 1 y * g y) := by
  rw [weighted, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (Φ_measurable.pow_const _) hg]
  unfold standard
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      ((Φ_measurable.pow_const _).mul hg)]
  congr 1
  apply lintegral_congr
  intro y
  simp only [Pi.mul_apply]
  ac_rfl

private theorem weighted_univ (n : ℕ) : weighted n univ = 1 := by
  have h := survival n 0 le_rfl
  rw [survival_zero] at h
  calc
    weighted n univ = ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂weighted n := by simp
    _ = 1 := by
      rw [weighted_formula n measurable_const]
      simpa using h.symm

private theorem survival_tilt (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    sample n {x | t < gap x} =
      ∫⁻ y, ENNReal.ofReal (exp (-(t * y) - t ^ 2 / 2)) ∂weighted n := by
  rw [weighted_formula n (by fun_prop), survival n t ht]
  simp only [gaussian_shift]


local instance (n : ℕ) : IsProbabilityMeasure (sample n) := by
  unfold sample
  infer_instance

local instance (n : ℕ) : IsProbabilityMeasure (weighted n) := ⟨weighted_univ n⟩

private noncomputable def tail (n : ℕ) (t : ℝ) : ℝ :=
  (sample n {x | t < gap x}).toReal

private theorem tail_nonneg (n : ℕ) (t : ℝ) : 0 ≤ tail n t := ENNReal.toReal_nonneg

private theorem tail_measurable (n : ℕ) : Measurable (tail n) := by
  apply Antitone.measurable
  intro a b hab
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono (fun x hx => hab.trans_lt hx)

private theorem tail_le (n : ℕ) {t c : ℝ} (ht : 0 ≤ t) :
    tail n t ≤ exp (-(t * c)) + (n + 2 : ℝ) * (Φ c).toReal ^ (n + 1) := by
  let f : ℝ → ℝ≥0∞ := fun y => Φ y ^ (n + 1) * gaussianPDF 0 1 (y + t)
  let g : ℝ → ℝ≥0∞ := fun y => Φ y ^ (n + 1) * gaussianPDF 0 1 y
  have hmass : (n + 2 : ℝ≥0∞) * (∫⁻ y, g y) = 1 := by
    simpa [g] using (survival n 0 le_rfl).symm.trans (survival_zero n)
  have hl :
      (∫⁻ y in Iio c, f y) ≤ Φ c ^ (n + 1) := by
    calc
      _ ≤ ∫⁻ y in Iio c, Φ c ^ (n + 1) * gaussianPDF 0 1 (y + t) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
        exact mul_le_mul_left (pow_le_pow_left₀ zero_le (Φ_mono hy.le) _) _
      _ ≤ ∫⁻ y, Φ c ^ (n + 1) * gaussianPDF 0 1 (y + t) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), gaussian_pdf_mass, mul_one]
  have hh :
      (∫⁻ y in (Iio c)ᶜ, f y) ≤ ENNReal.ofReal (exp (-(t * c))) * ∫⁻ y, g y := by
    calc
      _ ≤ ∫⁻ y in (Iio c)ᶜ, ENNReal.ofReal (exp (-(t * c))) * g y := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Iio.compl] with y hy
        have hy' : c ≤ y := by simpa using hy
        have hxy : -(t * y) - t ^ 2 / 2 ≤ -(t * c) :=
          le_trans (sub_le_self _ (by positivity))
            (neg_le_neg (mul_le_mul_of_nonneg_left hy' ht))
        have he := ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hxy)
        dsimp only [f, g]
        rw [gaussian_shift, ← mul_assoc,
          mul_comm (ENNReal.ofReal (exp (-(t * c))))]
        exact mul_le_mul_right he _
      _ ≤ ∫⁻ y, ENNReal.ofReal (exp (-(t * c))) * g y :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := lintegral_const_mul _ ((Φ_measurable.pow_const _).mul (measurable_gaussianPDF _ _))
  have hsplit : sample n {x | t < gap x} ≤
      ENNReal.ofReal (exp (-(t * c))) + (n + 2 : ℝ≥0∞) * Φ c ^ (n + 1) := by
    rw [survival n t ht, ← lintegral_add_compl f (measurableSet_Iio (a := c))]
    rw [mul_add]
    have hhi := mul_le_mul_right hh (n + 2 : ℝ≥0∞)
    have hlo := mul_le_mul_right hl (n + 2 : ℝ≥0∞)
    have hhi' : (n + 2 : ℝ≥0∞) * (∫⁻ y in (Iio c)ᶜ, f y) ≤
        ENNReal.ofReal (exp (-(t * c))) := by
      calc
        _ ≤ (n + 2 : ℝ≥0∞) * (ENNReal.ofReal (exp (-(t * c))) * ∫⁻ y, g y) := hhi
        _ = _ := by rw [mul_left_comm, hmass, mul_one]
    exact (add_le_add hlo hhi').trans_eq (add_comm _ _)
  have hφ : Φ c ≠ ⊤ := (Φ_le_one c).trans_lt (by simp) |>.ne
  have hN : (n + 2 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hsum : ENNReal.ofReal (exp (-(t * c))) + (n + 2 : ℝ≥0∞) * Φ c ^ (n + 1) ≠ ⊤ := by
    finiteness
  have H := ENNReal.toReal_mono hsum hsplit
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (exp_nonneg _),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at H
  simpa [tail, ENNReal.toReal_natCast] using H

private theorem weighted_upper (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (weighted n (Ioi c)).toReal ≤ (n + 2 : ℝ) * exp (-c ^ 2 / 2) := by
  have h : weighted n (Ioi c) ≤ (n + 2 : ℝ≥0∞) * ENNReal.ofReal (exp (-c ^ 2 / 2)) := by
    rw [weighted, Measure.smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_Ioi]
    apply mul_le_mul_right
    calc
      _ ≤ ∫⁻ _ : ℝ in Ioi c, (1 : ℝ≥0∞) ∂standard :=
        lintegral_mono fun y => pow_le_one₀ zero_le (Φ_le_one y)
      _ = standard (Ioi c) := by simp
      _ ≤ standard (Ici c) := measure_mono Ioi_subset_Ici_self
      _ ≤ _ := gaussian_upper hc
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)] at h'
  simpa [ENNReal.toReal_ofReal, exp_nonneg, ENNReal.toReal_natCast] using h'

private theorem tail_ge (n : ℕ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) :
    exp (-(t * c) - t ^ 2 / 2) * (1 - (n + 2 : ℝ) * exp (-c ^ 2 / 2)) ≤ tail n t := by
  let a := ENNReal.ofReal (exp (-(t * c) - t ^ 2 / 2))
  have h₁ : a * weighted n (Iic c) ≤ sample n {x | t < gap x} := by
    rw [survival_tilt n t ht]
    calc
      a * weighted n (Iic c) = ∫⁻ _ : ℝ in Iic c, a ∂weighted n := by simp
      _ ≤ ∫⁻ y in Iic c, ENNReal.ofReal (exp (-(t * y) - t ^ 2 / 2)) ∂weighted n := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
        apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr _)
        exact sub_le_sub_right (neg_le_neg (mul_le_mul_of_nonneg_left hy ht)) _
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have hp : (weighted n (Iic c)).toReal + (weighted n (Ioi c)).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← compl_Iic,
      measure_add_measure_compl measurableSet_Iic, weighted_univ, ENNReal.toReal_one]
  have hc' : 1 - (n + 2 : ℝ) * exp (-c ^ 2 / 2) ≤ (weighted n (Iic c)).toReal := by
    linarith [weighted_upper n hc]
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) h₁
  rw [ENNReal.toReal_mul, show a.toReal = exp (-(t * c) - t ^ 2 / 2) by simp [a, exp_nonneg]] at hr
  exact (mul_le_mul_of_nonneg_left hc' (exp_nonneg _)).trans hr

private theorem size_pos (n : ℕ) : 0 < (n + 2 : ℝ) := by positivity

private theorem size_tendsto : Tendsto (fun n : ℕ => (n + 2 : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ (n + 2 : ℝ) by linarith)
  exact tendsto_natCast_atTop_atTop

private theorem scale_pos (n : ℕ) : 0 < scale n :=
  sqrt_pos.2 (mul_pos two_pos (log_pos (by have := Nat.cast_nonneg (α := ℝ) n; linarith)))

private theorem scale_sq (n : ℕ) : scale n ^ 2 = 2 * log (n + 2) :=
  sq_sqrt (mul_nonneg zero_le_two
    (log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)))

private theorem scale_tendsto : Tendsto scale atTop atTop := by
  unfold scale
  have h := tendsto_log_atTop.comp size_tendsto
  exact tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop two_pos h)

private theorem high_error_tendsto {a : ℝ} (ha : 1 < a) :
    Tendsto (fun n : ℕ => (n + 2 : ℝ) * exp (-((a * scale n) ^ 2) / 2)) atTop (𝓝 0) := by
  have hb : 0 < a ^ 2 - 1 := by nlinarith
  refine ((tendsto_rpow_neg_atTop hb).comp size_tendsto).congr fun n => ?_
  change (n + 2 : ℝ) ^ (-(a ^ 2 - 1)) = _
  have hlog : -((a * scale n) ^ 2) / 2 = log (n + 2) * (-a ^ 2) := by
    rw [mul_pow, scale_sq]
    ring
  rw [hlog, ← rpow_def_of_pos (size_pos n), mul_comm,
    ← rpow_add_one (size_pos n).ne']
  congr 1
  ring

private theorem low_error_small {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∀ᶠ n : ℕ in atTop,
      (n + 2 : ℝ) * (Φ (a * scale n)).toReal ^ (n + 1) ≤ (n + 2 : ℝ) ^ (-(3 : ℝ)) := by
  let b : ℝ := (1 + a) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hb : 0 < b := ha.trans hab
  have hb' : b < 1 := by dsimp [b]; linarith
  have hb2 : 0 < 1 - b ^ 2 := by nlinarith
  let d : ℝ := 1 / sqrt (2 * Real.pi)
  have hd : 0 < d := by dsimp [d]; positivity
  have htail : ∀ᶠ n : ℕ in atTop,
      d * (n + 2 : ℝ) ^ (-b ^ 2) ≤ (standard (Ici (a * scale n))).toReal := by
    filter_upwards [(tendsto_atTop.1 scale_tendsto) (1 / (b - a))] with n hn
    have hna : 0 ≤ a * scale n := (mul_pos ha (scale_pos n)).le
    have hnb : a * scale n + 1 ≤ b * scale n := by
      have hmul := (div_le_iff₀ (sub_pos.mpr hab)).mp hn
      nlinarith
    have H := ENNReal.toReal_mono (measure_ne_top _ _) (gaussian_lower hna)
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] at H
    apply le_trans _ H
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, d, one_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [rpow_def_of_pos (size_pos n)]
    apply exp_le_exp.mpr
    calc
      log (n + 2) * (-b ^ 2) = -((b * scale n) ^ 2) / 2 := by
        rw [mul_pow, scale_sq]
        ring
      _ ≤ -((a * scale n + 1) ^ 2) / 2 := by
        have hbb : 0 ≤ b * scale n := (mul_pos hb (scale_pos n)).le
        have hsquare : (a * scale n + 1) ^ 2 ≤ (b * scale n) ^ 2 :=
          sq_le_sq' (by linarith) hnb
        linarith
  have hN : Tendsto (fun n : ℕ => (n + 2 : ℝ) ^ (1 - b ^ 2)) atTop atTop :=
    (tendsto_rpow_atTop hb2).comp size_tendsto
  have hdecay : Tendsto (fun n : ℕ => (n + 2 : ℝ) ^ (4 : ℝ) *
      exp (-(d / 2) * (n + 2 : ℝ) ^ (1 - b ^ 2))) atTop (𝓝 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (4 / (1 - b ^ 2)) (d / 2) (half_pos hd)).comp hN).congr fun n => ?_
    change ((n + 2 : ℝ) ^ (1 - b ^ 2)) ^ (4 / (1 - b ^ 2)) * _ = _
    rw [← rpow_mul (size_pos n).le, mul_div_cancel₀ _ hb2.ne']
  filter_upwards [htail, hdecay.eventually (gt_mem_nhds one_pos)] with n htn hn
  let N : ℝ := n + 2
  have hNp : 0 < N := size_pos n
  have hp : (Φ (a * scale n)).toReal ≤ 1 - d * N ^ (-b ^ 2) := by
    have hm : (Φ (a * scale n)).toReal + (standard (Ici (a * scale n))).toReal = 1 := by
      rw [Φ, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← compl_Iio,
        measure_add_measure_compl measurableSet_Iio, measure_univ, ENNReal.toReal_one]
    linarith
  have hpow : (Φ (a * scale n)).toReal ^ (n + 1) ≤
      exp (-(d / 2) * N ^ (1 - b ^ 2)) := by
    calc
      _ ≤ exp (-(d * N ^ (-b ^ 2))) ^ (n + 1) :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg
          (hp.trans (by linarith [add_one_le_exp (-(d * N ^ (-b ^ 2)))])) _
      _ = exp (-(d * N ^ (-b ^ 2)) * (n + 1)) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := by
        apply exp_le_exp.mpr
        rw [sub_eq_add_neg, rpow_add hNp, rpow_one]
        have hcoef : N / 2 ≤ (n + 1 : ℝ) := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have H : (d * N ^ (-b ^ 2)) * (N / 2) ≤ (d * N ^ (-b ^ 2)) * (n + 1) :=
          mul_le_mul_of_nonneg_left hcoef (mul_nonneg hd.le (rpow_nonneg hNp.le _))
        calc
          _ = -((d * N ^ (-b ^ 2)) * (n + 1)) := by ring
          _ ≤ -((d * N ^ (-b ^ 2)) * (N / 2)) := neg_le_neg H
          _ = _ := by ring
  change N * (Φ (a * scale n)).toReal ^ (n + 1) ≤ N ^ (-(3 : ℝ))
  have hn' : N ^ (4 : ℝ) * exp (-(d / 2) * N ^ (1 - b ^ 2)) < 1 := hn
  have hprod : N ^ (4 : ℝ) * (Φ (a * scale n)).toReal ^ (n + 1) ≤ 1 :=
    ((mul_le_mul_of_nonneg_left hpow (rpow_nonneg hNp.le _)).trans hn'.le)
  have hprod' := mul_le_mul_of_nonneg_left hprod (rpow_nonneg hNp.le (-(3 : ℝ)))
  rw [← mul_assoc, ← rpow_add hNp, show -(3 : ℝ) + 4 = 1 by norm_num,
    rpow_one, mul_one] at hprod'
  exact hprod'

private theorem small_positive_parameter {P : ℝ → Prop} (h : ∀ᶠ b in 𝓝 (0 : ℝ), P b) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ P b := by
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff.mp h
  let b : ℝ := min (r / 2) (1 / 2)
  have hb : 0 < b := lt_min (half_pos hr) (by norm_num)
  have hb1 : b < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hbr : b < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  exact ⟨b, hb, hb1, hP (by simpa [Real.dist_eq, abs_of_pos hb] using hbr)⟩

private theorem scaled_tail_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => tail n (s / scale n)) atTop (𝓝 (exp (-s))) := by
  have hmul (a : ℝ) (n : ℕ) : s / scale n * (a * scale n) = s * a := by
    field_simp [(scale_pos n).ne']
  apply tendsto_order.2
  constructor
  · intro z hz
    have hcont : Continuous (fun b : ℝ => exp (-(s * (1 + b)))) := by fun_prop
    have hnear : ∀ᶠ b in 𝓝 (0 : ℝ), z < exp (-(s * (1 + b))) := by
      apply hcont.continuousAt.eventually
      simpa using lt_mem_nhds hz
    obtain ⟨b, hb, _, hz'⟩ := small_positive_parameter hnear
    have hb' : 1 < 1 + b := by linarith
    have hhigh := high_error_tendsto hb'
    have ht : Tendsto (fun n => s / scale n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := s)).mul
        scale_tendsto.inv_tendsto_atTop
    have ht' : Tendsto (fun n => (s / scale n) ^ 2 / 2) atTop (𝓝 0) := by
      simpa using (ht.pow 2).div_const 2
    have hexp : Tendsto (fun n => exp (-(s * (1 + b)) - (s / scale n)^2 / 2))
        atTop (𝓝 (exp (-(s * (1 + b))))) := by
      have he : Tendsto Real.exp (𝓝 (-(s * (1 + b)))) (𝓝 (exp (-(s * (1 + b))))) :=
        continuous_exp.continuousAt
      exact he.comp (by simpa using (tendsto_const_nhds (x := -(s * (1 + b)))).sub ht')
    have hprod := hexp.mul (tendsto_const_nhds.sub hhigh : Tendsto _ _ (𝓝 (1 - 0 : ℝ)))
    simp only [sub_zero, mul_one] at hprod
    filter_upwards [hprod.eventually (lt_mem_nhds hz')] with n hn
    have H := tail_ge n (div_nonneg hs (scale_pos n).le)
      (mul_nonneg (by linarith : 0 ≤ 1 + b) (scale_pos n).le)
    rw [hmul] at H
    exact hn.trans_le H
  · intro z hz
    have hcont : Continuous (fun b : ℝ => exp (-(s * (1 - b)))) := by fun_prop
    have he : Tendsto (fun b : ℝ => exp (-(s * (1 - b)))) (𝓝 0) (𝓝 (exp (-s))) := by
      simpa only [sub_zero, mul_one] using (hcont.continuousAt (x := 0)).tendsto
    have hnear : ∀ᶠ b in 𝓝 (0 : ℝ), exp (-(s * (1 - b))) < z :=
      he.eventually (gt_mem_nhds hz)
    obtain ⟨b, hb, hb', hz'⟩ := small_positive_parameter hnear
    have hl := low_error_small (sub_pos.mpr hb') (by linarith : 1 - b < 1)
    have hlim := (tendsto_const_nhds (x := exp (-(s * (1 - b))))).add
      ((tendsto_rpow_neg_atTop (show 0 < (3 : ℝ) by norm_num)).comp size_tendsto)
    simp only [add_zero] at hlim
    filter_upwards [hl, hlim.eventually (gt_mem_nhds hz')] with n hnl hn
    have H := tail_le (c := (1 - b) * scale n) n (div_nonneg hs (scale_pos n).le)
    rw [hmul] at H
    exact (H.trans (add_le_add_right hnl _)).trans_lt hn

private theorem gaussian_abs {x : ℝ} (hx : 0 ≤ x) :
    standard {y | x < |y|} ≤ 2 * ENNReal.ofReal (exp (-x ^ 2 / 2)) := by
  have hlow : standard (Iic (-x)) ≤ ENNReal.ofReal (exp (-x ^ 2 / 2)) := by
    have hi : Integrable (fun y : ℝ => exp ((-x) * y)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal (-x)
    have hu := measure_le_le_exp_mul_mgf (μ := standard) (X := fun y : ℝ => y)
      (-x) (neg_nonpos.mpr hx) hi
    change (standard (Iic (-x))).toReal ≤ _ at hu
    rw [standard, mgf_fun_id_gaussianReal, ← exp_add] at hu
    have he : -(-x) * (-x) + ((0 : ℝ) * (-x) + (↑(1 : ℝ≥0) : ℝ) * (-x) ^ 2 / 2) =
        -x ^ 2 / 2 := by push_cast; ring
    rw [he] at hu
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hu
  calc
    _ ≤ standard (Iic (-x) ∪ Ici x) := by
      apply measure_mono
      intro y hy
      change x < |y| at hy
      by_cases h : 0 ≤ y
      · right
        exact (by rwa [abs_of_nonneg h] at hy : x < y).le
      · left
        rw [abs_of_neg (lt_of_not_ge h)] at hy
        exact (le_of_lt (by linarith : y < -x))
    _ ≤ standard (Iic (-x)) + standard (Ici x) := measure_union_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add hlow (gaussian_upper hx)

private theorem tail_abs_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    tail n t ≤ 2 * (n + 2 : ℝ) * exp (-t ^ 2 / 8) := by
  let B : Fin (n + 2) → Set (Fin (n + 2) → ℝ) := fun i => {x | t / 2 < |x i|}
  have hsub : {x : Fin (n + 2) → ℝ | t < gap x} ⊆
      ⋃ i ∈ (univ : Finset (Fin (n + 2))), B i := by
    intro x hx
    obtain ⟨i, hi⟩ := (gap_iff_wins x ht).mp hx
    let j := i.succAbove (0 : Fin (n + 1))
    have hj : j ≠ i := Fin.succAbove_ne _ _
    have hw := hi j hj
    by_contra h
    have hB (k : Fin (n + 2)) : |x k| ≤ t / 2 := by
      apply le_of_not_gt
      intro hk
      exact h (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨mem_univ k, hk⟩⟩)
    have h₁ := (abs_le.mp (hB i)).2
    have h₂ := (abs_le.mp (hB j)).1
    linarith
  have hB (i : Fin (n + 2)) : sample n (B i) ≤ 2 * ENNReal.ofReal (exp (-t ^ 2 / 8)) := by
    have hmeas : MeasurableSet {y : ℝ | t / 2 < |y|} :=
      measurableSet_lt measurable_const (measurable_id.abs)
    change sample n ((fun x => x i) ⁻¹' {y : ℝ | t / 2 < |y|}) ≤ _
    rw [← Measure.map_apply (measurable_pi_apply i) hmeas, sample, Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
    have h := gaussian_abs (x := t / 2) (div_nonneg ht two_pos.le)
    rwa [show -(t / 2) ^ 2 / 2 = -t ^ 2 / 8 by ring] at h
  have hb₀ : sample n {x | t < gap x} ≤
      (n + 2 : ℝ≥0∞) * (2 * ENNReal.ofReal (exp (-t ^ 2 / 8))) := by
    apply (measure_mono hsub).trans
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ => hB i).trans_eq ?_)
    simp [nsmul_eq_mul]
  have hr := ENNReal.toReal_mono (by finiteness) hb₀
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simpa [tail, ENNReal.toReal_mul, ENNReal.toReal_ofReal, exp_nonneg, ENNReal.toReal_add,
    ENNReal.toReal_natCast, mul_comm, mul_left_comm, mul_assoc] using hr

-- The central estimate controls moderate thresholds. A Gaussian union bound
-- controls the rest, giving an integrable majorant for the scaled moments.
private theorem scaled_tail_dominated :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 < s → tail n (s / scale n) ≤ 2 * exp (-s / 16) := by
  filter_upwards [low_error_small (show 0 < (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)] with n hn s hs
  let N : ℝ := n + 2
  have hN : 0 < log N := log_pos (by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hnN : 0 < N := size_pos n
  have hs' : 0 ≤ s / scale n := div_nonneg hs.le (scale_pos n).le
  by_cases h : s ≤ 32 * log N
  · have H := tail_le (c := (1 / 2 : ℝ) * scale n) n hs'
    have heq : s / scale n * ((1 / 2 : ℝ) * scale n) = s / 2 := by
      field_simp [(scale_pos n).ne']
    rw [heq] at H
    have h1 : exp (-(s / 2)) ≤ exp (-s / 16) :=
      exp_le_exp.mpr (by linarith)
    have h2 : N ^ (-(3 : ℝ)) ≤ exp (-s / 16) := by
      rw [rpow_def_of_pos hnN]
      exact exp_le_exp.mpr (by linarith)
    exact (H.trans (add_le_add h1 (hn.trans h2))).trans_eq (by ring)
  · have hlg : 32 * log N ≤ s := le_of_not_ge h
    have hsq : (s / scale n) ^ 2 / 8 = s ^ 2 / (16 * log N) := by
      rw [div_pow, scale_sq, div_div]
      congr 1
      ring
    have hexp : exp (-(s / scale n) ^ 2 / 8) ≤ exp (-(2 * s)) := by
      apply exp_le_exp.mpr
      rw [neg_div, hsq]
      apply neg_le_neg
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hlg hs.le]
    have H := tail_abs_le n hs'
    calc
      _ ≤ 2 * N * exp (-(2 * s)) := H.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      _ = 2 * exp (log N - 2 * s) := by
        rw [sub_eq_add_neg, exp_add, exp_log hnN, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

private def momentWeight (k : ℕ) (s : ℝ) : ℝ := (k : ℝ) * s ^ (k - 1)

private theorem momentWeight_nonneg (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ momentWeight k s := by unfold momentWeight; positivity

private theorem momentWeight_integral (k : ℕ) (hk : 0 < k) (x : ℝ) :
    (∫ s in 0..x, momentWeight k s) = x ^ k := by
  have hsucc : k - 1 + 1 = k := by omega
  have hk' : (k : ℝ) ≠ 0 := by positivity
  simp only [momentWeight]
  rw [intervalIntegral.integral_const_mul, integral_pow, hsucc, zero_pow hk.ne', sub_zero,
    show (↑(k - 1) : ℝ) + 1 = ↑k by exact_mod_cast hsucc]
  field_simp

private theorem normal_moment_tail_event {n : ℕ} (s : ℝ) :
    {x : Fin (n + 2) → ℝ | s < scale n * gap x} = {x | s / scale n < gap x} := by
  ext x
  simp only [mem_ofPred_eq]
  rw [div_lt_iff₀ (scale_pos n), mul_comm]

private theorem polynomial_exp_integrable {k : ℕ} {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => momentWeight k s * exp (-(b * s))) (Ioi 0) := by
  have hq : -1 < ((k - 1 : ℕ) : ℝ) := neg_one_lt_zero.trans_le (Nat.cast_nonneg _)
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hq one_pos hb
  have H' := H.const_mul (k : ℝ)
  simpa only [IntegrableOn, rpow_one, rpow_natCast, momentWeight, mul_assoc, neg_mul] using H'

private theorem limit_integral (k : ℕ) (hk : 0 < k) :
    (∫ s in Ioi (0 : ℝ), momentWeight k s * exp (-s)) = k.factorial := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hs : 0 < (j : ℝ) + 1 := by positivity
  have hGamma := Gamma_eq_integral hs
  simp only [add_sub_cancel_right, rpow_natCast, Gamma_nat_eq_factorial] at hGamma
  simp only [momentWeight, Nat.succ_sub_one, Nat.cast_succ, mul_assoc, integral_const_mul]
  have hΓ : (∫ s in Ioi (0 : ℝ), s ^ j * exp (-s)) = (j.factorial : ℝ) := by
    simpa only [mul_comm] using hGamma.symm
  rw [hΓ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

theorem moments (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => (scale n) ^ k * ∫ x, (gap x) ^ k ∂sample n)
      atTop (𝓝 (k.factorial : ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (n : ℕ) (s : ℝ) := momentWeight k s * tail n (s / scale n)
  let bound (s : ℝ) := 2 * (momentWeight k s * exp (-s / 16))
  have hbound : Integrable bound μ := by
    simpa [bound, μ, div_eq_mul_inv, mul_comm, neg_mul] using
      (polynomial_exp_integrable (k := k) (b := 1 / 16) (by norm_num)).const_mul (2 : ℝ)
  have hF (n : ℕ) : Measurable (F n) := by
    exact (by unfold momentWeight; fun_prop : Measurable (momentWeight k)).mul
      ((tail_measurable n).comp (by fun_prop))
  have hdom : ∀ᶠ n in atTop, ∀ᵐ s ∂μ, ‖F n s‖ ≤ bound s := by
    filter_upwards [scaled_tail_dominated] with n hn
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    have hp : 0 ≤ momentWeight k s := momentWeight_nonneg k hs'.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (tail_nonneg n _))]
    exact (mul_le_mul_of_nonneg_left (hn s hs') hp).trans_eq (by dsimp [bound]; ring)
  have hlim : ∀ᵐ s ∂μ, Tendsto (fun n => F n s) atTop
      (𝓝 (momentWeight k s * exp (-s))) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    exact tendsto_const_nhds.mul (scaled_tail_tendsto (le_of_lt hs))
  have hconv := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun n => (hF n).aestronglyMeasurable) hdom hbound hlim
  change Tendsto (fun n => ∫ s in Ioi 0, F n s) atTop
    (𝓝 (∫ s in Ioi 0, momentWeight k s * exp (-s))) at hconv
  rw [limit_integral k hk] at hconv
  apply hconv.congr'
  filter_upwards [hdom] with n hn
  have hFi : Integrable (F n) μ := hbound.mono' (hF n).aestronglyMeasurable hn
  have hFn : 0 ≤ᵐ[μ] F n := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    exact mul_nonneg (momentWeight_nonneg k (le_of_lt hs)) (tail_nonneg n _)
  let Y : (Fin (n + 2) → ℝ) → ℝ := fun x => scale n * gap x
  have hY : Continuous Y := continuous_const.mul ((continuous_largest n).sub (continuous_second n))
  have hYnon (x : Fin (n + 2) → ℝ) : 0 ≤ Y x :=
    mul_nonneg (scale_pos n).le (sub_nonneg.mpr (second_le_largest x))
  have hL : (∫⁻ x, ENNReal.ofReal (Y x ^ k) ∂sample n) = ∫⁻ s, ENNReal.ofReal (F n s) ∂μ := by
    have H := lintegral_comp_eq_lintegral_meas_lt_mul (sample n)
      (ae_of_all _ hYnon) hY.measurable.aemeasurable
      (g := momentWeight k)
      (fun t _ => (by unfold momentWeight; fun_prop : Continuous (momentWeight k)).intervalIntegrable _ _)
      (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
        exact momentWeight_nonneg k (le_of_lt hs))
    simp_rw [momentWeight_integral k hk] at H
    rw [H]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s _
    rw [show {x | s < Y x} = _ from normal_moment_tail_event s]
    change _ = ENNReal.ofReal (momentWeight k s * (sample n {x | s / scale n < gap x}).toReal)
    rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
  have hYpow := hY.pow k
  have hpnon : 0 ≤ᵐ[sample n] fun x => Y x ^ k := ae_of_all _ fun x => pow_nonneg (hYnon x) _
  have hi : Integrable (fun x => Y x ^ k) (sample n) := by
    refine ⟨hYpow.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hpnon).mpr ?_⟩
    rw [hL]
    exact hFi.lintegral_lt_top
  have heq : (∫ x, Y x ^ k ∂sample n) = ∫ s, F n s ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae hpnon hi.aestronglyMeasurable, hL,
      integral_eq_lintegral_of_nonneg_ae hFn hFi.aestronglyMeasurable]
  rw [← heq]
  simp_rw [Y, mul_pow, integral_const_mul]

end OMA.Mo439555

theorem OMA.solution : type_of% @OMA.S_mo_439555.main := by
  exact ⟨OMA.Mo439555.survival, fun k hk _ => OMA.Mo439555.moments k hk⟩
