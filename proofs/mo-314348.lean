import OMAStatements.S_mo_314348
import Mathlib

open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_314348

namespace Mo314348Proof

private abbrev E2 : Type := ℝ × ℝ

private def D2 : Set E2 := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

private lemma isCompact_D2 : IsCompact D2 := isCompact_Icc.prod isCompact_Icc

private lemma convex_D2 : Convex ℝ D2 :=
  (convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)

private def p1 : E2 := (1, 1)
private def p2 : E2 := (-1, -1)
private def q1 : E2 := (1, -1)
private def q2 : E2 := (-1, 1)

private lemma mem_D2_p1 : p1 ∈ D2 := by simp [D2, p1]
private lemma mem_D2_p2 : p2 ∈ D2 := by simp [D2, p2]
private lemma mem_D2_q1 : q1 ∈ D2 := by simp [D2, q1]
private lemma mem_D2_q2 : q2 ∈ D2 := by simp [D2, q2]

private noncomputable def m1 : Measure E2 := Measure.dirac p1 + Measure.dirac p2
private noncomputable def m2 : Measure E2 := Measure.dirac q1 + Measure.dirac q2

private instance : IsFiniteMeasure m1 := by unfold m1; infer_instance
private instance : IsFiniteMeasure m2 := by unfold m2; infer_instance

private lemma toJordanDecomposition_toSignedMeasure_pos (m : Measure E2) [IsFiniteMeasure m] :
    m.toSignedMeasure.toJordanDecomposition.posPart = m ∧
    m.toSignedMeasure.toJordanDecomposition.negPart = 0 := by
  let s := m.toSignedMeasure
  let p := s.toJordanDecomposition.posPart
  let q := s.toJordanDecomposition.negPart
  have hto : s.toJordanDecomposition.toSignedMeasure = s :=
    SignedMeasure.toSignedMeasure_toJordanDecomposition s
  have hval : ∀ B : Set E2, MeasurableSet B → (m B).toReal = (p B).toReal - (q B).toReal := by
    intro B hB
    have heq := congr_arg (fun t : SignedMeasure E2 => t B) hto.symm
    change m.toSignedMeasure B = (p.toSignedMeasure - q.toSignedMeasure) B at heq
    simp only [VectorMeasure.sub_apply, Measure.toSignedMeasure_apply, hB, ↓reduceIte] at heq
    exact heq
  obtain ⟨A, hA_meas, hpA, hqAc⟩ := s.toJordanDecomposition.mutuallySingular
  have hqA_zero : q A = 0 := by
    have h1 := hval A hA_meas
    rw [hpA, ENNReal.toReal_zero, zero_sub] at h1
    have hq_le : (q A).toReal ≤ 0 := by linarith [ENNReal.toReal_nonneg (a := m A)]
    have hq_eq0 : (q A).toReal = 0 := le_antisymm hq_le ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal (measure_ne_top q A), hq_eq0, ENNReal.ofReal_zero]
  have hq_zero : q = 0 := by
    rw [← Measure.measure_univ_eq_zero]
    have h1 := measure_inter_add_sdiff (univ : Set E2) hA_meas (μ := q)
    rw [univ_inter, ← Set.compl_eq_univ_sdiff] at h1
    change q A + q Aᶜ = q univ at h1
    rw [hqA_zero, hqAc, add_zero] at h1
    exact h1.symm
  have hp_eq : p = m := by
    ext B hB
    have h1 := hval B hB
    rw [hq_zero] at h1
    simp only [Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, sub_zero] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top p B), ← h1,
        ENNReal.ofReal_toReal (measure_ne_top m B)]
  exact ⟨hp_eq, hq_zero⟩

private lemma integral_dirac_pair (a b : E2) (f : E2 → ℝ) :
    ∫ x, f x ∂(Measure.dirac a + Measure.dirac b) = f a + f b := by
  have hi1 : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
  have hi2 : Integrable f (Measure.dirac b) := integrable_dirac (by simp)
  rw [integral_add_measure hi1 hi2, integral_dirac, integral_dirac]

private lemma measure_eq_two_dirac {a b : E2} (hab : a ≠ b) (ν : Measure E2) [IsFiniteMeasure ν]
    (hsupp : ν ({a, b}ᶜ) = 0) (ha : ν {a} = 1) (hb : ν {b} = 1) :
    ν = Measure.dirac a + Measure.dirac b := by
  ext s hs
  have hcompl : ν (s ∩ ({a, b} : Set E2)ᶜ) = 0 :=
    measure_mono_null inter_subset_right hsupp
  have hsplit : ν s = ν (s ∩ {a, b}) := by
    have h1 := measure_inter_add_diff s (measurableSet_singleton a |>.union (measurableSet_singleton b)) (μ := ν)
    have hpair : ({a} ∪ {b} : Set E2) = {a, b} := rfl
    rw [hpair] at h1
    have hdiff : s \ {a, b} = s ∩ ({a, b} : Set E2)ᶜ := rfl
    rw [hdiff, hcompl, add_zero] at h1
    exact h1.symm
  rw [hsplit]
  have hunion : s ∩ {a, b} = (s ∩ {a}) ∪ (s ∩ {b}) := by ext x; simp [and_or_left]
  have hdisj : Disjoint (s ∩ {a}) (s ∩ {b}) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, rfl⟩ ⟨_, h2⟩
    exact hab h2
  rw [hunion, measure_union hdisj (hs.inter (measurableSet_singleton b))]
  simp only [Measure.add_apply, Measure.dirac_apply' _ hs]
  congr 1
  · by_cases hsa : a ∈ s
    · have : s ∩ {a} = {a} := by ext x; simp [hsa]
      rw [this, ha, Set.indicator_of_mem hsa, Pi.one_apply]
    · have : s ∩ {a} = ∅ := by ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]; rintro h rfl; exact hsa h
      rw [this, measure_empty, Set.indicator_of_notMem hsa]
  · by_cases hsb : b ∈ s
    · have : s ∩ {b} = {b} := by ext x; simp [hsb]
      rw [this, hb, Set.indicator_of_mem hsb, Pi.one_apply]
    · have : s ∩ {b} = ∅ := by ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]; rintro h rfl; exact hsb h
      rw [this, measure_empty, Set.indicator_of_notMem hsb]

private lemma maximal_m1 : Maximal D2 m1 := by
  refine ⟨?_, ?_⟩
  · rw [ae_iff]
    change (Measure.dirac p1 + Measure.dirac p2) {x | x ∉ D2} = 0
    simp [Measure.dirac_apply, mem_D2_p1, mem_D2_p2]
  · intro ν _ hνD hdom
    have h1_le : (2 : ℝ) ≤ ν.real univ := by
      have h := hdom (fun _ => 1) continuousOn_const (convexOn_const 1 convex_D2)
      unfold m1 at h
      rw [integral_dirac_pair p1 p2 (fun _ => 1), integral_const, smul_eq_mul, mul_one] at h
      linarith
    have h1_ge : ν.real univ ≤ 2 := by
      have h := hdom (fun _ => -1) continuousOn_const (convexOn_const (-1) convex_D2)
      unfold m1 at h
      rw [integral_dirac_pair p1 p2 (fun _ => -1), integral_const, smul_eq_mul] at h
      linarith
    have hmass : ν.real univ = 2 := le_antisymm h1_ge h1_le
    let fAbs : E2 → ℝ := fun x => |x.1 + x.2|
    have hfAbs_cont : Continuous fAbs := (continuous_fst.add continuous_snd).abs
    have hfAbs_conv : ConvexOn ℝ D2 fAbs := by
      refine ⟨convex_D2, fun x _ y _ a b ha hb _ => ?_⟩
      dsimp only [fAbs, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      calc |a * x.1 + b * y.1 + (a * x.2 + b * y.2)|
          = |a * (x.1 + x.2) + b * (y.1 + y.2)| := by ring_nf
        _ ≤ |a * (x.1 + x.2)| + |b * (y.1 + y.2)| := abs_add_le _ _
        _ = a * |x.1 + x.2| + b * |y.1 + y.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hAbs_le : 4 ≤ ∫ x, fAbs x ∂ν := by
      have h := hdom fAbs hfAbs_cont.continuousOn hfAbs_conv
      unfold m1 at h
      rw [integral_dirac_pair p1 p2 fAbs] at h
      have hval : fAbs p1 + fAbs p2 = 4 := by norm_num [fAbs, p1, p2]
      linarith
    have hAbs_ae_le : ∀ᵐ x ∂ν, fAbs x ≤ 2 := by
      filter_upwards [hνD] with x hx
      have hx1 : -1 ≤ x.1 ∧ x.1 ≤ 1 := hx.1
      have hx2 : -1 ≤ x.2 ∧ x.2 ≤ 1 := hx.2
      dsimp only [fAbs]
      rw [abs_le]
      constructor <;> linarith
    have hint_fAbs : Integrable fAbs ν := by
      refine Integrable.mono' (integrable_const (2 : ℝ)) hfAbs_cont.aestronglyMeasurable ?_
      filter_upwards [hAbs_ae_le] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact hx
    have hgap_zero : ∫ x, (2 - fAbs x) ∂ν = 0 := by
      have h1 : ∫ x, (2 - fAbs x) ∂ν = (∫ _x, (2 : ℝ) ∂ν) - ∫ x, fAbs x ∂ν :=
        integral_sub (integrable_const 2) hint_fAbs
      have h2 : ∫ _x, (2 : ℝ) ∂ν = 4 := by
        rw [integral_const, smul_eq_mul, hmass]; ring
      have hnn : 0 ≤ ∫ x, (2 - fAbs x) ∂ν := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [hAbs_ae_le] with x hx
        exact sub_nonneg.mpr hx
      linarith
    have hgap_ae : ∀ᵐ x ∂ν, 2 - fAbs x = 0 := by
      have hnn : 0 ≤ᵐ[ν] fun x => 2 - fAbs x := by
        filter_upwards [hAbs_ae_le] with x hx
        exact sub_nonneg.mpr hx
      exact (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const 2).sub hint_fAbs)).mp hgap_zero
    have hsupp_ae : ∀ᵐ x ∂ν, x ∈ ({p1, p2} : Set E2) := by
      filter_upwards [hνD, hgap_ae] with x hx hgap
      have hx1 : -1 ≤ x.1 ∧ x.1 ≤ 1 := hx.1
      have hx2 : -1 ≤ x.2 ∧ x.2 ≤ 1 := hx.2
      have habs : |x.1 + x.2| = 2 := by dsimp [fAbs] at hgap; linarith
      rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
      · left; exact Prod.ext (by dsimp [p1]; linarith) (by dsimp [p1]; linarith)
      · right; exact Prod.ext (by dsimp [p2]; linarith) (by dsimp [p2]; linarith)
    have hsupp : ν ({p1, p2}ᶜ) = 0 := ae_iff.mp hsupp_ae
    have hp12 : p1 ≠ p2 := by intro h; have := congr_arg Prod.fst h; norm_num [p1, p2] at this
    have hν_decomp : ν = ν {p1} • Measure.dirac p1 + ν {p2} • Measure.dirac p2 := by
      ext s hs
      have hcompl : ν (s ∩ ({p1, p2} : Set E2)ᶜ) = 0 := measure_mono_null inter_subset_right hsupp
      have hsplit : ν s = ν (s ∩ {p1, p2}) := by
        have h1 := measure_inter_add_sdiff s (measurableSet_singleton p1 |>.union (measurableSet_singleton p2)) (μ := ν)
        have hpair : ({p1} ∪ {p2} : Set E2) = {p1, p2} := rfl
        rw [hpair] at h1
        have hdiff : s \ {p1, p2} = s ∩ ({p1, p2} : Set E2)ᶜ := rfl
        rw [hdiff, hcompl, add_zero] at h1
        exact h1.symm
      rw [hsplit]
      have hunion : s ∩ {p1, p2} = (s ∩ {p1}) ∪ (s ∩ {p2}) := by ext x; simp [and_or_left]
      have hdisj : Disjoint (s ∩ {p1}) (s ∩ {p2}) := by
        rw [Set.disjoint_left]; rintro x ⟨_, rfl⟩ ⟨_, h2⟩; exact hp12 h2
      rw [hunion, measure_union hdisj (hs.inter (measurableSet_singleton p2))]
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
      congr 1
      · by_cases h : p1 ∈ s
        · have : s ∩ {p1} = {p1} := by ext x; simp [h]
          rw [this, Set.indicator_of_mem h, Pi.one_apply, mul_one]
        · have : s ∩ {p1} = ∅ := by ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]; rintro hx rfl; exact h hx
          rw [this, measure_empty, Set.indicator_of_notMem h, mul_zero]
      · by_cases h : p2 ∈ s
        · have : s ∩ {p2} = {p2} := by ext x; simp [h]
          rw [this, Set.indicator_of_mem h, Pi.one_apply, mul_one]
        · have : s ∩ {p2} = ∅ := by ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]; rintro hx rfl; exact h hx
          rw [this, measure_empty, Set.indicator_of_notMem h, mul_zero]
    have hfst_conv : ConvexOn ℝ D2 (Prod.fst : E2 → ℝ) :=
      ⟨convex_D2, fun x _ y _ a b _ _ _ => by simp⟩
    have hnfst_conv : ConvexOn ℝ D2 (fun x : E2 => -x.1) :=
      ⟨convex_D2, fun x _ y _ a b _ _ _ => by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith⟩
    have hfst_int : ∫ x : E2, x.1 ∂ν = (ν {p1}).toReal - (ν {p2}).toReal := by
      conv_lhs => rw [hν_decomp]
      have hi1 : Integrable (Prod.fst : E2 → ℝ) (ν {p1} • Measure.dirac p1) :=
        (integrable_dirac (by simp)).smul_measure (measure_ne_top ν _)
      have hi2 : Integrable (Prod.fst : E2 → ℝ) (ν {p2} • Measure.dirac p2) :=
        (integrable_dirac (by simp)).smul_measure (measure_ne_top ν _)
      rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
          integral_dirac, integral_dirac]
      simp [p1, p2, smul_eq_mul, sub_eq_add_neg]
    have hfst_ge : 0 ≤ (ν {p1}).toReal - (ν {p2}).toReal := by
      have h := hdom Prod.fst continuous_fst.continuousOn hfst_conv
      unfold m1 at h
      rw [integral_dirac_pair p1 p2 Prod.fst, hfst_int] at h
      have hp0 : p1.1 + p2.1 = 0 := by norm_num [p1, p2]
      linarith
    have hfst_le : (ν {p1}).toReal - (ν {p2}).toReal ≤ 0 := by
      have h := hdom (fun x => -x.1) continuous_fst.neg.continuousOn hnfst_conv
      unfold m1 at h
      rw [integral_neg, integral_neg, integral_dirac_pair p1 p2 Prod.fst, hfst_int] at h
      have hp0 : p1.1 + p2.1 = 0 := by norm_num [p1, p2]
      linarith
    have hsum_mass : (ν {p1}).toReal + (ν {p2}).toReal = 2 := by
      have htot : ν univ = ν {p1} + ν {p2} := by
        conv_lhs => rw [hν_decomp]
        simp
      have hreal : ν.real univ = (ν {p1}).toReal + (ν {p2}).toReal := by
        rw [Measure.real, htot, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
      linarith
    have hr1 : (ν {p1}).toReal = 1 := by linarith
    have hr2 : (ν {p2}).toReal = 1 := by linarith
    have hp1_eq : ν {p1} = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν {p1}), hr1, ENNReal.ofReal_one]
    have hp2_eq : ν {p2} = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν {p2}), hr2, ENNReal.ofReal_one]
    exact measure_eq_two_dirac hp12 ν hsupp hp1_eq hp2_eq

private lemma maximal_m2 : Maximal D2 m2 := by
  refine ⟨?_, ?_⟩
  · rw [ae_iff]
    change (Measure.dirac q1 + Measure.dirac q2) {x | x ∉ D2} = 0
    simp [Measure.dirac_apply, mem_D2_q1, mem_D2_q2]
  · intro ν _ hνD hdom
    have h1_le : (2 : ℝ) ≤ ν.real univ := by
      have h := hdom (fun _ => 1) continuousOn_const (convexOn_const 1 convex_D2)
      unfold m2 at h
      rw [integral_dirac_pair q1 q2 (fun _ => 1), integral_const, smul_eq_mul, mul_one] at h
      linarith
    have h1_ge : ν.real univ ≤ 2 := by
      have h := hdom (fun _ => -1) continuousOn_const (convexOn_const (-1) convex_D2)
      unfold m2 at h
      rw [integral_dirac_pair q1 q2 (fun _ => -1), integral_const, smul_eq_mul] at h
      linarith
    have hmass : ν.real univ = 2 := le_antisymm h1_ge h1_le
    let fAbs : E2 → ℝ := fun x => |x.1 - x.2|
    have hfAbs_cont : Continuous fAbs := (continuous_fst.sub continuous_snd).abs
    have hfAbs_conv : ConvexOn ℝ D2 fAbs := by
      refine ⟨convex_D2, fun x _ y _ a b ha hb _ => ?_⟩
      dsimp only [fAbs, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      calc |a * x.1 + b * y.1 - (a * x.2 + b * y.2)|
          = |a * (x.1 - x.2) + b * (y.1 - y.2)| := by ring_nf
        _ ≤ |a * (x.1 - x.2)| + |b * (y.1 - y.2)| := abs_add_le _ _
        _ = a * |x.1 - x.2| + b * |y.1 - y.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hAbs_le : 4 ≤ ∫ x, fAbs x ∂ν := by
      have h := hdom fAbs hfAbs_cont.continuousOn hfAbs_conv
      unfold m2 at h
      rw [integral_dirac_pair q1 q2 fAbs] at h
      have hval : fAbs q1 + fAbs q2 = 4 := by norm_num [fAbs, q1, q2]
      linarith
    have hAbs_ae_le : ∀ᵐ x ∂ν, fAbs x ≤ 2 := by
      filter_upwards [hνD] with x hx
      have hx1 : -1 ≤ x.1 ∧ x.1 ≤ 1 := hx.1
      have hx2 : -1 ≤ x.2 ∧ x.2 ≤ 1 := hx.2
      dsimp only [fAbs]
      rw [abs_le]
      constructor <;> linarith
    have hint_fAbs : Integrable fAbs ν := by
      refine Integrable.mono' (integrable_const (2 : ℝ)) hfAbs_cont.aestronglyMeasurable ?_
      filter_upwards [hAbs_ae_le] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact hx
    have hgap_zero : ∫ x, (2 - fAbs x) ∂ν = 0 := by
      have h1 : ∫ x, (2 - fAbs x) ∂ν = (∫ _x, (2 : ℝ) ∂ν) - ∫ x, fAbs x ∂ν :=
        integral_sub (integrable_const 2) hint_fAbs
      have h2 : ∫ _x, (2 : ℝ) ∂ν = 4 := by
        rw [integral_const, smul_eq_mul, hmass]; ring
      have hnn : 0 ≤ ∫ x, (2 - fAbs x) ∂ν := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [hAbs_ae_le] with x hx
        exact sub_nonneg.mpr hx
      linarith
    have hgap_ae : ∀ᵐ x ∂ν, 2 - fAbs x = 0 := by
      have hnn : 0 ≤ᵐ[ν] fun x => 2 - fAbs x := by
        filter_upwards [hAbs_ae_le] with x hx
        exact sub_nonneg.mpr hx
      exact (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const 2).sub hint_fAbs)).mp hgap_zero
    have hsupp_ae : ∀ᵐ x ∂ν, x ∈ ({q1, q2} : Set E2) := by
      filter_upwards [hνD, hgap_ae] with x hx hgap
      have hx1 : -1 ≤ x.1 ∧ x.1 ≤ 1 := hx.1
      have hx2 : -1 ≤ x.2 ∧ x.2 ≤ 1 := hx.2
      have habs : |x.1 - x.2| = 2 := by dsimp [fAbs] at hgap; linarith
      rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
      · left; exact Prod.ext (by dsimp [q1]; linarith) (by dsimp [q1]; linarith)
      · right; exact Prod.ext (by dsimp [q2]; linarith) (by dsimp [q2]; linarith)
    have hsupp : ν ({q1, q2}ᶜ) = 0 := ae_iff.mp hsupp_ae
    have hq12 : q1 ≠ q2 := by intro h; have := congr_arg Prod.fst h; norm_num [q1, q2] at this
    have hν_decomp : ν = ν {q1} • Measure.dirac q1 + ν {q2} • Measure.dirac q2 := by
      ext s hs
      have hcompl : ν (s ∩ ({q1, q2} : Set E2)ᶜ) = 0 := measure_mono_null inter_subset_right hsupp
      have hsplit : ν s = ν (s ∩ {q1, q2}) := by
        have h1 := measure_inter_add_sdiff s (measurableSet_singleton q1 |>.union (measurableSet_singleton q2)) (μ := ν)
        have hpair : ({q1} ∪ {q2} : Set E2) = {q1, q2} := rfl
        rw [hpair] at h1
        have hdiff : s \ {q1, q2} = s ∩ ({q1, q2} : Set E2)ᶜ := rfl
        rw [hdiff, hcompl, add_zero] at h1
        exact h1.symm
      rw [hsplit]
      have hunion : s ∩ {q1, q2} = (s ∩ {q1}) ∪ (s ∩ {q2}) := by ext x; simp [and_or_left]
      have hdisj : Disjoint (s ∩ {q1}) (s ∩ {q2}) := by
        rw [Set.disjoint_left]; rintro x ⟨_, rfl⟩ ⟨_, h2⟩; exact hq12 h2
      rw [hunion, measure_union hdisj (hs.inter (measurableSet_singleton q2))]
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
      congr 1
      · by_cases h : q1 ∈ s
        · have : s ∩ {q1} = {q1} := by ext x; simp [h]
          rw [this, Set.indicator_of_mem h, Pi.one_apply, mul_one]
        · have : s ∩ {q1} = ∅ := by ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]; rintro hx rfl; exact h hx
          rw [this, measure_empty, Set.indicator_of_notMem h, mul_zero]
      · by_cases h : q2 ∈ s
        · have : s ∩ {q2} = {q2} := by ext x; simp [h]
          rw [this, Set.indicator_of_mem h, Pi.one_apply, mul_one]
        · have : s ∩ {q2} = ∅ := by ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]; rintro hx rfl; exact h hx
          rw [this, measure_empty, Set.indicator_of_notMem h, mul_zero]
    have hfst_conv : ConvexOn ℝ D2 (Prod.fst : E2 → ℝ) :=
      ⟨convex_D2, fun x _ y _ a b _ _ _ => by simp⟩
    have hnfst_conv : ConvexOn ℝ D2 (fun x : E2 => -x.1) :=
      ⟨convex_D2, fun x _ y _ a b _ _ _ => by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith⟩
    have hfst_int : ∫ x : E2, x.1 ∂ν = (ν {q1}).toReal - (ν {q2}).toReal := by
      conv_lhs => rw [hν_decomp]
      have hi1 : Integrable (Prod.fst : E2 → ℝ) (ν {q1} • Measure.dirac q1) :=
        (integrable_dirac (by simp)).smul_measure (measure_ne_top ν _)
      have hi2 : Integrable (Prod.fst : E2 → ℝ) (ν {q2} • Measure.dirac q2) :=
        (integrable_dirac (by simp)).smul_measure (measure_ne_top ν _)
      rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
          integral_dirac, integral_dirac]
      simp [q1, q2, smul_eq_mul, sub_eq_add_neg]
    have hfst_ge : 0 ≤ (ν {q1}).toReal - (ν {q2}).toReal := by
      have h := hdom Prod.fst continuous_fst.continuousOn hfst_conv
      unfold m2 at h
      rw [integral_dirac_pair q1 q2 Prod.fst, hfst_int] at h
      have hq0 : q1.1 + q2.1 = 0 := by norm_num [q1, q2]
      linarith
    have hfst_le : (ν {q1}).toReal - (ν {q2}).toReal ≤ 0 := by
      have h := hdom (fun x => -x.1) continuous_fst.neg.continuousOn hnfst_conv
      unfold m2 at h
      rw [integral_neg, integral_neg, integral_dirac_pair q1 q2 Prod.fst, hfst_int] at h
      have hq0 : q1.1 + q2.1 = 0 := by norm_num [q1, q2]
      linarith
    have hsum_mass : (ν {q1}).toReal + (ν {q2}).toReal = 2 := by
      have htot : ν univ = ν {q1} + ν {q2} := by
        conv_lhs => rw [hν_decomp]
        simp
      have hreal : ν.real univ = (ν {q1}).toReal + (ν {q2}).toReal := by
        rw [Measure.real, htot, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
      linarith
    have hr1 : (ν {q1}).toReal = 1 := by linarith
    have hr2 : (ν {q2}).toReal = 1 := by linarith
    have hq1_eq : ν {q1} = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν {q1}), hr1, ENNReal.ofReal_one]
    have hq2_eq : ν {q2} = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν {q2}), hr2, ENNReal.ofReal_one]
    exact measure_eq_two_dirac hq12 ν hsupp hq1_eq hq2_eq

end Mo314348Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314348.main) := by
  intro hmain
  let μ : SignedMeasure Mo314348Proof.E2 := Mo314348Proof.m1.toSignedMeasure
  let ν : SignedMeasure Mo314348Proof.E2 := Mo314348Proof.m2.toSignedMeasure
  have hJ1 := Mo314348Proof.toJordanDecomposition_toSignedMeasure_pos Mo314348Proof.m1
  have hJ2 := Mo314348Proof.toJordanDecomposition_toSignedMeasure_pos Mo314348Proof.m2
  have hB1 : Boundary Mo314348Proof.D2 μ := by
    unfold Boundary
    rw [hJ1.1, hJ1.2, add_zero]
    exact Mo314348Proof.maximal_m1
  have hB2 : Boundary Mo314348Proof.D2 ν := by
    unfold Boundary
    rw [hJ2.1, hJ2.2, add_zero]
    exact Mo314348Proof.maximal_m2
  have heval : ∀ f : Mo314348Proof.E2 → ℝ, ContinuousOn f Mo314348Proof.D2 →
      AffineOn Mo314348Proof.D2 f → Evaluation μ f = Evaluation ν f := by
    intro f _ haff
    unfold Evaluation
    rw [hJ1.1, hJ1.2, hJ2.1, hJ2.2, integral_zero_measure, sub_zero, sub_zero]
    have h1 : ∫ x, f x ∂Mo314348Proof.m1 = f Mo314348Proof.p1 + f Mo314348Proof.p2 := by
      unfold Mo314348Proof.m1
      rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
          integral_dirac, integral_dirac]
    have h2 : ∫ x, f x ∂Mo314348Proof.m2 = f Mo314348Proof.q1 + f Mo314348Proof.q2 := by
      unfold Mo314348Proof.m2
      rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
          integral_dirac, integral_dirac]
    rw [h1, h2]
    have hp := haff Mo314348Proof.p1 Mo314348Proof.mem_D2_p1 Mo314348Proof.p2
      Mo314348Proof.mem_D2_p2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hq := haff Mo314348Proof.q1 Mo314348Proof.mem_D2_q1 Mo314348Proof.q2
      Mo314348Proof.mem_D2_q2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hmid : ((1 / 2 : ℝ) • Mo314348Proof.p1 + (1 / 2 : ℝ) • Mo314348Proof.p2) =
        ((1 / 2 : ℝ) • Mo314348Proof.q1 + (1 / 2 : ℝ) • Mo314348Proof.q2) := by
      ext <;> norm_num [Mo314348Proof.p1, Mo314348Proof.p2, Mo314348Proof.q1, Mo314348Proof.q2]
    rw [hmid] at hp
    linarith
  have heq : μ = ν := hmain Mo314348Proof.E2 Mo314348Proof.D2
    Mo314348Proof.isCompact_D2 Mo314348Proof.convex_D2 μ ν hB1 hB2 heval
  have hval := congr_arg (fun s : SignedMeasure Mo314348Proof.E2 => s {Mo314348Proof.p1}) heq
  dsimp only [μ, ν] at hval
  rw [Measure.toSignedMeasure_apply, Measure.toSignedMeasure_apply] at hval
  simp only [measurableSet_singleton, ↓reduceIte] at hval
  have hm1 : Mo314348Proof.m1 {Mo314348Proof.p1} = 1 := by
    unfold Mo314348Proof.m1
    rw [Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hne : Mo314348Proof.p2 ≠ Mo314348Proof.p1 := by
      intro h; have := congr_arg Prod.fst h; norm_num [Mo314348Proof.p1, Mo314348Proof.p2] at this
    rw [Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_notMem (by simpa using hne), add_zero]
    rfl
  have hm2 : Mo314348Proof.m2 {Mo314348Proof.p1} = 0 := by
    unfold Mo314348Proof.m2
    rw [Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hne1 : Mo314348Proof.q1 ≠ Mo314348Proof.p1 := by
      intro h; have := congr_arg Prod.snd h; norm_num [Mo314348Proof.p1, Mo314348Proof.q1] at this
    have hne2 : Mo314348Proof.q2 ≠ Mo314348Proof.p1 := by
      intro h; have := congr_arg Prod.fst h; norm_num [Mo314348Proof.p1, Mo314348Proof.q2] at this
    rw [Set.indicator_of_notMem (by simpa using hne1), Set.indicator_of_notMem (by simpa using hne2), add_zero]
  rw [Measure.real, Measure.real, hm1, hm2] at hval
  norm_num at hval
