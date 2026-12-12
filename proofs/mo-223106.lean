import OMAStatements.S_mo_223106
import Mathlib

namespace Skorokhod223106

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

/-- The normalized difference of the motions on two independent copies. -/
noncomputable def difference {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω × Ω) : ℝ :=
  (Real.sqrt 2)⁻¹ * (B t w.1 - B t w.2)

theorem positiveTube {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (T : ℝ≥0) :
    ∃ A : Set (Ω × Ω), MeasurableSet A ∧ 0 < (P.prod P) A ∧
      ∀ w ∈ A, ∀ t ≤ T, |difference B t w| ≤ 1 / 2 := by
  let D := Icc (0 : ℝ≥0) T
  let : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty D := ⟨⟨0, ⟨le_rfl, zero_le⟩⟩⟩
  let d : ℕ → D := denseSeq D
  let k : ℕ → C(D, ℝ) := denseSeq (C(D, ℝ))
  let E (i : ℕ) : Set Ω := ⋂ j : ℕ, {ω | |B (d j).1 ω - k i (d j)| ≤ 1 / 8}
  have hEm (i) : MeasurableSet (E i) := by
    unfold E
    exact MeasurableSet.iInter fun j =>
      measurableSet_le ((hm (d j).1).sub measurable_const).abs measurable_const
  have hCover : (⋃ i, E i) = univ := by
    apply eq_univ_of_forall
    intro ω
    let g : C(D, ℝ) := ⟨fun t => B t.1 ω, (hc ω).comp continuous_subtype_val⟩
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (C(D, ℝ))) g
      (1 / 8) (by norm_num)
    refine mem_iUnion.mpr ⟨i, mem_iInter.mpr fun j => ?_⟩
    have hle : dist (g (d j)) (k i (d j)) ≤ dist g (k i) :=
      ContinuousMap.dist_apply_le_dist (d j)
    change |B (d j).1 ω - k i (d j)| ≤ 1 / 8
    have he := hle.trans hi.le
    change dist (B (d j).1 ω) (k i (d j)) ≤ 1/8 at he
    rwa [Real.dist_eq] at he
  have hpos : ∃ i, 0 < P (E i) := by
    by_contra! hn
    have hz := measure_iUnion_null (μ := P) (fun i => le_antisymm (hn i) zero_le)
    rw [hCover, measure_univ] at hz
    exact one_ne_zero hz
  obtain ⟨i, hi⟩ := hpos
  refine ⟨E i ×ˢ E i, (hEm i).prod (hEm i), ?_, ?_⟩
  · rw [Measure.prod_prod]
    exact ENNReal.mul_pos hi.ne' hi.ne'
  · rintro ⟨x, y⟩ hxy t ht
    have hb (ω : Ω) (hω : ω ∈ E i) (s : D) :
        |B s.1 ω - k i s| ≤ 1 / 8 := by
      refine (denseRange_denseSeq D).induction_on (p := fun r : D => |B r.1 ω - k i r| ≤ 1/8) s ?_ ?_
      · exact isClosed_le (((hc ω).comp continuous_subtype_val).sub (k i).continuous).abs
          continuous_const
      · exact fun j => (mem_iInter.mp hω) j
    have hx := hb x hxy.1 ⟨t, ⟨zero_le, ht⟩⟩
    have hy := hb y hxy.2 ⟨t, ⟨zero_le, ht⟩⟩
    have hd : |B t x - B t y| ≤ (1 / 4 : ℝ) := by
      have h := abs_add_le (B t x - k i ⟨t, ⟨zero_le, ht⟩⟩) (-(B t y - k i ⟨t, ⟨zero_le, ht⟩⟩))
      rw [abs_neg, show B t x - k i ⟨t, ⟨zero_le, ht⟩⟩ + -(B t y - k i ⟨t, ⟨zero_le, ht⟩⟩) = B t x - B t y by ring] at h
      linarith
    have hs : (1 : ℝ) ≤ Real.sqrt 2 := by
      calc
        1 = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    have hi' : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
    rw [difference, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt 2)⁻¹)]
    exact (mul_le_mul hi' hd (abs_nonneg _) zero_le_one).trans (by norm_num)

def call (k x : ℝ) : ℝ := max (x - k) 0

private def tent (x : ℝ) : ℝ := max (1 - |x|) 0

private theorem call_tent (x : ℝ) :
    tent x = call (-1) x - 2 * call 0 x + call 1 x := by
  unfold tent call
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left (by linarith : 0 ≤ x - 0),
      max_eq_left (by linarith : 0 ≤ x - -1)]
    by_cases hx₁ : x ≤ 1
    · rw [max_eq_left (by linarith : 0 ≤ 1-x), max_eq_right (by linarith : x-1 ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : 1-x ≤ 0), max_eq_left (by linarith : 0 ≤ x-1)]
      ring
  · rw [abs_of_nonpos hx, max_eq_right (by linarith : x-0 ≤ 0),
      max_eq_right (by linarith : x-1 ≤ 0)]
    by_cases hx₁ : -1 ≤ x
    · rw [max_eq_left (by linarith : 0 ≤ 1 - -x), max_eq_left (by linarith : 0 ≤ x - -1)]
      ring
    · rw [max_eq_right (by linarith : 1 - -x ≤ 0), max_eq_right (by linarith : x - -1 ≤ 0)]
      ring

theorem noBoundedMatch {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ)
    (hp : ∀ T, ∃ A : Set Ω, MeasurableSet A ∧ 0 < P A ∧ ∀ w ∈ A, ∀ t ≤ T, |X t w| ≤ 1/2)
    {Y : Ω → ℝ} (hy : ∀ᵐ ω ∂P, |Y ω| = 1) (hiy : ∀ k, Integrable (call k ∘ Y) P)
    {σ : Ω → ℝ≥0} (hσ : ∃ T, ∀ᵐ ω ∂P, σ ω ≤ T) :
    ¬ (∀ k ∈ ({-1, 0, 1} : Finset ℝ),
      Integrable (fun ω => call k (X (σ ω) ω)) P ∧
        ∫ ω, call k (X (σ ω) ω) ∂P = ∫ ω, call k (Y ω) ∂P) := by
  classical
  intro H
  let Z (ω : Ω) := X (σ ω) ω
  have hn := H (-1) (by simp)
  have hz := H 0 (by simp)
  have hp₁ := H 1 (by simp)
  have combine {W : Ω → ℝ} (hn' : Integrable (call (-1) ∘ W) P)
      (hz' : Integrable (call 0 ∘ W) P) (hp' : Integrable (call 1 ∘ W) P) :
      Integrable (tent ∘ W) P ∧
      (∫ ω, tent (W ω) ∂P) =
        (∫ ω, call (-1) (W ω) ∂P) - 2 * (∫ ω, call 0 (W ω) ∂P) +
        (∫ ω, call 1 (W ω) ∂P) := by
    have he : tent ∘ W = fun ω => call (-1) (W ω) - 2 * call 0 (W ω) + call 1 (W ω) :=
      funext fun ω => call_tent (W ω)
    rw [he]
    refine ⟨(hn'.sub (hz'.const_mul 2)).add hp', ?_⟩
    change (∫ ω, (tent ∘ W) ω ∂P) = _
    rw [he]
    have hsub : Integrable (fun ω => call (-1) (W ω) - 2 * call 0 (W ω)) P :=
      hn'.sub (hz'.const_mul 2)
    rw [integral_add hsub (show Integrable (fun ω => call 1 (W ω)) P from hp'),
      integral_sub (show Integrable (fun ω => call (-1) (W ω)) P from hn')
        (show Integrable (fun ω => 2 * call 0 (W ω)) P from hz'.const_mul 2),
      integral_const_mul]
  have hi0 : (∫ ω, tent (Y ω) ∂P) = 0 := by
    rw [← integral_zero]
    apply integral_congr_ae
    exact hy.mono fun ω h => by simp [tent, h]
  have he0 : (∫ ω, tent (Z ω) ∂P) = 0 := by
    rw [(combine hn.1 hz.1 hp₁.1).2, hn.2, hz.2, hp₁.2, ←
      (combine (hiy (-1)) (hiy 0) (hiy 1)).2, hi0]
  have ha : ∀ᵐ ω ∂P, tent (Z ω) = 0 :=
    (integral_eq_zero_iff_of_nonneg
      (show 0 ≤ tent ∘ Z from fun _ => le_max_right _ _) (combine hn.1 hz.1 hp₁.1).1).mp he0
  obtain ⟨T, hT⟩ := hσ
  obtain ⟨A, _, hA, hAb⟩ := hp T
  have hsub : A ≤ᵐ[P] {ω | ¬ tent (Z ω) = 0} := by
    filter_upwards [hT] with ω hTω
    intro hω h
    have hZ := hAb ω hω (σ ω) hTω
    have hpos : 0 < tent (Z ω) := (by
      unfold tent
      have hh : 0 < 1 - |Z ω| := by dsimp [Z]; linarith
      exact hh.trans_le (le_max_left _ _))
    exact hpos.ne' h
  exact hA.not_ge ((measure_mono_ae hsub).trans_eq (ae_iff.mp ha))

end Skorokhod223106

namespace Skorokhod223106

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

private def hitSet {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : Set ℝ≥0 :=
  {t | 1 ≤ |X t ω|}

noncomputable def exit {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  sInf (((↑) : ℝ≥0 → ℝ≥0∞) '' hitSet X ω)

private theorem hitInf_mem {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (X · ω)) {ω : Ω} (hn : (hitSet X ω).Nonempty) :
    sInf (hitSet X ω) ∈ hitSet X ω :=
  (isClosed_le continuous_const (hc ω).abs).csInf_mem hn (OrderBot.bddBelow _)

private theorem exit_coe {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hn : (hitSet X ω).Nonempty) : exit X ω = ↑(sInf (hitSet X ω)) := by
  rw [exit, ENNReal.coe_sInf hn]
  exact sInf_image

private theorem exit_top {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hn : ¬ (hitSet X ω).Nonempty) : exit X ω = ⊤ := by
  simp [exit, Set.not_nonempty_iff_eq_empty.mp hn]

theorem exit_le_iff {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (X · ω)) (t : ℝ≥0) (ω : Ω) :
    exit X ω ≤ ↑t ↔ ∃ s ≤ t, 1 ≤ |X s ω| := by
  constructor
  · intro he
    have hn : (hitSet X ω).Nonempty := by
      by_contra h
      rw [exit_top h] at he
      exact ENNReal.coe_ne_top (top_le_iff.mp he)
    rw [exit_coe hn, ENNReal.coe_le_coe] at he
    exact ⟨_, he, hitInf_mem hc hn⟩
  · rintro ⟨s, hst, hhit⟩
    have hs : (s : ℝ≥0∞) ∈ ((↑) '' hitSet X ω) :=
      mem_image_of_mem _ (show s ∈ hitSet X ω from hhit)
    exact (sInf_le hs).trans (ENNReal.coe_le_coe.mpr hst)

theorem exit_isStoppingTime {Ω : Type*} {m : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 m}
    (ha : Adapted F X) (hc : ∀ ω, Continuous (X · ω)) :
    IsStoppingTime F (exit X) := by
  intro t
  let D := Icc (0 : ℝ≥0) t
  let : Nonempty D := ⟨⟨0, ⟨le_rfl, zero_le⟩⟩⟩
  let d : ℕ → D := denseSeq D
  let v (ω : Ω) : ℝ≥0∞ := ⨆ i, ENNReal.ofReal |X (d i).1 ω|
  have hvm : Measurable[F t] v := by
    let : MeasurableSpace Ω := F t
    exact Measurable.iSup fun i =>
      ENNReal.measurable_ofReal.comp (((ha (d i).1).mono (F.mono (d i).2.2) le_rfl).abs)
  have heq (ω : Ω) : exit X ω ≤ ↑t ↔ 1 ≤ v ω := by
    rw [exit_le_iff hc]
    have hb (s : D) : ENNReal.ofReal |X s.1 ω| ≤ v ω := by
      refine (denseRange_denseSeq D).induction_on
        (p := fun r : D => ENNReal.ofReal |X r.1 ω| ≤ v ω) s ?_ ?_
      · exact isClosed_le (ENNReal.continuous_ofReal.comp
          (((hc ω).comp continuous_subtype_val).abs)) continuous_const
      · exact fun i => le_iSup (fun i => ENNReal.ofReal |X (d i).1 ω|) i
    constructor
    · rintro ⟨s, hst, hs⟩
      exact (by simpa using (ENNReal.ofReal_le_ofReal hs).trans (hb ⟨s,⟨zero_le,hst⟩⟩))
    · intro h
      let : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
      obtain ⟨s, _, hmax⟩ := isCompact_univ.exists_isMaxOn
        (univ_nonempty : (univ : Set D).Nonempty)
        (((hc ω).comp continuous_subtype_val).abs.continuousOn)
      have hv : v ω ≤ ENNReal.ofReal |X s.1 ω| :=
        iSup_le fun i => ENNReal.ofReal_le_ofReal (hmax (mem_univ (d i)))
      exact ⟨s.1, s.2.2, (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp (by simpa using h.trans hv)⟩
  convert measurableSet_le measurable_const hvm using 1
  ext ω
  exact heq ω

private theorem hit_value {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (X · ω)) (hzero : ∀ ω, X 0 ω = 0)
    {ω : Ω} (hn : (hitSet X ω).Nonempty) :
    |X (sInf (hitSet X ω)) ω| = 1 := by
  have hhit : 1 ≤ |X (sInf (hitSet X ω)) ω| := hitInf_mem hc hn
  apply hhit.antisymm'
  by_contra! h
  obtain ⟨s, hs, hse⟩ := intermediate_value_Icc (zero_le : 0 ≤ sInf (hitSet X ω))
    (hc ω).abs.continuousOn
    (show (1 : ℝ) ∈ Icc |X 0 ω| |X (sInf (hitSet X ω)) ω| from
      ⟨by simp [hzero], h.le⟩)
  have hl : sInf (hitSet X ω) ≤ s := csInf_le (OrderBot.bddBelow _)
    (show s ∈ hitSet X ω from hse.ge)
  have hEq := hl.antisymm hs.2
  exact h.ne' (hEq ▸ hse)

theorem exit_abs_terminal {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (X · ω)) (hzero : ∀ ω, X 0 ω = 0)
    (ω : Ω) (h : exit X ω ≠ ⊤) : |X (exit X ω).toNNReal ω| = 1 := by
  have hn : (hitSet X ω).Nonempty := by
    by_contra h'
    exact h (exit_top h')
  rw [exit_coe hn, ENNReal.toNNReal_coe]
  exact hit_value hc hzero hn

theorem exit_abs_stopped {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (X · ω)) (hzero : ∀ ω, X 0 ω = 0)
    (t : ℝ≥0) (ω : Ω) : |X (min (exit X ω) ↑t).toNNReal ω| ≤ 1 := by
  by_cases he : exit X ω ≤ ↑t
  · rw [min_eq_left he, exit_abs_terminal hc hzero ω (fun h => ENNReal.coe_ne_top (top_le_iff.mp (h ▸ he)))]
  · rw [min_eq_right (le_of_not_ge he), ENNReal.toNNReal_coe]
    exact (not_le.mp (fun h => he ((exit_le_iff hc _ _).mpr ⟨t, le_rfl, h⟩))).le

end Skorokhod223106

namespace Skorokhod223106

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

theorem exit_finite_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal X P) (hc : ∀ ω, Continuous (X · ω)) :
    ∀ᵐ ω ∂P, exit X ω ≠ ⊤ := by
  let U (n : ℕ) : Set ℝ := {x | |x| ≤ ((n : ℝ) + 1)⁻¹}
  have hUm (n) : MeasurableSet (U n) := measurableSet_le measurable_abs measurable_const
  have hUanti : Antitone U := by
    intro n m hnm x hx
    change |x| ≤ ((m : ℝ) + 1)⁻¹ at hx
    change |x| ≤ ((n : ℝ) + 1)⁻¹
    exact hx.trans (inv_anti₀ (by positivity) (by gcongr))
  have hUI : (⋂ n, U n) = {(0 : ℝ)} := by
    ext x
    simp only [mem_iInter, U, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro h
      by_contra hx
      obtain ⟨n, hn⟩ := exists_nat_gt (|x|⁻¹)
      have hcontr := (inv_lt_comm₀ (show 0 < |x| from abs_pos.mpr hx)
        (show 0 < (n : ℝ) + 1 by positivity)).mp
        (hn.trans (lt_add_one _))
      exact (not_lt_of_ge (h n)) hcontr
    · rintro rfl n
      rw [abs_zero]
      positivity
  have hb (n : ℕ) : P {ω | exit X ω = ⊤} ≤ (gaussianReal 0 1) (U n) := by
    let c : ℝ≥0 := (n : ℝ≥0) + 1
    have hc₀ : c ≠ 0 := by unfold c; positivity
    have hL := ((hB.smul (c := c ^ 2) (pow_ne_zero _ hc₀)).hasLaw_eval 1).measure_eq (hUm n)
    rw [← hL]
    apply measure_mono
    intro ω hω
    have hx : |X (c ^ 2) ω| < 1 := by
      by_contra! hn
      have ht := (exit_le_iff hc (c ^ 2) ω).mpr ⟨c ^ 2, le_rfl, hn⟩
      rw [show exit X ω = ⊤ from hω] at ht
      exact ENNReal.coe_ne_top (top_le_iff.mp ht)
    change |(Real.sqrt ((c ^ 2 : ℝ≥0) : ℝ))⁻¹ * X (c ^ 2 * 1) ω| ≤ _
    have hroot : Real.sqrt ((c ^ 2 : ℝ≥0) : ℝ) = c := by
      simpa only [NNReal.coe_pow] using (Real.sqrt_sq (show (0 : ℝ) ≤ (c : ℝ) from c.2))
    rw [hroot, mul_one, abs_mul, abs_of_nonneg (inv_nonneg.mpr (show (0 : ℝ) ≤ (c : ℝ) from c.2))]
    exact (mul_le_mul_of_nonneg_left hx.le (inv_nonneg.mpr (show (0 : ℝ) ≤ (c : ℝ) from c.2))).trans_eq (by simp [c])
  have hnull : (gaussianReal 0 1) (⋂ n, U n) = 0 := by
    rw [hUI]
    exact (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero) (measure_singleton _)
  have hz : P {ω | exit X ω = ⊤} = 0 := by
    apply le_antisymm _ zero_le
    rw [← hnull, hUanti.measure_iInter (fun i => (hUm i).nullMeasurableSet)]
    · exact le_iInf hb
    · exact ⟨0, measure_ne_top _ _⟩
  apply ae_iff.mpr
  simpa only [not_not] using hz

end Skorokhod223106
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace Skorokhod223106

theorem independentDifference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IsPreBrownianReal (fun t (w : Ω × Ω) => (Real.sqrt 2)⁻¹ * (B t w.1 - B t w.2)) (P.prod P) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hf : HasLaw Prod.fst P (P.prod P) := measurePreserving_fst.hasLaw
  have hs : HasLaw Prod.snd P (P.prod P) := measurePreserving_snd.hasLaw
  have fl (t : ℝ≥0) := ((hB.hasLaw_eval t).comp hf).hasGaussianLaw.memLp_two
  have sl (t : ℝ≥0) := ((hB.hasLaw_eval t).comp hs).hasGaussianLaw.memLp_two
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun t => ?_) (fun s t hst => ?_)
  · constructor
    intro I
    have h := hB.hasLaw I
    have hi := indepFun_prod₀ h.aemeasurable h.aemeasurable
    exact (hi.hasGaussianLaw (h.comp hf).hasGaussianLaw (h.comp hs).hasGaussianLaw).sub.fun_smul _
  · rw [integral_const_mul]
    change _ * (∫ w, ((B t ∘ Prod.fst) w - (B t ∘ Prod.snd) w) ∂P.prod P) = _
    rw [integral_sub ((fl t).integrable (by norm_num)) ((sl t).integrable (by norm_num)),
      hf.integral_comp (hB.integrable_eval t).aestronglyMeasurable,
      hs.integral_comp (hB.integrable_eval t).aestronglyMeasurable, sub_self, mul_zero]
  · have cross (i j : ℝ≥0) : cov[B i ∘ Prod.fst, B j ∘ Prod.snd; P.prod P] = 0 :=
      (indepFun_prod₀ (hB.aemeasurable i) (hB.aemeasurable j)).covariance_eq_zero (fl i) (sl j)
    rw [covariance_const_mul_left, covariance_const_mul_right]
    erw [
      covariance_fun_sub_fun_sub (fl s) (sl s) (fl t) (sl t),
      cross, covariance_comm (B s ∘ Prod.snd) (B t ∘ Prod.fst), cross,
      hf.covariance_comp (hB.aemeasurable s) (hB.aemeasurable t),
      hs.covariance_comp (hB.aemeasurable s) (hB.aemeasurable t),
      hB.covariance_eval, min_eq_left hst]
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end Skorokhod223106

namespace Skorokhod223106

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

private theorem regularize {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∃ b : ℝ≥0 → Ω → ℝ, IsPreBrownianReal b P ∧ (∀ t, Measurable (b t)) ∧
      (∀ ω, Continuous (b · ω)) ∧ (∀ ω, b 0 ω = 0) := by
  classical
  have hgood : ∀ᵐ ω ∂P, Continuous (B · ω) ∧ B 0 ω = 0 :=
    hB.cont.and hB.eval_zero_ae_eq_zero
  obtain ⟨s, hsub, hsm, hsnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  let b (t : ℝ≥0) := s.piecewise (fun _ : Ω => (0 : ℝ)) (B t)
  have hsn (ω : Ω) (hw : ω ∉ s) : Continuous (B · ω) ∧ B 0 ω = 0 := by
    by_contra h
    exact hw (hsub h)
  have hb (t : ℝ≥0) : B t =ᵐ[P] b t := by
    have hf : ∀ᵐ ω ∂P, ω ∉ s := ae_iff.mpr (by simpa using hsnull)
    exact hf.mono fun ω hw => (piecewise_eq_of_notMem s _ _ hw).symm
  refine ⟨b, hB.toIsPreBrownianReal.congr hb, fun t => measurable_const.piecewise hsm (hm t), ?_, ?_⟩
  · intro ω
    by_cases hw : ω ∈ s
    · simpa only [b, piecewise_eq_of_mem _ _ _ hw] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
    · simpa only [b, piecewise_eq_of_notMem _ _ _ hw] using (hsn ω hw).1
  · intro ω
    by_cases hw : ω ∈ s
    · exact piecewise_eq_of_mem _ _ _ hw
    · exact (piecewise_eq_of_notMem _ _ _ hw).trans (hsn ω hw).2

theorem solution :
    type_of% @OMA.S_mo_223106.main := by
  intro Ω _ P _ B hB hBm
  obtain ⟨b, hbB, hbm, hbc, hbzero⟩ := regularize hB hBm
  let X := difference b
  let Q := P.prod P
  have hX (t : ℝ≥0) : StronglyMeasurable (X t) :=
    ((measurable_const.mul (((hbm t).comp measurable_fst).sub
      ((hbm t).comp measurable_snd))) : Measurable (X t)).stronglyMeasurable
  have hc (w : Ω × Ω) : Continuous (X · w) :=
    continuous_const.mul ((hbc w.1).sub (hbc w.2))
  have hX0 (w : Ω × Ω) : X 0 w = 0 := by simp [X, difference, hbzero]
  have hXBrown : IsBrownianReal X Q :=
    ⟨independentDifference hbB, ae_of_all _ hc⟩
  let F := Filtration.natural X hX
  let τ := exit X
  have hτ : IsStoppingTime F τ :=
    exit_isStoppingTime (Filtration.stronglyAdapted_natural hX).adapted hc
  have hfin : ∀ᵐ w ∂Q, τ w ≠ ⊤ := exit_finite_ae hXBrown.toIsPreBrownianReal hc
  have hτm : Measurable τ := by
    apply measurable_of_Iic
    intro t
    induction t using ENNReal.recTopCoe with
    | top => simp
    | coe t => exact F.le t _ (hτ t)
  have hj : Measurable (Function.uncurry X) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hc hX).measurable
  let Y (w : Ω × Ω) := X (τ w).toNNReal w
  let W (t : ℝ≥0) (w : Ω × Ω) := X (min (τ w) ↑t).toNNReal w
  have hmY : Measurable Y := hj.comp
    (Measurable.prodMk (ENNReal.measurable_toNNReal.comp hτm) measurable_id)
  have hmW (t : ℝ≥0) : Measurable (W t) := hj.comp
    (Measurable.prodMk (ENNReal.measurable_toNNReal.comp (hτm.min measurable_const)) measurable_id)
  have hY : ∀ᵐ w ∂Q, |Y w| = 1 :=
    hfin.mono fun w hw => exit_abs_terminal hc hX0 w hw
  have hInt : ∀ k, Integrable (call k ∘ Y) Q := by
    intro k
    have hmC : Measurable (call k ∘ Y) :=
      (show Measurable (call k) by unfold call; fun_prop).comp hmY
    rw [← memLp_one_iff_integrable]
    refine MemLp.of_bound hmC.aestronglyMeasurable (1+|k|) ?_
    filter_upwards [hY] with w hw
    change ‖max (Y w-k) 0‖ ≤ 1+|k|
    rw [Real.norm_of_nonneg (le_max_right (Y w-k) 0)]
    exact max_le (by linarith [le_abs_self (Y w), neg_le_abs k]) (by positivity)
  have hW : UniformIntegrable W 1 Q := by
    apply uniformIntegrable_of le_rfl ENNReal.one_ne_top
      (fun t => (hmW t).aestronglyMeasurable)
    intro ε _
    refine ⟨2, fun t => ?_⟩
    have hS : {w : Ω × Ω | (2 : ℝ≥0) ≤ ‖W t w‖₊} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hbound : |W t w| ≤ 1 := exit_abs_stopped hc hX0 t w
      have htoo : (2 : ℝ) ≤ |W t w| := by
        rw [← Real.norm_eq_abs]
        exact_mod_cast hw
      linarith
    rw [hS, Set.indicator_empty]
    change eLpNorm (0 : Ω × Ω → ℝ) 1 Q ≤ ENNReal.ofReal ε
    simp
  have hflip (t : ℝ≥0) (w : Ω × Ω) : X t w.swap = -X t w := by
    simp only [X, difference, Prod.fst_swap, Prod.snd_swap]
    ring
  have htime (w : Ω × Ω) : τ w.swap = τ w := by
    have he : hitSet X w.swap = hitSet X w := by
      ext t
      simp [hitSet, hflip]
    simp only [τ, exit, he]
  have hYflip (w : Ω × Ω) : Y w.swap = -Y w := by
    change X (τ w.swap).toNNReal w.swap = _
    rw [htime, hflip]
  have hcenter : ∫ w, Y w ∂Q = 0 := by
    have he := integral_prod_swap (μ := P) (ν := P) Y
    change (∫ w, Y w.swap ∂Q) = _ at he
    simp_rw [hYflip] at he
    rw [integral_neg] at he
    linarith
  refine ⟨X, hXBrown, hX, τ, hτ, hfin, hW, hmY, hY, hcenter, ?_⟩
  intro σ hσ
  exact noBoundedMatch Q X (positiveTube P b hbm hbc) hY hInt hσ

end Skorokhod223106

theorem OMA.solution : type_of% @OMA.S_mo_223106.main := Skorokhod223106.solution
