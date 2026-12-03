import OMAStatements.S_mo_165744
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.S_mo_165744

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def e2 : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

private lemma e2_mp : MeasurePreserving e2 volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma e2_apply (x : E2) : e2 x = (x 0, x 1) := rfl

private lemma e2_symm_apply_zero (p : ℝ × ℝ) : (e2.symm p) 0 = p.1 := rfl

private lemma e2_symm_apply_one (p : ℝ × ℝ) : (e2.symm p) 1 = p.2 := rfl

private lemma norm_sq_E2 (x : E2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma integrableOn_abs_rpow_half (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun t : ℝ => |t| ^ (-1 / 2 : ℝ)) (Set.Icc (-R) R) volume := by
  have hpos : IntegrableOn (fun t : ℝ => |t| ^ (-1 / 2 : ℝ)) (Set.Icc 0 R) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Set.Ioc 0 R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp h1
    refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioc
    rw [abs_of_pos ht.1]
  have hneg : IntegrableOn (fun t : ℝ => |t| ^ (-1 / 2 : ℝ)) (Set.Icc (-R) 0) volume := by
    have hmp : MeasurePreserving (fun t : ℝ => -t) volume volume := Measure.measurePreserving_neg volume
    have hpre : (fun t : ℝ => -t) ⁻¹' Set.Icc 0 R = Set.Icc (-R) 0 := by
      ext t; simp only [Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    have hcomp := (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hpos
    rw [hpre] at hcomp
    simpa [Function.comp_def, abs_neg] using hcomp
  have hunion : Set.Icc (-R) R = Set.Icc (-R) 0 ∪ Set.Icc 0 R := by
    ext t; simp only [Set.mem_Icc, Set.mem_union]
    constructor
    · intro h; rcases le_total t 0 with ht | ht
      · exact Or.inl ⟨h.1, ht⟩
      · exact Or.inr ⟨ht, h.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  rw [hunion]
  exact hneg.union hpos

private lemma integrableOn_inv_norm_box (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun x : E2 => 1 / ‖x‖) (e2 ⁻¹' (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) volume := by
  have hg1 : IntegrableOn (fun t : ℝ => |t| ^ (-1 / 2 : ℝ)) (Set.Icc (-R) R) volume :=
    integrableOn_abs_rpow_half R hR
  have hprod : IntegrableOn (fun p : ℝ × ℝ => |p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-1 / 2 : ℝ))
      (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hg1.mul_prod hg1
  have hdom : IntegrableOn (fun x : E2 => |x 0| ^ (-1 / 2 : ℝ) * |x 1| ^ (-1 / 2 : ℝ))
      (e2 ⁻¹' (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) volume := by
    exact (e2_mp.integrableOn_comp_preimage e2.measurableEmbedding).mpr hprod
  refine hdom.mono' (measurable_const.div continuous_norm.measurable).aestronglyMeasurable ?_
  have hae0 : ∀ᵐ x : E2 ∂volume, x 0 ≠ 0 := by
    have h0 : volume ({p : ℝ × ℝ | p.1 = 0}) = 0 := by
      have hsub : {p : ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by ext p; simp
      rw [hsub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    rw [ae_iff]
    have hpre : {x : E2 | ¬ x 0 ≠ 0} = e2 ⁻¹' {p : ℝ × ℝ | p.1 = 0} := by ext x; simp [e2_apply]
    rw [hpre, e2_mp.measure_preimage_emb e2.measurableEmbedding]
    exact h0
  have hae1 : ∀ᵐ x : E2 ∂volume, x 1 ≠ 0 := by
    have h0 : volume ({p : ℝ × ℝ | p.2 = 0}) = 0 := by
      have hsub : {p : ℝ × ℝ | p.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext p; simp
      rw [hsub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    rw [ae_iff]
    have hpre : {x : E2 | ¬ x 1 ≠ 0} = e2 ⁻¹' {p : ℝ × ℝ | p.2 = 0} := by ext x; simp [e2_apply]
    rw [hpre, e2_mp.measure_preimage_emb e2.measurableEmbedding]
    exact h0
  filter_upwards [ae_restrict_of_ae (hae0.and hae1)] with x ⟨hx0, hx1⟩
  rw [Real.norm_of_nonneg (by positivity)]
  have ha0 : 0 < |x 0| := abs_pos.mpr hx0
  have ha1 : 0 < |x 1| := abs_pos.mpr hx1
  have hnorm_ge : |x 0| ^ (1 / 2 : ℝ) * |x 1| ^ (1 / 2 : ℝ) ≤ ‖x‖ := by
    have hsq : (|x 0| ^ (1 / 2 : ℝ) * |x 1| ^ (1 / 2 : ℝ)) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (|x 0| ^ _), ← Real.rpow_mul (le_of_lt ha0),
        ← Real.rpow_natCast (|x 1| ^ _), ← Real.rpow_mul (le_of_lt ha1)]
      norm_num
      rw [norm_sq_E2]
      have : 0 ≤ (|x 0| - |x 1|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (x 0), sq_abs (x 1)]
    have hnn : 0 ≤ |x 0| ^ (1 / 2 : ℝ) * |x 1| ^ (1 / 2 : ℝ) := by positivity
    nlinarith [norm_nonneg x]
  have hprod_pos : 0 < |x 0| ^ (1 / 2 : ℝ) * |x 1| ^ (1 / 2 : ℝ) := by positivity
  have hinv : 1 / ‖x‖ ≤ 1 / (|x 0| ^ (1 / 2 : ℝ) * |x 1| ^ (1 / 2 : ℝ)) :=
    one_div_le_one_div_of_le hprod_pos hnorm_ge
  refine le_trans hinv (le_of_eq ?_)
  rw [one_div, mul_inv, ← Real.rpow_neg (le_of_lt ha0), ← Real.rpow_neg (le_of_lt ha1)]
  norm_num

private noncomputable def hWeak (i j : Fin 2) (x : E2) : ℝ :=
  (if i = j then (1 : ℝ) else 0) / ‖x‖ - (x i * x j) / ‖x‖ ^ 3

private noncomputable def fEps (ε : ℝ) (x : E2) : ℝ := Real.sqrt (‖x‖ ^ 2 + ε ^ 2)

private noncomputable def d1Eps (ε : ℝ) (i : Fin 2) (x : E2) : ℝ := x i / fEps ε x

private noncomputable def hEps (ε : ℝ) (i j : Fin 2) (x : E2) : ℝ :=
  (if i = j then (1 : ℝ) else 0) / fEps ε x - (x i * x j) / (fEps ε x) ^ 3

private lemma hWeak_bound (i j : Fin 2) (x : E2) : |hWeak i j x| ≤ 2 * (1 / ‖x‖) := by
  by_cases hx : x = 0
  · subst hx; simp [hWeak]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hxi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
    have hxj : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
    unfold hWeak
    calc |(if i = j then (1 : ℝ) else 0) / ‖x‖ - x i * x j / ‖x‖ ^ 3|
        ≤ |(if i = j then (1 : ℝ) else 0) / ‖x‖| + |x i * x j / ‖x‖ ^ 3| := abs_sub _ _
      _ ≤ 1 / ‖x‖ + 1 / ‖x‖ := by
          gcongr
          · rw [abs_div, abs_of_pos hpos]; split_ifs <;> norm_num
          · rw [abs_div, abs_mul, abs_pow, abs_of_pos hpos]
            have hmul : |x i| * |x j| ≤ ‖x‖ ^ 2 := by
              rw [sq]; exact mul_le_mul hxi hxj (abs_nonneg _) (le_of_lt hpos)
            rw [div_le_div_iff₀ (pow_pos hpos 3) hpos]
            nlinarith
      _ = 2 * (1 / ‖x‖) := by ring

private lemma hEps_bound {ε : ℝ} (i j : Fin 2) {x : E2} (hx : x ≠ 0) :
    |hEps ε i j x| ≤ 2 * (1 / ‖x‖) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfge : ‖x‖ ≤ fEps ε x := by
    unfold fEps
    conv_lhs => rw [← Real.sqrt_sq (le_of_lt hpos)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hfpos : 0 < fEps ε x := lt_of_lt_of_le hpos hfge
  have hxi : |x i| ≤ fEps ε x := le_trans (PiLp.norm_apply_le x i) hfge
  have hxj : |x j| ≤ fEps ε x := le_trans (PiLp.norm_apply_le x j) hfge
  unfold hEps
  calc |(if i = j then (1 : ℝ) else 0) / fEps ε x - x i * x j / (fEps ε x) ^ 3|
      ≤ |(if i = j then (1 : ℝ) else 0) / fEps ε x| + |x i * x j / (fEps ε x) ^ 3| := abs_sub _ _
    _ ≤ 1 / fEps ε x + 1 / fEps ε x := by
        gcongr
        · rw [abs_div, abs_of_pos hfpos]
          split_ifs
          · simp
          · simp; exact le_of_lt hfpos
        · rw [abs_div, abs_mul, abs_pow, abs_of_pos hfpos]
          have hmul : |x i| * |x j| ≤ (fEps ε x) ^ 2 := by
            rw [sq]; exact mul_le_mul hxi hxj (abs_nonneg _) (le_of_lt hfpos)
          rw [div_le_div_iff₀ (pow_pos hfpos 3) hfpos]
          nlinarith
    _ ≤ 1 / ‖x‖ + 1 / ‖x‖ := by gcongr
    _ = 2 * (1 / ‖x‖) := by ring

private lemma locallyIntegrableOn_hWeak (i j : Fin 2) :
    LocallyIntegrableOn (hWeak i j) Set.univ volume := by
  rw [locallyIntegrableOn_univ]
  intro x
  let R' : ℝ := ‖x‖ + 1
  have hR' : 0 ≤ R' := by dsimp [R']; positivity
  refine ⟨e2 ⁻¹' (Set.Icc (-R') R' ×ˢ Set.Icc (-R') R'), ?_, ?_⟩
  · refine Filter.mem_of_superset (Metric.ball_mem_nhds x zero_lt_one) ?_
    intro y hy
    have hny : ‖y‖ ≤ R' := by
      have h1 : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have h2 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
      dsimp [R']; linarith
    exact ⟨abs_le.mp (le_trans (PiLp.norm_apply_le y 0) hny),
      abs_le.mp (le_trans (PiLp.norm_apply_le y 1) hny)⟩
  · have hbox := (integrableOn_inv_norm_box R' hR').const_mul 2
    refine hbox.mono' ?_ (Eventually.of_forall fun y => ?_)
    · unfold hWeak
      have hmeas_i : Measurable (fun y : E2 => y i) := (EuclideanSpace.proj i).continuous.measurable
      have hmeas_j : Measurable (fun y : E2 => y j) := (EuclideanSpace.proj j).continuous.measurable
      have hmeas_n : Measurable (fun y : E2 => ‖y‖) := continuous_norm.measurable
      exact ((measurable_const.div hmeas_n).sub ((hmeas_i.mul hmeas_j).div (hmeas_n.pow_const 3))).aestronglyMeasurable
    · simpa [Real.norm_eq_abs] using hWeak_bound i j y

private lemma hasDerivAt_fEps_line {ε : ℝ} (hε : 0 < ε) (k : Fin 2) (x : E2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fEps ε (x + s • e k)) (d1Eps ε k (x + t • e k)) t := by
  have hsq : (fun s : ℝ => ‖x + s • e k‖ ^ 2 + ε ^ 2) =
      fun s : ℝ => ((x 0 + s * (e k) 0) ^ 2 + (x 1 + s * (e k) 1) ^ 2) + ε ^ 2 := by
    ext s
    rw [norm_sq_E2]
    simp [PiLp.add_apply, PiLp.smul_apply]
  have hfpos : 0 < ‖x + t • e k‖ ^ 2 + ε ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => ((x 0 + s * (e k) 0) ^ 2 + (x 1 + s * (e k) 1) ^ 2) + ε ^ 2)
      (2 * (x + t • e k) k) t := by
    fin_cases k
    · change HasDerivAt (fun s : ℝ => ((x 0 + s * (e (0 : Fin 2)) 0) ^ 2 + (x 1 + s * (e (0 : Fin 2)) 1) ^ 2) + ε ^ 2)
          (2 * (x + t • e (0 : Fin 2)) 0) t
      have he0 : (e (0 : Fin 2)) 0 = 1 := by simp [e]
      have he1 : (e (0 : Fin 2)) 1 = 0 := by simp [e]
      have hfun : (fun s : ℝ => ((x 0 + s * (e (0 : Fin 2)) 0) ^ 2 + (x 1 + s * (e (0 : Fin 2)) 1) ^ 2) + ε ^ 2) =
          fun s : ℝ => (x 0 + s) ^ 2 + ((x 1) ^ 2 + ε ^ 2) := by
        ext s; rw [he0, he1]; ring
      rw [hfun]
      have ha : HasDerivAt (fun s : ℝ => x 0 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add (x 0)
      have hb : HasDerivAt (fun s : ℝ => (x 0 + s) ^ 2 + ((x 1) ^ 2 + ε ^ 2))
          ((2 : ℕ) * (x 0 + t) ^ (2 - 1) * 1) t :=
        (ha.pow 2).add_const _
      have hval : ((2 : ℕ) * (x 0 + t) ^ (2 - 1) * 1 : ℝ) = 2 * (x + t • e (0 : Fin 2)) 0 := by
        simp [PiLp.add_apply, PiLp.smul_apply, he0]
      rwa [hval] at hb
    · change HasDerivAt (fun s : ℝ => ((x 0 + s * (e (1 : Fin 2)) 0) ^ 2 + (x 1 + s * (e (1 : Fin 2)) 1) ^ 2) + ε ^ 2)
          (2 * (x + t • e (1 : Fin 2)) 1) t
      have he0 : (e (1 : Fin 2)) 0 = 0 := by simp [e]
      have he1 : (e (1 : Fin 2)) 1 = 1 := by simp [e]
      have hfun : (fun s : ℝ => ((x 0 + s * (e (1 : Fin 2)) 0) ^ 2 + (x 1 + s * (e (1 : Fin 2)) 1) ^ 2) + ε ^ 2) =
          fun s : ℝ => (x 1 + s) ^ 2 + ((x 0) ^ 2 + ε ^ 2) := by
        ext s; rw [he0, he1]; ring
      rw [hfun]
      have ha : HasDerivAt (fun s : ℝ => x 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add (x 1)
      have hb : HasDerivAt (fun s : ℝ => (x 1 + s) ^ 2 + ((x 0) ^ 2 + ε ^ 2))
          ((2 : ℕ) * (x 1 + t) ^ (2 - 1) * 1) t :=
        (ha.pow 2).add_const _
      have hval : ((2 : ℕ) * (x 1 + t) ^ (2 - 1) * 1 : ℝ) = 2 * (x + t • e (1 : Fin 2)) 1 := by
        simp [PiLp.add_apply, PiLp.smul_apply, he1]
      rwa [hval] at hb
  have h2 : HasDerivAt (fun s : ℝ => ‖x + s • e k‖ ^ 2 + ε ^ 2) (2 * (x + t • e k) k) t := by
    rwa [← hsq] at h1
  have h3 : HasDerivAt (fun s : ℝ => Real.sqrt (‖x + s • e k‖ ^ 2 + ε ^ 2))
      (2 * (x + t • e k) k / (2 * Real.sqrt (‖x + t • e k‖ ^ 2 + ε ^ 2))) t :=
    h2.sqrt (ne_of_gt hfpos)
  have hval : 2 * (x + t • e k) k / (2 * Real.sqrt (‖x + t • e k‖ ^ 2 + ε ^ 2)) =
      d1Eps ε k (x + t • e k) := by
    unfold d1Eps fEps
    have hne : Real.sqrt (‖x + t • e k‖ ^ 2 + ε ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hfpos)
    field_simp [hne]
  rwa [hval] at h3

private lemma hasDerivAt_d1Eps_line {ε : ℝ} (hε : 0 < ε) (i j : Fin 2) (x : E2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => d1Eps ε i (x + s • e j)) (hEps ε i j (x + t • e j)) t := by
  have hfpos : 0 < fEps ε (x + t • e j) := Real.sqrt_pos.mpr (by positivity)
  have hnum : HasDerivAt (fun s : ℝ => (x + s • e j) i) (if i = j then 1 else 0) t := by
    have heq : (fun s : ℝ => (x + s • e j) i) = fun s : ℝ => x i + s * (if i = j then 1 else 0) := by
      ext s
      by_cases hij : i = j <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply, hij, eq_comm]
    rw [heq]
    have ha : HasDerivAt (fun s : ℝ => x i + s * (if i = j then (1 : ℝ) else 0))
        (1 * (if i = j then (1 : ℝ) else 0)) t :=
      ((hasDerivAt_id t).mul_const (if i = j then (1 : ℝ) else 0)).const_add (x i)
    rwa [one_mul] at ha
  have hden : HasDerivAt (fun s : ℝ => fEps ε (x + s • e j)) (d1Eps ε j (x + t • e j)) t :=
    hasDerivAt_fEps_line hε j x t
  have hdiv : HasDerivAt (fun s : ℝ => (x + s • e j) i / fEps ε (x + s • e j))
      (((if i = j then (1 : ℝ) else 0) * fEps ε (x + t • e j) -
        (x + t • e j) i * d1Eps ε j (x + t • e j)) / (fEps ε (x + t • e j)) ^ 2) t :=
    hnum.div hden (ne_of_gt hfpos)
  have hval : ((if i = j then (1 : ℝ) else 0) * fEps ε (x + t • e j) -
      (x + t • e j) i * d1Eps ε j (x + t • e j)) / (fEps ε (x + t • e j)) ^ 2 =
      hEps ε i j (x + t • e j) := by
    unfold hEps d1Eps
    have hne : fEps ε (x + t • e j) ≠ 0 := ne_of_gt hfpos
    field_simp [hne]
  rwa [hval] at hdiv

private lemma ibp_coord (k : Fin 2) (u du v : E2 → ℝ)
    (hu : Continuous u) (hdu : Continuous du)
    (hv_diff : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v)
    (hderiv : ∀ x : E2, ∀ t : ℝ, HasDerivAt (fun s : ℝ => u (x + s • e k)) (du (x + t • e k)) t) :
    ∫ x : E2, u x * fderiv ℝ v x (e k) = -∫ x : E2, du x * v x := by
  have hv_cont : Continuous v := hv_diff.continuous
  have hdv_cont : Continuous (fun x : E2 => fderiv ℝ v x (e k)) :=
    (hv_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨R0, hR0⟩ := hv_supp.isCompact.isBounded.subset_closedBall (0 : E2)
  let R : ℝ := max R0 0 + 1
  have hRpos : 0 < R := by dsimp [R]; linarith [le_max_right R0 0]
  have hvanish : ∀ x : E2, R ≤ |x 0| ∨ R ≤ |x 1| → v x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ tsupport v := subset_tsupport v (Function.mem_support.mpr hne)
    have hnorm : ‖x‖ ≤ R0 := by simpa [Metric.mem_closedBall] using hR0 hmem
    have h0 : |x 0| ≤ R0 := le_trans (PiLp.norm_apply_le x 0) hnorm
    have h1 : |x 1| ≤ R0 := le_trans (PiLp.norm_apply_le x 1) hnorm
    have hR0le : R0 ≤ max R0 0 := le_max_left R0 0
    rcases hx with hx | hx <;> dsimp [R] at hx <;> linarith
  have hsub_dv : tsupport (fun y : E2 => fderiv ℝ v y (e k)) ⊆ tsupport v := by
    refine closure_minimal ?_ isClosed_closure
    intro y hy
    simp only [Function.mem_support] at hy
    by_contra hnot
    have h0 : v =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hf0 : fderiv ℝ v y = 0 := by
      rw [h0.fderiv_eq]; simp
    exact hy (by simp [hf0])
  have hvanish_dv : ∀ x : E2, R ≤ |x 0| ∨ R ≤ |x 1| → fderiv ℝ v x (e k) = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ tsupport v := hsub_dv (subset_tsupport _ (Function.mem_support.mpr hne))
    have hnorm : ‖x‖ ≤ R0 := by simpa [Metric.mem_closedBall] using hR0 hmem
    have h0 : |x 0| ≤ R0 := le_trans (PiLp.norm_apply_le x 0) hnorm
    have h1 : |x 1| ≤ R0 := le_trans (PiLp.norm_apply_le x 1) hnorm
    have hR0le : R0 ≤ max R0 0 := le_max_left R0 0
    rcases hx with hx | hx <;> dsimp [R] at hx <;> linarith
  have hdv_supp : HasCompactSupport (fun x : E2 => fderiv ℝ v x (e k)) :=
    HasCompactSupport.of_support_subset_isCompact hv_supp.isCompact
      ((subset_tsupport _).trans hsub_dv)
  have hint_lhs : Integrable (fun x : E2 => u x * fderiv ℝ v x (e k)) volume :=
    (hu.mul hdv_cont).integrable_of_hasCompactSupport hdv_supp.mul_left
  have hint_rhs : Integrable (fun x : E2 => du x * v x) volume :=
    (hdu.mul hv_cont).integrable_of_hasCompactSupport hv_supp.mul_left
  have hdv_line : ∀ x : E2, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => v (x + s • e k)) (fderiv ℝ v (x + t • e k) (e k)) t := by
    intro x t
    have hline : HasDerivAt (fun s : ℝ => x + s • e k) (e k) t := by
      simpa using ((hasDerivAt_id t).smul_const (e k)).const_add x
    exact (hv_diff.differentiable one_ne_zero (x + t • e k)).hasFDerivAt.comp_hasDerivAt t hline
  have h1d_zero : ∀ x : E2, x k = 0 →
      ∫ s : ℝ, u (x + s • e k) * fderiv ℝ v (x + s • e k) (e k) =
        -∫ s : ℝ, du (x + s • e k) * v (x + s • e k) := by
    intro x hxk
    have hmul := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -R) (b := R)
      (u := fun s => u (x + s • e k)) (u' := fun s => du (x + s • e k))
      (v := fun s => v (x + s • e k)) (v' := fun s => fderiv ℝ v (x + s • e k) (e k))
      (fun t _ => hderiv x t) (fun t _ => hdv_line x t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hcoord : ∀ s : ℝ, (x + s • e k) k = s := by
      intro s
      simp [PiLp.add_apply, PiLp.smul_apply, hxk, e]
    have hvan_k : ∀ s : ℝ, R ≤ |s| → v (x + s • e k) = 0 := by
      intro s hs
      apply hvanish
      fin_cases k
      · have hc : (x + s • e (0 : Fin 2)) 0 = s := hcoord s
        left; change R ≤ |(x + s • e (0 : Fin 2)) 0|; rw [hc]; exact hs
      · have hc : (x + s • e (1 : Fin 2)) 1 = s := hcoord s
        right; change R ≤ |(x + s • e (1 : Fin 2)) 1|; rw [hc]; exact hs
    have hvan_dv_k : ∀ s : ℝ, R ≤ |s| → fderiv ℝ v (x + s • e k) (e k) = 0 := by
      intro s hs
      apply hvanish_dv
      fin_cases k
      · have hc : (x + s • e (0 : Fin 2)) 0 = s := hcoord s
        left; change R ≤ |(x + s • e (0 : Fin 2)) 0|; rw [hc]; exact hs
      · have hc : (x + s • e (1 : Fin 2)) 1 = s := hcoord s
        right; change R ≤ |(x + s • e (1 : Fin 2)) 1|; rw [hc]; exact hs
    have hb1 : v (x + R • e k) = 0 := hvan_k R (by rw [abs_of_pos hRpos])
    have hb2 : v (x + (-R) • e k) = 0 := hvan_k (-R) (by rw [abs_neg, abs_of_pos hRpos])
    rw [hb1, hb2, mul_zero, mul_zero, sub_self, zero_sub] at hmul
    have hint1 : (∫ s in (-R)..R, u (x + s • e k) * fderiv ℝ v (x + s • e k) (e k)) =
        ∫ s : ℝ, u (x + s • e k) * fderiv ℝ v (x + s • e k) (e k) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro s hs
      have hge : R ≤ |s| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with hs | hs
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hvan_dv_k s hge, mul_zero]
    have hint2 : (∫ s in (-R)..R, du (x + s • e k) * v (x + s • e k)) =
        ∫ s : ℝ, du (x + s • e k) * v (x + s • e k) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro s hs
      have hge : R ≤ |s| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with hs | hs
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hvan_k s hge, mul_zero]
    rw [← hint1, ← hint2]
    exact hmul
  have hint_lhs_prod : Integrable (fun p : ℝ × ℝ =>
      u (e2.symm p) * fderiv ℝ v (e2.symm p) (e k)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hmp := e2_mp.symm e2
    exact (hmp.integrable_comp_emb e2.symm.measurableEmbedding).mpr hint_lhs
  have hint_rhs_prod : Integrable (fun p : ℝ × ℝ =>
      du (e2.symm p) * v (e2.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hmp := e2_mp.symm e2
    exact (hmp.integrable_comp_emb e2.symm.measurableEmbedding).mpr hint_rhs
  have hlhs_eq : (∫ x : E2, u x * fderiv ℝ v x (e k)) =
      ∫ p : ℝ × ℝ, u (e2.symm p) * fderiv ℝ v (e2.symm p) (e k) := by
    have hmp := e2_mp.symm e2
    exact (hmp.integral_comp' (g := fun x : E2 => u x * fderiv ℝ v x (e k))).symm
  have hrhs_eq : (∫ x : E2, du x * v x) =
      ∫ p : ℝ × ℝ, du (e2.symm p) * v (e2.symm p) := by
    have hmp := e2_mp.symm e2
    exact (hmp.integral_comp' (g := fun x : E2 => du x * v x)).symm
  rw [hlhs_eq, hrhs_eq]
  fin_cases k
  · rw [Measure.volume_eq_prod, integral_prod_symm _ hint_lhs_prod,
      integral_prod_symm _ hint_rhs_prod, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have heq_pt : ∀ s : ℝ, e2.symm (s, y) = e2.symm (0, y) + s • e (0 : Fin 2) := by
      intro s; ext i
      fin_cases i
      · change (e2.symm (s, y)) 0 = (e2.symm (0, y) + s • e (0 : Fin 2)) 0
        simp [PiLp.add_apply, PiLp.smul_apply, e, e2_symm_apply_zero]
      · change (e2.symm (s, y)) 1 = (e2.symm (0, y) + s • e (0 : Fin 2)) 1
        simp [PiLp.add_apply, PiLp.smul_apply, e, e2_symm_apply_one]
    have hL : (fun s : ℝ => u (e2.symm (s, y)) * fderiv ℝ v (e2.symm (s, y)) (e (0 : Fin 2))) =
        fun s : ℝ => u (e2.symm (0, y) + s • e (0 : Fin 2)) *
          fderiv ℝ v (e2.symm (0, y) + s • e (0 : Fin 2)) (e (0 : Fin 2)) :=
      funext fun s => by rw [heq_pt s]
    have hR : (fun s : ℝ => du (e2.symm (s, y)) * v (e2.symm (s, y))) =
        fun s : ℝ => du (e2.symm (0, y) + s • e (0 : Fin 2)) *
          v (e2.symm (0, y) + s • e (0 : Fin 2)) :=
      funext fun s => by rw [heq_pt s]
    change (∫ s : ℝ, u (e2.symm (s, y)) * fderiv ℝ v (e2.symm (s, y)) (e (0 : Fin 2))) =
      -∫ s : ℝ, du (e2.symm (s, y)) * v (e2.symm (s, y))
    rw [hL, hR]
    exact h1d_zero (e2.symm (0, y)) (e2_symm_apply_zero (0, y))
  · rw [Measure.volume_eq_prod, integral_prod _ hint_lhs_prod,
      integral_prod _ hint_rhs_prod, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have heq_pt : ∀ s : ℝ, e2.symm (x, s) = e2.symm (x, 0) + s • e (1 : Fin 2) := by
      intro s; ext i
      fin_cases i
      · change (e2.symm (x, s)) 0 = (e2.symm (x, 0) + s • e (1 : Fin 2)) 0
        simp [PiLp.add_apply, PiLp.smul_apply, e, e2_symm_apply_zero]
      · change (e2.symm (x, s)) 1 = (e2.symm (x, 0) + s • e (1 : Fin 2)) 1
        simp [PiLp.add_apply, PiLp.smul_apply, e, e2_symm_apply_one]
    have hL : (fun s : ℝ => u (e2.symm (x, s)) * fderiv ℝ v (e2.symm (x, s)) (e (1 : Fin 2))) =
        fun s : ℝ => u (e2.symm (x, 0) + s • e (1 : Fin 2)) *
          fderiv ℝ v (e2.symm (x, 0) + s • e (1 : Fin 2)) (e (1 : Fin 2)) :=
      funext fun s => by rw [heq_pt s]
    have hR : (fun s : ℝ => du (e2.symm (x, s)) * v (e2.symm (x, s))) =
        fun s : ℝ => du (e2.symm (x, 0) + s • e (1 : Fin 2)) *
          v (e2.symm (x, 0) + s • e (1 : Fin 2)) :=
      funext fun s => by rw [heq_pt s]
    change (∫ s : ℝ, u (e2.symm (x, s)) * fderiv ℝ v (e2.symm (x, s)) (e (1 : Fin 2))) =
      -∫ s : ℝ, du (e2.symm (x, s)) * v (e2.symm (x, s))
    rw [hL, hR]
    exact h1d_zero (e2.symm (x, 0)) (e2_symm_apply_one (x, 0))

private lemma weak_deriv_norm (i j : Fin 2) (φ : E2 → ℝ)
    (hφ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x in Set.univ, ‖x‖ * d2 φ i j x = ∫ x in Set.univ, hWeak i j x * φ x := by
  simp only [Measure.restrict_univ]
  have hφ1 : ContDiff ℝ 1 φ := hφ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hd1φ_smooth : ContDiff ℝ 1 (fun x : E2 => fderiv ℝ φ x (e i)) := by
    have h2 : ContDiff ℝ 2 φ := hφ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
    exact (h2.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hd1φ_sub : tsupport (fun x : E2 => fderiv ℝ φ x (e i)) ⊆ tsupport φ := by
    refine closure_minimal ?_ isClosed_closure
    intro y hy
    simp only [Function.mem_support] at hy
    by_contra hnot
    have h0 : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hf0 : fderiv ℝ φ y = 0 := by rw [h0.fderiv_eq]; simp
    exact hy (by simp [hf0])
  have hd1φ_supp : HasCompactSupport (fun x : E2 => fderiv ℝ φ x (e i)) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact
      ((subset_tsupport _).trans hd1φ_sub)
  have hibp_eps : ∀ ε : ℝ, 0 < ε →
      ∫ x : E2, fEps ε x * d2 φ i j x = ∫ x : E2, hEps ε i j x * φ x := by
    intro ε hε
    have hf_cont : Continuous (fEps ε) := by unfold fEps; fun_prop
    have hd1_cont : Continuous (d1Eps ε j) := by
      unfold d1Eps fEps
      refine (EuclideanSpace.proj j).continuous.div (by fun_prop) fun x => ?_
      exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hh_cont : Continuous (hEps ε j i) := by
      unfold hEps fEps
      have hne : ∀ x : E2, Real.sqrt (‖x‖ ^ 2 + ε ^ 2) ≠ 0 :=
        fun x => ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      exact (continuous_const.div (by fun_prop) hne).sub
        (((EuclideanSpace.proj j).continuous.mul (EuclideanSpace.proj i).continuous).div
          (by fun_prop) (fun x => pow_ne_zero 3 (hne x)))
    have h1 := ibp_coord j (fEps ε) (d1Eps ε j) (fun x => fderiv ℝ φ x (e i))
      hf_cont hd1_cont hd1φ_smooth hd1φ_supp (fun x t => hasDerivAt_fEps_line hε j x t)
    have h2 := ibp_coord i (d1Eps ε j) (hEps ε j i) φ
      hd1_cont hh_cont hφ1 hφ_supp (fun x t => hasDerivAt_d1Eps_line hε j i x t)
    have hsymm : ∀ x : E2, hEps ε j i x = hEps ε i j x := by
      intro x; unfold hEps; by_cases hij : i = j <;> simp [hij, eq_comm, mul_comm]
    change ∫ x : E2, fEps ε x * fderiv ℝ (fun y => fderiv ℝ φ y (e i)) x (e j) = _
    rw [h1, h2, neg_neg]
    simp_rw [hsymm]
  -- Dominated convergence as ε_n = 1 / (n + 1) → 0
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hεle1 : ∀ n, ε n ≤ 1 := fun n => by
    dsimp [ε]; rw [div_le_one (by positivity)]; linarith
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨R0, hR0⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : E2)
  let R : ℝ := max R0 0 + 1
  have hRnn : 0 ≤ R := by dsimp [R]; linarith [le_max_right R0 0]
  let B : Set E2 := e2 ⁻¹' (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
  have hBmeas : MeasurableSet B := (measurableSet_Icc.prod measurableSet_Icc).preimage e2.measurable
  have hsupp_sub : tsupport φ ⊆ B := by
    intro x hx
    have hnorm : ‖x‖ ≤ R0 := by simpa [Metric.mem_closedBall] using hR0 hx
    have hR0le : R0 ≤ R := by dsimp [R]; linarith [le_max_left R0 0]
    exact ⟨abs_le.mp (le_trans (PiLp.norm_apply_le x 0) (le_trans hnorm hR0le)),
      abs_le.mp (le_trans (PiLp.norm_apply_le x 1) (le_trans hnorm hR0le))⟩
  have hd2_cont : Continuous (fun x : E2 => d2 φ i j x) :=
    (hd1φ_smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd2_supp : tsupport (fun x : E2 => d2 φ i j x) ⊆ tsupport φ := by
    have hsub1 : tsupport (fun x : E2 => d2 φ i j x) ⊆ tsupport (fun x : E2 => fderiv ℝ φ x (e i)) := by
      refine closure_minimal ?_ isClosed_closure
      intro y hy
      simp only [Function.mem_support] at hy
      by_contra hnot
      have h0 : (fun x : E2 => fderiv ℝ φ x (e i)) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hf0 : fderiv ℝ (fun x : E2 => fderiv ℝ φ x (e i)) y = 0 := by rw [h0.fderiv_eq]; simp
      exact hy (by simp [d2, hf0])
    have hsub2 : tsupport (fun x : E2 => fderiv ℝ φ x (e i)) ⊆ tsupport φ := by
      refine closure_minimal ?_ isClosed_closure
      intro y hy
      simp only [Function.mem_support] at hy
      by_contra hnot
      have h0 : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hf0 : fderiv ℝ φ y = 0 := by rw [h0.fderiv_eq]; simp
      exact hy (by simp [hf0])
    exact hsub1.trans hsub2
  obtain ⟨M1, hM1⟩ := hφ_supp.exists_bound_of_continuous hφ1.continuous
  have hd2_csupp : HasCompactSupport (fun x : E2 => d2 φ i j x) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact
      ((subset_tsupport _).trans hd2_supp)
  obtain ⟨M2, hM2⟩ := hd2_csupp.exists_bound_of_continuous hd2_cont
  let M : ℝ := max (max M1 M2) 0
  have hMnn : 0 ≤ M := le_max_right _ _
  have hφM : ∀ x, |φ x| ≤ M := fun x =>
    le_trans (by simpa [Real.norm_eq_abs] using hM1 x) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hd2M : ∀ x, |d2 φ i j x| ≤ M := fun x =>
    le_trans (by simpa [Real.norm_eq_abs] using hM2 x) (le_trans (le_max_right _ _) (le_max_left _ _))
  have htend_lhs : Tendsto (fun n => ∫ x : E2, fEps (ε n) x * d2 φ i j x) atTop
      (𝓝 (∫ x : E2, ‖x‖ * d2 φ i j x)) := by
    let bound : E2 → ℝ := B.indicator (fun _ => (Real.sqrt (2 * R ^ 2 + 1)) * M)
    have hbound_int : Integrable bound volume := by
      rw [integrable_indicator_iff hBmeas]
      refine integrableOn_const ?_
      rw [e2_mp.measure_preimage_emb e2.measurableEmbedding,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro n
      have hc : Continuous (fun x : E2 => fEps (ε n) x * d2 φ i j x) :=
        (by unfold fEps; fun_prop : Continuous (fEps (ε n))).mul hd2_cont
      exact hc.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ B
      · dsimp only [bound]
        rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        have h0 : |x 0| ≤ R := abs_le.mpr hx.1
        have h1 : |x 1| ≤ R := abs_le.mpr hx.2
        have hsq : ‖x‖ ^ 2 ≤ 2 * R ^ 2 := by
          rw [norm_sq_E2, ← sq_abs (x 0), ← sq_abs (x 1)]
          nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
        have hf_le : |fEps (ε n) x| ≤ Real.sqrt (2 * R ^ 2 + 1) := by
          unfold fEps
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          apply Real.sqrt_le_sqrt
          have he1 : (ε n) ^ 2 ≤ 1 := by nlinarith [hεpos n, hεle1 n]
          linarith
        exact mul_le_mul hf_le (hd2M x) (abs_nonneg _) (Real.sqrt_nonneg _)
      · have hd20 : d2 φ i j x = 0 := by
          by_contra hne
          exact hx (hsupp_sub (hd2_supp (subset_tsupport _ (Function.mem_support.mpr hne))))
        dsimp only [bound]
        rw [Set.indicator_of_notMem hx, hd20, mul_zero, norm_zero]
    · refine Eventually.of_forall fun x => ?_
      have hsq_tend : Tendsto (fun n => ‖x‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖x‖ ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (hε0.pow 2)
      have hsqrt_tend : Tendsto (fun n => fEps (ε n) x) atTop (𝓝 ‖x‖) := by
        have h1 := (Real.continuous_sqrt.tendsto _).comp hsq_tend
        simpa only [Function.comp_def, fEps, sq, mul_zero, add_zero, Real.sqrt_mul_self (norm_nonneg x)] using h1
      exact hsqrt_tend.mul tendsto_const_nhds
  have htend_rhs : Tendsto (fun n => ∫ x : E2, hEps (ε n) i j x * φ x) atTop
      (𝓝 (∫ x : E2, hWeak i j x * φ x)) := by
    let bound : E2 → ℝ := B.indicator (fun x => (2 * M) * (1 / ‖x‖))
    have hbound_int : Integrable bound volume := by
      rw [integrable_indicator_iff hBmeas]
      exact (integrableOn_inv_norm_box R hRnn).const_mul (2 * M)
    have hae_ne0 : ∀ᵐ x : E2 ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simp
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro n
      have hne : ∀ x : E2, Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2) ≠ 0 :=
        fun x => ne_of_gt (Real.sqrt_pos.mpr (by positivity [hεpos n]))
      have hc : Continuous (fun x : E2 => hEps (ε n) i j x * φ x) := by
        refine Continuous.mul ?_ hφ1.continuous
        unfold hEps fEps
        exact (continuous_const.div (by fun_prop) hne).sub
          (((EuclideanSpace.proj i).continuous.mul (EuclideanSpace.proj j).continuous).div
            (by fun_prop) (fun x => pow_ne_zero 3 (hne x)))
      exact hc.aestronglyMeasurable
    · intro n
      filter_upwards [hae_ne0] with x hx0
      by_cases hx : x ∈ B
      · dsimp only [bound]
        rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        have h1 := hEps_bound (ε := ε n) i j hx0
        have h2 := hφM x
        have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        linarith
      · have hφ0 : φ x = 0 := by
          by_contra hne
          exact hx (hsupp_sub (subset_tsupport _ (Function.mem_support.mpr hne)))
        dsimp only [bound]
        rw [Set.indicator_of_notMem hx, hφ0, mul_zero, norm_zero]
    · filter_upwards [hae_ne0] with x hx0
      have hnpos : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      have hsq_tend : Tendsto (fun n => ‖x‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖x‖ ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (hε0.pow 2)
      have hsqrt_tend : Tendsto (fun n => fEps (ε n) x) atTop (𝓝 ‖x‖) := by
        have h1 := (Real.continuous_sqrt.tendsto _).comp hsq_tend
        simpa only [Function.comp_def, fEps, sq, mul_zero, add_zero, Real.sqrt_mul_self (norm_nonneg x)] using h1
      have hh_tend : Tendsto (fun n => hEps (ε n) i j x) atTop (𝓝 (hWeak i j x)) := by
        unfold hEps hWeak
        exact (tendsto_const_nhds.div hsqrt_tend hnpos).sub
          (tendsto_const_nhds.div (hsqrt_tend.pow 3) (pow_ne_zero 3 hnpos))
      exact hh_tend.mul tendsto_const_nhds
  have heq_seq : (fun n => ∫ x : E2, fEps (ε n) x * d2 φ i j x) =
      (fun n => ∫ x : E2, hEps (ε n) i j x * φ x) :=
    funext fun n => hibp_eps (ε n) (hεpos n)
  rw [heq_seq] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

end OMA.S_mo_165744

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165744.main) := by
  intro hmain
  have hc : ContDiffOn ℝ 1 (fun x : OMA.S_mo_165744.E2 => ‖x‖) Set.univ :=
    hmain 2 Set.univ (fun x => ‖x‖) isOpen_univ convex_univ convexOn_univ_norm
      (fun i j => ⟨OMA.S_mo_165744.hWeak i j, OMA.S_mo_165744.locallyIntegrableOn_hWeak i j,
        fun φ hsmooth hsupp _ => OMA.S_mo_165744.weak_deriv_norm i j φ hsmooth hsupp⟩)
  have hdiff : DifferentiableAt ℝ (fun x : OMA.S_mo_165744.E2 => ‖x‖) 0 :=
    (hc.differentiableOn one_ne_zero 0 trivial).differentiableAt Filter.univ_mem
  have hline : DifferentiableAt ℝ (fun t : ℝ => t • OMA.S_mo_165744.e (n := 2) 0) 0 :=
    (differentiableAt_id).smul_const _
  have hcomp : DifferentiableAt ℝ (fun t : ℝ => ‖t • OMA.S_mo_165744.e (n := 2) 0‖) 0 := by
    have h := DifferentiableAt.comp (g := fun x : OMA.S_mo_165744.E2 => ‖x‖)
      (f := fun t : ℝ => t • OMA.S_mo_165744.e (n := 2) 0) 0 (by simpa using hdiff) hline
    exact h
  have habs : (fun t : ℝ => ‖t • OMA.S_mo_165744.e (n := 2) 0‖) = abs := by
    ext t
    rw [norm_smul, Real.norm_eq_abs]
    have he1 : ‖OMA.S_mo_165744.e (n := 2) 0‖ = 1 := by
      simp [OMA.S_mo_165744.e]
    rw [he1, mul_one]
  rw [habs] at hcomp
  exact not_differentiableAt_abs_zero hcomp

