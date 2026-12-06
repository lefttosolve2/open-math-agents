import OMAStatements.S_mo_83168

namespace OMA.S_mo_83168.Disp
open MeasureTheory Real

lemma memH (y : EuclideanSpace ℝ (Fin 3)) : y ∈ H 3 ↔ y 0 + y 1 + y 2 = 0 := by
  simp [H, sumFun, Fin.sum_univ_three]

noncomputable def Tfun (x : H 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(√6/2) * ((x : EuclideanSpace ℝ (Fin 3)) 1 + (x : EuclideanSpace ℝ (Fin 3)) 2),
    ((x : EuclideanSpace ℝ (Fin 3)) 1 - (x : EuclideanSpace ℝ (Fin 3)) 2) / √2]

noncomputable def Tinv (w : EuclideanSpace ℝ (Fin 2)) : H 3 :=
  ⟨WithLp.toLp 2 ![2 * w 0 / √6, -(w 0) / √6 + w 1 / √2, -(w 0) / √6 - w 1 / √2], by
    rw [memH]; simp; ring⟩

lemma q6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
lemma q2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
lemma s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma s6pos : 0 < √6 := by positivity
lemma s2pos : 0 < √2 := by positivity

lemma h0 (x : H 3) : (x : EuclideanSpace ℝ (Fin 3)) 0 = -((x : EuclideanSpace ℝ (Fin 3)) 1 + (x : EuclideanSpace ℝ (Fin 3)) 2) := by
  have := (memH _).1 x.2; linarith

noncomputable def T : H 3 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := Tfun
  invFun := Tinv
  map_add' x y := by
    ext i; fin_cases i <;> simp [Tfun] <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp [Tfun] <;> ring
  left_inv x := by
    apply Subtype.ext
    ext i; fin_cases i <;> simp [Tfun, Tinv]
    · rw [h0 x]; field_simp
    all_goals (field_simp; rw [q2]; ring)
  right_inv w := by
    ext i; fin_cases i <;> simp [Tfun, Tinv]
    · field_simp; ring
    · field_simp; rw [q2]; ring
  norm_map' x := by
    show ‖Tfun x‖ = ‖(x : EuclideanSpace ℝ (Fin 3))‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Tfun, Fin.sum_univ_two, Fin.sum_univ_three]
    rw [h0 x]
    field_simp
    rw [q2, q6]; ring


noncomputable def Φ (x : H 3) : ℝ × ℝ := ((T x) 0, (T x) 1)

lemma Φ_mp : MeasurePreserving Φ := by
  have := (volume_preserving_finTwoArrow ℝ).comp
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).comp T.measurePreserving)
  have e : Φ = (⇑MeasurableEquiv.finTwoArrow ∘ ⇑(MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ∘ ⇑T) := rfl
  rw [e]; exact this

lemma lint_r : ∫⁻ r in Set.Ioo (0:ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1/2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    simp
  · exact (continuous_id.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hr.1.le

lemma vol_polar (S : Set (ℝ × ℝ)) (A : Set ℝ) (hA : MeasurableSet A)
    (hAsub : A ⊆ Set.Ioo (-π) π) (hS : MeasurableSet S)
    (h : ∀ r φ : ℝ, 0 < r → -π < φ → φ < π → ((r * cos φ, r * sin φ) ∈ S ↔ r < 1 ∧ φ ∈ A)) :
    volume S = ENNReal.ofReal (1/2) * volume A := by
  have hm : MeasurableSet (Set.Ioo (0:ℝ) 1 ×ˢ A) := measurableSet_Ioo.prod hA
  have hsub : Set.Ioo (0:ℝ) 1 ×ˢ A ⊆ polarCoord.target := by
    intro p hp
    exact ⟨hp.1.1, hAsub hp.2⟩
  calc volume S = ∫⁻ p, S.indicator 1 p := (lintegral_indicator_one hS).symm
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • S.indicator 1 (polarCoord.symm p) :=
        (lintegral_comp_polarCoord_symm _).symm
    _ = ∫⁻ p in polarCoord.target, (Set.Ioo (0:ℝ) 1 ×ˢ A).indicator (fun p => ENNReal.ofReal p.1) p := by
        apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
        intro p hp
        obtain ⟨hr, hφ⟩ := hp
        have key := h p.1 p.2 hr hφ.1 hφ.2
        by_cases hc : p.1 < 1 ∧ p.2 ∈ A
        · have h1 : (p.1 * cos p.2, p.1 * sin p.2) ∈ S := key.2 hc
          have h2 : p ∈ Set.Ioo (0:ℝ) 1 ×ˢ A := ⟨⟨hr, hc.1⟩, hc.2⟩
          simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : (p.1 * cos p.2, p.1 * sin p.2) ∉ S := fun hh => hc (key.1 hh)
          have h2 : p ∉ Set.Ioo (0:ℝ) 1 ×ˢ A := fun hh => hc ⟨hh.1.2, hh.2⟩
          simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    _ = ∫⁻ p in Set.Ioo (0:ℝ) 1 ×ˢ A, ENNReal.ofReal p.1 := by
        rw [lintegral_indicator hm, Measure.restrict_restrict hm, Set.inter_eq_left.2 hsub]
    _ = ∫⁻ p in Set.Ioo (0:ℝ) 1 ×ˢ A, ENNReal.ofReal p.1 * (fun _ : ℝ => (1 : ENNReal)) p.2 := by
        simp
    _ = ENNReal.ofReal (1/2) * volume A := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        have := lintegral_prod_mul (μ := volume.restrict (Set.Ioo (0:ℝ) 1)) (ν := volume.restrict A)
          (f := fun r => ENNReal.ofReal r) (g := fun _ => (1:ENNReal))
          (measurable_id.ennreal_ofReal).aemeasurable aemeasurable_const
        rw [this, lint_r]
        simp

noncomputable def Pz (z : Fin 3 → ℤ) : H 3 :=
  ⟨WithLp.toLp 2 (fun i => (z i : ℝ) - (∑ j, (z j : ℝ)) / ((3 : ℕ) : ℝ)), by
    rw [memH]; simp [Fin.sum_univ_three]; ring⟩

lemma Pz_mem (z : Fin 3 → ℤ) : Pz z ∈ Lam 3 := ⟨z, rfl⟩

lemma mem_half1 (x : H 3) : x ∈ halfSpace 3 (fun _ => Pz ![1, 0, 0]) true ↔
    0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 1 - (x : EuclideanSpace ℝ (Fin 3)) 2 := by
  have := h0 x
  simp [halfSpace, detMat, Matrix.det_fin_three, Pz, Fin.sum_univ_three]
  constructor <;> intro h <;> nlinarith

lemma mem_half2 (x : H 3) : x ∈ halfSpace 3 (fun _ => Pz ![3, 1, 0]) false ↔
    0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 2 - 4 * (x : EuclideanSpace ℝ (Fin 3)) 1 := by
  have := h0 x
  simp [halfSpace, detMat, Matrix.det_fin_three, Pz, Fin.sum_univ_three]
  constructor <;> intro h <;> nlinarith

lemma Φ_apply (x : H 3) : Φ x = (-(√6/2) * ((x : EuclideanSpace ℝ (Fin 3)) 1 + (x : EuclideanSpace ℝ (Fin 3)) 2),
    ((x : EuclideanSpace ℝ (Fin 3)) 1 - (x : EuclideanSpace ℝ (Fin 3)) 2) / √2) := rfl

lemma normΦ (x : H 3) : ‖x‖ < 1 ↔ (Φ x).1 ^ 2 + (Φ x).2 ^ 2 < 1 := by
  rw [← T.norm_map x]
  have h := EuclideanSpace.norm_sq_eq (T x)
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at h
  have e : (Φ x).1 ^ 2 + (Φ x).2 ^ 2 = ‖T x‖ ^ 2 := by rw [h]; rfl
  rw [e]
  have := norm_nonneg (T x)
  constructor
  · intro h1; nlinarith
  · intro h1; by_contra h2; push Not at h2; nlinarith

noncomputable def t : ℝ := √3 / 5
noncomputable def θ : ℝ := arctan t

lemma q3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma ident (a b : ℝ) : t * (-(√6/2) * (a + b)) - (a - b) / √2 = (√2 / 5) * (b - 4 * a) := by
  have h6 : √6 = √2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [h6, t]
  field_simp
  ring_nf
  rw [q2, q3]
  ring_nf

def Ssec : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < 1 ∧ 0 ≤ q.2 ∧ 0 ≤ t * q.1 - q.2}
def Sball : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < 1}

noncomputable def Ccone : Set (H 3) :=
  halfSpace 3 (fun _ => Pz ![1, 0, 0]) true ∩ halfSpace 3 (fun _ => Pz ![3, 1, 0]) false

lemma Ccone_isCone : IsIntPolyCone 3 Ccone :=
  IsIntPolyCone.inter (IsIntPolyCone.half _ (fun _ => Pz_mem _) _)
    (IsIntPolyCone.half _ (fun _ => Pz_mem _) _)

lemma pre_sec : Ccone ∩ Metric.ball (0 : H 3) 1 = Φ ⁻¹' Ssec := by
  ext x
  simp only [Ccone, Set.mem_inter_iff, mem_half1, mem_half2, Metric.mem_ball, dist_zero_right,
    Set.mem_preimage]
  rw [normΦ]
  simp only [Ssec, Set.mem_ofPred_eq]
  rw [Φ_apply]
  dsimp only
  rw [ident]
  have := s2pos
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h3, by positivity, by positivity⟩
  · rintro ⟨h3, h1, h2⟩
    refine ⟨⟨?_, ?_⟩, h3⟩
    · by_contra hc; push Not at hc
      have : ((x : EuclideanSpace ℝ (Fin 3)) 1 - (x : EuclideanSpace ℝ (Fin 3)) 2) / √2 < 0 :=
        div_neg_of_neg_of_pos (by linarith) s2pos
      linarith
    · by_contra hc; push Not at hc
      have : √2 / 5 * ((x : EuclideanSpace ℝ (Fin 3)) 2 - 4 * (x : EuclideanSpace ℝ (Fin 3)) 1) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      linarith

lemma pre_ball : Metric.ball (0 : H 3) 1 = Φ ⁻¹' Sball := by
  ext x
  simp only [Metric.mem_ball, dist_zero_right, Set.mem_preimage, Sball, Set.mem_ofPred_eq]
  exact normΦ x

lemma tpos : 0 < t := by unfold t; positivity
lemma θpos : 0 < θ := Real.arctan_pos.2 tpos
lemma θlt : θ < π / 2 := Real.arctan_lt_pi_div_two _
lemma cosθpos : 0 < cos θ := by unfold θ; rw [Real.cos_arctan]; positivity
lemma sinθ : sin θ = t * cos θ := by
  unfold θ; rw [Real.sin_arctan, Real.cos_arctan]; ring

lemma cos2θ : cos (2 * θ) = 11 / 14 := by
  rw [Real.cos_two_mul]
  unfold θ
  rw [Real.cos_arctan, div_pow, Real.sq_sqrt (by positivity)]
  unfold t
  rw [div_pow, q3]
  norm_num

lemma rsq (r φ : ℝ) : (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2 := by
  have := Real.sin_sq_add_cos_sq φ
  linear_combination r ^ 2 * this

lemma polar_sec (r φ : ℝ) (hr : 0 < r) (h1 : -π < φ) (h2 : φ < π) :
    ((r * cos φ, r * sin φ) ∈ Ssec ↔ r < 1 ∧ φ ∈ Set.Icc 0 θ) := by
  simp only [Ssec, Set.mem_ofPred_eq, Set.mem_Icc]
  rw [rsq]
  have key : t * (r * cos φ) - r * sin φ = r * sin (θ - φ) / cos θ := by
    rw [Real.sin_sub, sinθ]
    field_simp [cosθpos.ne']
  rw [key]
  have hc := cosθpos
  have hθ := θpos
  have hθ' := θlt
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨ha, hb, hd⟩
    refine ⟨by nlinarith, ?_, ?_⟩
    · by_contra hn; push Not at hn
      have := Real.sin_neg_of_neg_of_neg_pi_lt hn h1
      nlinarith
    · by_contra hn; push Not at hn
      have := Real.sin_neg_of_neg_of_neg_pi_lt (show θ - φ < 0 by linarith) (by linarith)
      have : r * sin (θ - φ) / cos θ < 0 := div_neg_of_neg_of_pos (by nlinarith) hc
      linarith
  · rintro ⟨ha, hb, hd⟩
    refine ⟨by nlinarith, ?_, ?_⟩
    · have := Real.sin_nonneg_of_nonneg_of_le_pi hb h2.le
      positivity
    · have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ - φ by linarith) (by linarith)
      positivity

lemma polar_ball (r φ : ℝ) (hr : 0 < r) (h1 : -π < φ) (h2 : φ < π) :
    ((r * cos φ, r * sin φ) ∈ Sball ↔ r < 1 ∧ φ ∈ Set.Ioo (-π) π) := by
  simp only [Sball, Set.mem_ofPred_eq, Set.mem_Ioo]
  rw [rsq]
  constructor
  · intro h; exact ⟨by nlinarith, h1, h2⟩
  · rintro ⟨h, -⟩; nlinarith

lemma measSsec : MeasurableSet Ssec := by
  have e : Ssec = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1} ∩ ({q : ℝ × ℝ | 0 ≤ q.2} ∩
      {q : ℝ × ℝ | 0 ≤ t * q.1 - q.2}) := rfl
  rw [e]
  refine (measurableSet_lt (by fun_prop) measurable_const).inter
    ((measurableSet_le measurable_const (by fun_prop)).inter
      (measurableSet_le measurable_const (by fun_prop)))

lemma measSball : MeasurableSet Sball :=
  measurableSet_lt (f := fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (by fun_prop) measurable_const

lemma vol_sec : volume (Ccone ∩ Metric.ball (0 : H 3) 1) = ENNReal.ofReal (1/2) * ENNReal.ofReal θ := by
  rw [pre_sec, Φ_mp.measure_preimage measSsec.nullMeasurableSet,
    vol_polar Ssec (Set.Icc 0 θ) measurableSet_Icc ?_ measSsec polar_sec]
  · rw [Real.volume_Icc]; simp
  · intro φ hφ
    have := θlt; have := Real.pi_pos
    exact ⟨by linarith [hφ.1], by linarith [hφ.2]⟩

lemma vol_ball : volume (Metric.ball (0 : H 3) 1) = ENNReal.ofReal (1/2) * ENNReal.ofReal (2 * π) := by
  rw [pre_ball, Φ_mp.measure_preimage measSball.nullMeasurableSet,
    vol_polar Sball (Set.Ioo (-π) π) measurableSet_Ioo subset_rfl measSball polar_ball]
  rw [Real.volume_Ioo]; congr 2; ring

lemma solid : solidAngle 3 Ccone = θ / (2 * π) := by
  unfold solidAngle
  rw [vol_sec, vol_ball, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal θpos.le, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

end OMA.S_mo_83168.Disp

open OMA.S_mo_83168 OMA.S_mo_83168.Disp in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83168.main) := by
  intro hmain
  obtain ⟨q, hq⟩ := hmain 3 (by norm_num) Ccone Ccone_isCone
  rw [solid] at hq
  have hθq : 2 * θ = ((4 * q : ℚ) : ℝ) * Real.pi := by
    have := Real.pi_pos
    field_simp at hq
    push_cast
    linarith
  have := niven ⟨4 * q, hθq⟩ ⟨11 / 14, by rw [cos2θ]; norm_num⟩
  rw [cos2θ] at this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  norm_num at this
