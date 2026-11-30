import OMAStatements.S_mo_344619

namespace SparseSubgaussian

open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_344619
open scoped ENNReal RealInnerProductSpace

lemma inner_real_mul (x y : ℝ) : ⟪x, y⟫ = x * y := by
  simp [mul_comm]

noncomputable def law (e : ℝ) : Measure ℝ :=
  ENNReal.ofReal (e / 2) • Measure.dirac 1 +
    ENNReal.ofReal (e / 2) • Measure.dirac (-1) +
      ENNReal.ofReal (1 - e) • Measure.dirac 0

lemma law_prob {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) :
    IsProbabilityMeasure (law e) := by
  constructor
  simp only [law, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by linarith)]
  norm_num

lemma integrable_law (e : ℝ) (f : ℝ → ℝ) : Integrable f (law e) := by
  have h (x : ℝ) (a : ℝ) : Integrable f (ENNReal.ofReal a • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  exact ((h _ _).add_measure (h _ _)).add_measure (h _ _)

lemma integral_law {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (f : ℝ → ℝ) :
    (∫ x, f x ∂(law e)) = (e / 2) * f 1 + (e / 2) * f (-1) + (1 - e) * f 0 := by
  have h (x : ℝ) (a : ℝ) : Integrable f (ENNReal.ofReal a • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [law, integral_add_measure ((h _ _).add_measure (h _ _)) (h _ _),
    integral_add_measure (h _ _) (h _ _)]
  simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity : 0 ≤ e / 2),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - e)]

lemma law_center {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) :
    (∫ x : ℝ, x ∂(law e)) = 0 := by
  rw [integral_law he he']
  ring

lemma law_mgf {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) : MGFBound (law e) id := by
  let _ := law_prob he he'
  have hs : ∀ᵐ x : ℝ ∂(law e), x ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    norm_num [law, Measure.dirac_apply]
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (X := id) measurable_id.aemeasurable hs (law_center he he')
  intro lam z
  refine ⟨integrable_law _ _, ?_⟩
  have hi (x : ℝ) : lam * ⟪id x, z⟫ = (lam * z) * x := by
    simp only [id_eq, inner_real_mul]
    ring
  simp_rw [hi]
  calc
    _ = mgf id (law e) (lam * z) := rfl
    _ ≤ _ := by
      convert h.mgf_le (lam * z) using 1
      congr 1
      norm_num [Real.norm_eq_abs, sq_abs]
      ring

lemma dualBall_real : dualBall (normSeminorm ℝ ℝ) = {t : ℝ | |t| ≤ 1} := by
  ext t
  constructor
  · intro ht
    simpa [inner_real_mul] using ht 1 (by norm_num)
  · intro ht x hx
    change |t| ≤ 1 at ht
    change ‖x‖ ≤ 1 at hx
    simp only [inner_real_mul, abs_mul]
    exact mul_le_one₀ (by simpa [Real.norm_eq_abs] using hx) (abs_nonneg _) ht

lemma sup_mul_unit (c : ℝ) :
    sSup ((fun t : ℝ => c * t) '' {t : ℝ | |t| ≤ 1}) = |c| := by
  have hu : ∀ z ∈ ((fun t : ℝ => c * t) '' {t : ℝ | |t| ≤ 1}), z ≤ |c| := by
    rintro z ⟨t, ht, rfl⟩
    change |t| ≤ 1 at ht
    calc
      c * t ≤ |c * t| := le_abs_self _
      _ = |c| * |t| := abs_mul _ _
      _ ≤ |c| := mul_le_of_le_one_right (abs_nonneg _) ht
  have ha : |c| ∈ ((fun t : ℝ => c * t) '' {t : ℝ | |t| ≤ 1}) := by
    by_cases hc : 0 ≤ c
    · exact ⟨1, by norm_num, by simp [abs_of_nonneg hc]⟩
    · exact ⟨-1, by norm_num, by simp [abs_of_neg (lt_of_not_ge hc)]⟩
  exact le_antisymm (csSup_le ⟨_, ha⟩ hu) (le_csSup ⟨_, hu⟩ ha)

lemma support_real (x : ℝ) :
    supportValue (dualBall (normSeminorm ℝ ℝ)) x = |x| := by
  simpa [supportValue, dualBall_real, inner_real_mul, mul_comm] using sup_mul_unit x

noncomputable def root (e : ℝ) : ℝ →L[ℝ] ℝ := Real.sqrt e • ContinuousLinearMap.id ℝ ℝ

lemma root_apply (e x : ℝ) : root e x = Real.sqrt e * x := rfl

lemma root_pos (e : ℝ) : (root e).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).mpr ⟨?_, ?_⟩
  · intro x y
    change ⟪root e x, y⟫ = ⟪x, root e y⟫
    simp only [root_apply, inner_real_mul]
    ring
  · intro x
    simp only [root_apply, inner_real_mul]
    nlinarith [mul_nonneg (Real.sqrt_nonneg e) (sq_nonneg x)]

lemma covariance_root {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) :
    IsCovarianceRoot (law e) id (root e) := by
  refine ⟨root_pos e, ?_⟩
  intro x y
  rw [integral_law he he']
  simp only [inner_real_mul, root_apply, id_eq]
  calc
    _ = (Real.sqrt e)^2 * (x * y) := by ring
    _ = _ := by rw [Real.sq_sqrt he]; ring

lemma width_real (e : ℝ) :
    width (root e) (dualBall (normSeminorm ℝ ℝ)) =
      Real.sqrt e * ∫ x : ℝ, |x| ∂(stdGaussian ℝ) := by
  rw [width, ← integral_const_mul]
  congr 1
  ext g
  rw [supportValue, dualBall_real, Set.image_image]
  have hi (t : ℝ) : ⟪g, root e t⟫ = (Real.sqrt e * g) * t := by
    simp only [inner_real_mul, root_apply]
    ring
  change sSup ((fun t => ⟪g, root e t⟫) '' {t : ℝ | |t| ≤ 1}) = _
  simp_rw [hi, sup_mul_unit, abs_mul, abs_of_nonneg (Real.sqrt_nonneg e)]

lemma projected_l2_le {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) :
    projectedL2 (law e) id (dualBall (normSeminorm ℝ ℝ)) ≤ Real.sqrt e := by
  rw [projectedL2, dualBall_real]
  apply csSup_le
  · exact ⟨_, 0, by norm_num, rfl⟩
  · rintro z ⟨t, ht, rfl⟩
    change Real.sqrt (∫ x : ℝ, ⟪id x, t⟫ ^ 2 ∂(law e)) ≤ Real.sqrt e
    rw [integral_law he he']
    have hh : (e / 2) * ⟪id (1 : ℝ), t⟫ ^ 2 +
        (e / 2) * ⟪id (-1 : ℝ), t⟫ ^ 2 +
        (1 - e) * ⟪id (0 : ℝ), t⟫ ^ 2 = e * t ^ 2 := by
      simp only [inner_real_mul, id_eq]
      ring
    rw [hh, Real.sqrt_mul he, Real.sqrt_sq_eq_abs]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) ht

lemma small_scale (C a : ℝ) (hC : 0 < C) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ C * (r^2 * a + 2*r) ≤ 1/4 := by
  let D := (C + 1) * (|a| + 2)
  let r := 1 / (4 * D)
  have hD : 2 ≤ D := by
    calc
      2 ≤ |a| + 2 := by linarith [abs_nonneg a]
      _ ≤ D := le_mul_of_one_le_left (by positivity) (by linarith)
  have hDen : 0 < 4 * D := by linarith
  have hr : 0 < r := div_pos one_pos hDen
  have hr1 : r < 1 := (div_lt_one hDen).mpr (by linarith)
  have hB : r^2 * a ≤ r * |a| := by
    calc
      r^2 * a ≤ r^2 * |a| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ ≤ r * |a| := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1.le)])
        (abs_nonneg _)
  refine ⟨r, hr, hr1, ?_⟩
  calc
    C * (r^2 * a + 2*r) ≤ C * (r * |a| + 2*r) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ ≤ (C + 1) * (r * |a| + 2*r) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = r*D := by dsimp [D]; ring
    _ = 1/4 := by dsimp [r]; field_simp

lemma sqrt_log_le {r : ℝ} (hr : 0 < r) :
    Real.sqrt (Real.log (1 / (r^4 / 2))) ≤ 2 / r := by
  have hrr : 0 < r^2 := by positivity
  have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hinv : 1 / (r^4 / 2) = 2 / (r^2)^2 := by
    field_simp
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    Real.log (1 / (r^4 / 2)) ≤ (1 / (r^4 / 2)) ^ (1/2 : ℝ) / (1/2 : ℝ) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    _ = (Real.sqrt 2 / (r^2)) * 2 := by
      rw [← Real.sqrt_eq_rpow, hinv, Real.sqrt_div (by norm_num), Real.sqrt_sq hrr.le]
      ring
    _ ≤ (2 / (r^2)) * 2 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h2 hrr.le) (by norm_num)
    _ = (2/r)^2 := by ring

lemma sparse_bad (C : ℝ) (hC : 0 < C) : ¬ BoundWith C := by
  intro h
  let a := ∫ x : ℝ, |x| ∂(stdGaussian ℝ)
  obtain ⟨r, hr, hr1, hs⟩ := small_scale C a hC
  let e := r^4
  let d := e/2
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := by
    simpa [e] using pow_le_one₀ hr.le hr1.le (n := 4)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d < 1 := by dsimp [d]; linarith
  let _ := law_prob he.le he1
  have hnorm : ∀ x : ℝ, normSeminorm ℝ ℝ x = 0 → x = 0 := by
    intro x hx
    exact norm_eq_zero.mp hx
  have hTail := h ℝ ℝ (law e) id (normSeminorm ℝ ℝ) (root e) hnorm measurable_id
    (integrable_law e id) (law_center he.le he1) (law_mgf he.le he1)
    (covariance_root he.le he1) d hd hd1
  have hroot : Real.sqrt e = r^2 := by
    rw [show e = (r^2)^2 by dsimp [e]; ring, Real.sqrt_sq (sq_nonneg _)]
  have hterm : Real.sqrt (Real.log (1/d)) * projectedL2 (law e) id
      (dualBall (normSeminorm ℝ ℝ)) ≤ 2*r := by
    calc
      _ ≤ Real.sqrt (Real.log (1/d)) * Real.sqrt e :=
        mul_le_mul_of_nonneg_left (projected_l2_le he.le he1) (Real.sqrt_nonneg _)
      _ ≤ (2/r) * r^2 := by
        rw [hroot]
        exact mul_le_mul_of_nonneg_right (sqrt_log_le hr) (sq_nonneg _)
      _ = _ := by field_simp
  let b := C * (width (root e) (dualBall (normSeminorm ℝ ℝ)) +
    Real.sqrt (Real.log (1/d)) * projectedL2 (law e) id (dualBall (normSeminorm ℝ ℝ)))
  have hb : b < 1 := by
    apply lt_of_le_of_lt _ (show (1/4 : ℝ) < 1 by norm_num)
    calc
      b ≤ C * (r^2 * a + 2*r) := by
        dsimp only [b]
        rw [width_real, hroot]
        exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hterm) hC.le
      _ ≤ 1/4 := hs
  have hm : law e {x : ℝ | supportValue (dualBall (normSeminorm ℝ ℝ)) (id x) ≤ b}
      ≤ ENNReal.ofReal (1 - e) := by
    calc
      _ ≤ law e {x : ℝ | |x| ≠ 1} := by
        apply measure_mono
        intro x hx heq
        change supportValue (dualBall (normSeminorm ℝ ℝ)) x ≤ b at hx
        rw [support_real, heq] at hx
        exact hb.not_ge hx
      _ = _ := by norm_num [law, Measure.dirac_apply]
  have hlt : ENNReal.ofReal (1 - e) < ENNReal.ofReal (1 - d) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by dsimp [d]; linarith)
  exact hlt.not_ge (hTail.trans hm)

end SparseSubgaussian

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344619.main) := by
  rintro ⟨C, hC, h⟩
  exact SparseSubgaussian.sparse_bad C hC h
