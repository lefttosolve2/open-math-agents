import OMAStatements.S_mo_135927
import Mathlib

namespace Mo135927

open MeasureTheory OMA.S_mo_135927

noncomputable def g (t : ℝ) : ℝ :=
  1 / 2 * Real.cos (2 * Real.pi * t) + 1 / 2 * Real.cos (2 * Real.pi * (Real.sqrt 2 * t))

theorem g_gt (t : ℝ) : -1 < g t := by
  by_contra h
  push_neg at h
  unfold g at h
  have h1 := Real.neg_one_le_cos (2 * Real.pi * t)
  have h2 := Real.neg_one_le_cos (2 * Real.pi * (Real.sqrt 2 * t))
  have e1 : Real.cos (2 * Real.pi * t) = -1 := by linarith
  have e2 : Real.cos (2 * Real.pi * (Real.sqrt 2 * t)) = -1 := by linarith
  obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp e1
  obtain ⟨l, hl⟩ := Real.cos_eq_neg_one_iff.mp e2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h3 : Real.pi * (1 + 2 * (k : ℝ) - 2 * t) = 0 := by linear_combination hk
  have h4 : Real.pi * (1 + 2 * (l : ℝ) - 2 * (Real.sqrt 2 * t)) = 0 := by linear_combination hl
  have ht : 1 + 2 * (k : ℝ) - 2 * t = 0 := (mul_eq_zero.mp h3).resolve_left hpi
  have hs : 1 + 2 * (l : ℝ) - 2 * (Real.sqrt 2 * t) = 0 := (mul_eq_zero.mp h4).resolve_left hpi
  have hodd : (1 + 2 * (k : ℝ)) ≠ 0 := by
    have h5 : (1 + 2 * k : ℤ) ≠ 0 := by omega
    exact_mod_cast h5
  apply irrational_sqrt_two
  refine ⟨((1 + 2 * l : ℤ) : ℚ) / ((1 + 2 * k : ℤ) : ℚ), ?_⟩
  push_cast
  rw [div_eq_iff hodd]
  have h6 : 2 * t = 1 + 2 * (k : ℝ) := by linarith
  have h7 : Real.sqrt 2 * (2 * t) = 1 + 2 * (l : ℝ) := by linarith
  rw [h6] at h7
  linarith

theorem g_improve (δ : ℝ) (hδ : 0 < δ) : ∃ t : ℝ, g t < -1 + δ := by
  have hdense : Dense (AddSubgroup.closure {Real.sqrt 2, (1 : ℝ)} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff, div_one]
    exact irrational_sqrt_two
  have hmin : 0 < min 1 δ := lt_min one_pos hδ
  have hε : 0 < min 1 δ / (2 * Real.pi) := by positivity
  obtain ⟨y, hy, hdist⟩ := hdense.exists_dist_lt (1 / 2 - Real.sqrt 2 / 2) hε
  obtain ⟨k, m, hkm⟩ := AddSubgroup.mem_closure_pair.mp hy
  refine ⟨k + 1 / 2, ?_⟩
  have hy' : y = k * Real.sqrt 2 + m := by
    rw [← hkm]
    simp
  have hu_abs : |2 * Real.pi * (y - (1 / 2 - Real.sqrt 2 / 2))| < min 1 δ := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [Real.dist_eq, abs_sub_comm] at hdist
    have h8 : 2 * Real.pi * |y - (1 / 2 - Real.sqrt 2 / 2)|
        < 2 * Real.pi * (min 1 δ / (2 * Real.pi)) :=
      mul_lt_mul_of_pos_left hdist (by positivity)
    have h9 : 2 * Real.pi * (min 1 δ / (2 * Real.pi)) = min 1 δ := by
      field_simp
    rw [h9] at h8
    exact h8
  have c1 : Real.cos (2 * Real.pi * ((k : ℝ) + 1 / 2)) = -1 := by
    have h10 : 2 * Real.pi * ((k : ℝ) + 1 / 2) = Real.pi + k * (2 * Real.pi) := by ring
    rw [h10]
    exact Real.cos_eq_neg_one_iff.mpr ⟨k, rfl⟩
  have c2 : Real.cos (2 * Real.pi * (Real.sqrt 2 * ((k : ℝ) + 1 / 2)))
      = -Real.cos (2 * Real.pi * (y - (1 / 2 - Real.sqrt 2 / 2))) := by
    have h11 : 2 * Real.pi * (Real.sqrt 2 * ((k : ℝ) + 1 / 2))
        = (2 * Real.pi * (y - (1 / 2 - Real.sqrt 2 / 2)) + Real.pi) - m * (2 * Real.pi) := by
      rw [hy']
      ring
    rw [h11, Real.cos_sub_int_mul_two_pi, Real.cos_add_pi]
  have c3 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (y - (1 / 2 - Real.sqrt 2 / 2)))
  have hu1 : |2 * Real.pi * (y - (1 / 2 - Real.sqrt 2 / 2))| < 1 :=
    lt_of_lt_of_le hu_abs (min_le_left _ _)
  have hu2 : |2 * Real.pi * (y - (1 / 2 - Real.sqrt 2 / 2))| < δ :=
    lt_of_lt_of_le hu_abs (min_le_right _ _)
  have hsq : (2 * Real.pi * (y - (1 / 2 - Real.sqrt 2 / 2))) ^ 2
      ≤ |2 * Real.pi * (y - (1 / 2 - Real.sqrt 2 / 2))| := by
    have h12 := sq_abs (2 * Real.pi * (y - (1 / 2 - Real.sqrt 2 / 2)))
    nlinarith [abs_nonneg (2 * Real.pi * (y - (1 / 2 - Real.sqrt 2 / 2)))]
  unfold g
  rw [c1, c2]
  linarith

abbrev Sp := EuclideanSpace ℝ (Fin 1)

noncomputable def pa : Sp := EuclideanSpace.single 0 1
noncomputable def pb : Sp := EuclideanSpace.single 0 (Real.sqrt 2)

noncomputable def mu : Measure Sp :=
  (4 : ENNReal)⁻¹ • ((Measure.dirac pa + Measure.dirac (-pa))
    + (Measure.dirac pb + Measure.dirac (-pb)))

theorem mu_prob : IsProbabilityMeasure mu := by
  refine ⟨?_⟩
  have h4 : ((1 : ENNReal) + 1) + (1 + 1) = 4 := by norm_num
  simp only [mu, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [h4]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem inner_pa (ξ : Sp) : inner ℝ ξ pa = ξ 0 := by
  simp [pa, EuclideanSpace.inner_single_right]

theorem inner_pb (ξ : Sp) : inner ℝ ξ pb = Real.sqrt 2 * ξ 0 := by
  simp [pb, EuclideanSpace.inner_single_right]

theorem transform_mu (ξ : Sp) : transform mu ξ = g (ξ 0) := by
  unfold transform mu g
  have hint : ∀ (ν : Measure Sp) [IsFiniteMeasure ν],
      Integrable (fun x : Sp => Real.cos (2 * Real.pi * inner ℝ ξ x)) ν := by
    intro ν _
    refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall (fun x => ?_))
    · exact (Real.continuous_cos.comp
        (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
  rw [integral_smul_measure, integral_add_measure (hint _) (hint _),
    integral_add_measure (hint _) (hint _), integral_add_measure (hint _) (hint _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac,
    inner_neg_right, inner_neg_right, inner_pa, inner_pb]
  simp only [mul_neg, Real.cos_neg, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

theorem mem_ball_pa : pa ∈ Metric.closedBall (0 : Sp) 2 := by
  simp [pa]

theorem mem_ball_pb : pb ∈ Metric.closedBall (0 : Sp) 2 := by
  have h1 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  simp [pb, abs_of_nonneg h2, h1]

theorem mu_supp : mu (Metric.closedBall (0 : Sp) 2)ᶜ = 0 := by
  have ha := mem_ball_pa
  have hb := mem_ball_pb
  have ha' : -pa ∈ Metric.closedBall (0 : Sp) 2 := by simpa using ha
  have hb' : -pb ∈ Metric.closedBall (0 : Sp) 2 := by simpa using hb
  have hm : MeasurableSet (Metric.closedBall (0 : Sp) 2)ᶜ := measurableSet_closedBall.compl
  simp only [mu, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
  simp [ha, hb, ha', hb']

theorem mu_refl : Measure.map (fun x : Sp => -x) mu = mu := by
  unfold mu
  rw [Measure.map_smul, Measure.map_add _ _ measurable_neg, Measure.map_add _ _ measurable_neg,
    Measure.map_add _ _ measurable_neg, Measure.map_dirac' measurable_neg,
    Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg,
    Measure.map_dirac' measurable_neg, neg_neg, neg_neg,
    add_comm (Measure.dirac (-pa)) (Measure.dirac pa),
    add_comm (Measure.dirac (-pb)) (Measure.dirac pb)]

theorem counter : ¬ ∀ (d : ℕ) (P : Set (Space d))
    (hcompact : IsCompact P) (hconvex : Convex ℝ P)
    (hinterior : (interior P).Nonempty) (hsymm : ∀ x, x ∈ P ↔ -x ∈ P)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] (hsupport : μ Pᶜ = 0)
    (hreflect : Measure.map (fun x : Space d => -x) μ = μ),
    ∃ ξ : Space d, ∀ η : Space d, transform μ ξ ≤ transform μ η := by
  intro h
  have hp := mu_prob
  obtain ⟨ξ, hξ⟩ := h 1 (Metric.closedBall (0 : Sp) 2) (isCompact_closedBall 0 2)
    (convex_closedBall 0 2)
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self two_pos)⟩
    (fun x => by simp) mu mu_supp mu_refl
  have h1 := g_gt (ξ 0)
  obtain ⟨t, ht⟩ := g_improve (g (ξ 0) + 1) (by linarith)
  have h2 := hξ (EuclideanSpace.single 0 t)
  rw [transform_mu, transform_mu] at h2
  have h3 : (EuclideanSpace.single (0 : Fin 1) t : Sp) 0 = t := by simp
  rw [h3] at h2
  linarith

end Mo135927

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) := Mo135927.counter
