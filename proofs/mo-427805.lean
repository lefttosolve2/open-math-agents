import OMAStatements.S_mo_427805
import Mathlib

open OMA.S_mo_427805

private def rotMat (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.1, -p.2; p.2, p.1]

private lemma det_rotMat (p : ℝ × ℝ) (hp : p.1 ^ 2 + p.2 ^ 2 = 1) :
    (rotMat p).det = 1 := by
  simp [rotMat, Matrix.det_fin_two]
  linarith

private def rotSL2 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : SL2 :=
  ⟨rotMat (p.1 0, p.1 1), by
    apply det_rotMat
    have h := mem_sphere_zero_iff_norm.mp p.2
    have h2 : ‖p.1‖ ^ 2 = 1 := by rw [h]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h2
    simp [Fin.sum_univ_two] at h2
    exact h2⟩

private lemma continuous_rotSL2 : Continuous rotSL2 := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [rotMat] <;>
    fun_prop

private def upperSubgroup : Subgroup SL2 where
  carrier := {g : SL2 | g.1 1 0 = 0}
  mul_mem' {a b} ha hb := by
    change a.1 1 0 = 0 at ha
    change b.1 1 0 = 0 at hb
    change (a.1 * b.1) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
    simp
  inv_mem' {a} ha := by
    change a.1 1 0 = 0 at ha
    change (a⁻¹ : SL2).1 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [ha]

private lemma iwasawa_SL2 (g : SL2) :
    ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ l ∈ (upperSubgroup : Set SL2), g = rotSL2 p * l := by
  set a := g.1 0 0
  set c := g.1 1 0
  have hsq_pos : 0 < a ^ 2 + c ^ 2 := by
    have hdet : a * g.1 1 1 - g.1 0 1 * c = 1 := by
      have := g.2
      rw [Matrix.det_fin_two] at this
      exact this
    by_contra h
    push Not at h
    have ha : a = 0 := by nlinarith
    have hc : c = 0 := by nlinarith
    rw [ha, hc] at hdet
    norm_num at hdet
  set R := Real.sqrt (a ^ 2 + c ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hsq_pos
  have hunit : (a / R) ^ 2 + (c / R) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (le_of_lt hsq_pos)]
    exact div_self (ne_of_gt hsq_pos)
  let v : EuclideanSpace ℝ (Fin 2) := !₂[a / R, c / R]
  have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hns : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, Fin.sum_univ_two, hunit]
    nlinarith [norm_nonneg v]
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨v, hv⟩
  refine ⟨p, (rotSL2 p)⁻¹ * g, ?_, ?_⟩
  · change ((rotSL2 p)⁻¹.1 * g.1) 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, rotSL2, rotMat, p, v, a, c]
    ring
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_427805.main := by
  intro m hm _hleft
  have _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hcomp_std : IsCompact (Set.range rotSL2) := isCompact_range continuous_rotSL2
  have hcomp_m : @IsCompact SL2 m.toUniformSpace.toTopologicalSpace (Set.range rotSL2) := by
    rw [hm]
    exact hcomp_std
  have hbdd : @Bornology.IsBounded SL2 m.toPseudoMetricSpace.toBornology (Set.range rotSL2) :=
    @IsCompact.isBounded SL2 m.toPseudoMetricSpace (Set.range rotSL2) hcomp_m
  obtain ⟨r, hr_sub⟩ :=
    (@Bornology.IsBounded.subset_closedBall SL2 (Set.range rotSL2) m.toPseudoMetricSpace hbdd 1)
  refine ⟨max (r + 1) 1, (upperSubgroup : Set SL2), by positivity, ?_, ?_⟩
  · intro Γ _hΓ g _hg
    obtain ⟨p, l, hl, rfl⟩ := iwasawa_SL2 g
    refine ⟨rotSL2 p, ?_, l, hl, rfl⟩
    exact @Metric.closedBall_subset_ball SL2 m.toPseudoMetricSpace 1 r (max (r + 1) 1)
      (lt_of_lt_of_le (lt_add_one r) (le_max_left _ _)) (rotSL2 p) (hr_sub ⟨p, rfl⟩)
  · intro hzd
    have hcl : (Subgroup.closure (upperSubgroup : Set SL2) : Set SL2) = (upperSubgroup : Set SL2) := by
      simp
    let P : MvPolynomial (Fin 2 × Fin 2) ℝ := MvPolynomial.X (1, 0)
    have hzero : ∀ g ∈ (Subgroup.closure (upperSubgroup : Set SL2) : Set SL2),
        MvPolynomial.eval (fun p => (g : Matrix (Fin 2) (Fin 2) ℝ) p.1 p.2) P = 0 := by
      intro g hg
      rw [hcl] at hg
      change g.1 1 0 = 0 at hg
      simpa [P] using hg
    let g0 : SL2 := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
    have h1 := hzd P hzero g0
    simp [P, g0] at h1
