import OMAStatements.S_mo_473972

open OMA.S_mo_473972 MeasureTheory
open scoped Matrix ContDiff

namespace OMA.S_mo_473972

private def coeff : Fin 2 → ℝ := ![2, 1]

private def witness (p : Plane) : ℝ :=
  p 0 ^ 3 - 6 * p 0 * p 1 ^ 2 + 13 * p 0

private lemma grad_zero (p : Plane) :
    grad witness p 0 = 3 * p 0 ^ 2 - 6 * p 1 ^ 2 + 13 := by
  change partialDeriv witness 0 p = _
  unfold partialDeriv witness
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    ↓reduceIte, Ne.symm Fin.zero_ne_one, smul_eq_mul, mul_one, mul_zero, add_zero]
  have ha : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add (p 0)
  have hd : HasDerivAt (fun t : ℝ =>
      (p 0 + t) ^ 3 - 6 * (p 0 + t) * p 1 ^ 2 + 13 * (p 0 + t)) _ 0 :=
    ((ha.pow 3).sub ((ha.const_mul 6).mul_const (p 1 ^ 2))).add (ha.const_mul 13)
  convert hd.deriv using 1
  norm_num

private lemma grad_one (p : Plane) :
    grad witness p 1 = -12 * p 0 * p 1 := by
  change partialDeriv witness 1 p = _
  unfold partialDeriv witness
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    ↓reduceIte, Fin.zero_ne_one, smul_eq_mul, mul_one, mul_zero, add_zero]
  have ha : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add (p 1)
  convert ((((ha.pow 2).const_mul (6 * p 0)).const_sub (p 0 ^ 3)).add_const
    (13 * p 0)).deriv using 1 <;> norm_num <;> ring

private lemma divergence_zero (p : Plane) :
    (∑ i, partialDeriv
      (fun q => (Matrix.diagonal coeff *ᵥ grad witness q) i) i p) = 0 := by
  simp only [Fin.sum_univ_two, Matrix.mulVec_diagonal, grad_zero, grad_one]
  change partialDeriv (fun q => 2 * (3 * q 0 ^ 2 - 6 * q 1 ^ 2 + 13)) 0 p +
    partialDeriv (fun q => 1 * (-12 * q 0 * q 1)) 1 p = 0
  have hx : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add (p 0)
  have hy : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add (p 1)
  have hd0 : partialDeriv (fun q => 2 * (3 * q 0 ^ 2 - 6 * q 1 ^ 2 + 13)) 0 p =
      12 * p 0 := by
    unfold partialDeriv
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      ↓reduceIte, Ne.symm Fin.zero_ne_one, smul_eq_mul, mul_one, mul_zero, add_zero]
    convert (((((hx.pow 2).const_mul 3).sub_const (6 * p 1 ^ 2)).add_const 13).const_mul
      2).deriv using 1 <;> norm_num <;> ring
  have hd1 : partialDeriv (fun q => 1 * (-12 * q 0 * q 1)) 1 p = -12 * p 0 := by
    unfold partialDeriv
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      ↓reduceIte, Fin.zero_ne_one, smul_eq_mul, mul_one, mul_zero, add_zero, one_mul]
    simpa using (hy.const_mul (-12 * p 0)).deriv
  rw [hd0, hd1]
  ring

private abbrev UnitCircle := Metric.sphere (0 : Plane) 1

private def F (p : UnitCircle) : ℝ :=
  12 * p.1 0 ^ 2 * p.1 1 ^ 2 * (26 + 6 * p.1 0 ^ 2 - 24 * p.1 1 ^ 2)

private lemma norm_sq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma integral_F_pos : 0 < ∫ p, F p ∂(volume : Measure Plane).toSphere := by
  have h0 : Continuous (fun p : UnitCircle => p.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val
  have h1 : Continuous (fun p : UnitCircle => p.1 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val
  have hc : Continuous F := by
    unfold F
    fun_prop
  let : CompactSpace UnitCircle := (isCompact_iff_compactSpace.mp (isCompact_sphere _ _))
  let p : Plane := WithLp.toLp 2 ![(3 : ℝ) / 5, 4 / 5]
  have hp : p ∈ Metric.sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hn : ‖p‖ ^ 2 = 1 := by
      rw [norm_sq]
      change ((3 : ℝ) / 5) ^ 2 + (4 / 5) ^ 2 = 1
      norm_num
    nlinarith [norm_nonneg p]
  apply integral_pos_of_integrable_nonneg_nonzero (x := ⟨p, hp⟩) hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F))
  · intro q
    have hq := mem_sphere_zero_iff_norm.mp q.2
    have hsum := norm_sq q.1
    rw [hq, one_pow] at hsum
    have hfactor : 0 ≤ 26 + 6 * q.1 0 ^ 2 - 24 * q.1 1 ^ 2 := by
      linarith [sq_nonneg (q.1 0)]
    exact mul_nonneg (by positivity) hfactor
  · change 12 * ((3 : ℝ) / 5) ^ 2 * (4 / 5) ^ 2 *
      (26 + 6 * (3 / 5) ^ 2 - 24 * (4 / 5) ^ 2) ≠ 0
    norm_num

end OMA.S_mo_473972

open OMA.S_mo_473972 in
theorem OMA.solution : type_of% @OMA.S_mo_473972.main := by
  refine ⟨Matrix.diagonal coeff, witness, Matrix.isSymm_diagonal _, ?_, ?_, ?_,
    divergence_zero, ?_⟩
  · intro p
    rw [norm_sq]
    simp only [Fin.sum_univ_two, Matrix.mulVec_diagonal]
    change _ ≤ 2 * p 0 * p 0 + 1 * p 1 * p 1
    nlinarith [sq_nonneg (p 0)]
  · intro p
    rw [norm_sq]
    simp only [Fin.sum_univ_two, Matrix.mulVec_diagonal]
    change 2 * p 0 * p 0 + 1 * p 1 * p 1 ≤ _
    nlinarith [sq_nonneg (p 1)]
  · unfold witness
    fun_prop
  · have heq : ∀ p : UnitCircle,
        (∑ i, (Matrix.diagonal coeff *ᵥ grad witness p.1) i * p.1 i) *
        (∑ i, (2 * grad witness p.1 i -
          (Matrix.diagonal coeff *ᵥ grad witness p.1) i) * p.1 i) = -F p := by
      intro p
      simp only [Fin.sum_univ_two, Matrix.mulVec_diagonal, grad_zero, grad_one,
        coeff, Matrix.cons_val_zero, Matrix.cons_val_one, F]
      ring
    simp_rw [heq, integral_neg, neg_lt_zero]
    exact integral_F_pos
