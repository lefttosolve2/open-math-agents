import OMAStatements.S_mo_272355

open scoped ContDiff TensorProduct

namespace OMA.Mo272355

open OMA.S_mo_272355

noncomputable section

private def coordinate (i : Fin 3) : E →L[ℝ] ℝ := EuclideanSpace.proj i

private def omega : Two := exteriorPower.ιMulti ℝ 2 ![axis 0, axis 1]

private def potential (p : E) : ℝ :=
  p 0 * Real.sin (p 2) - p 1 * Real.cos (p 2)

private def witness (p : E) : E := WithLp.toLp 2 ![p 2, potential p, 0]

private def slope (p : E) (v : E) : ℝ :=
  Real.sin (p 2) * v 0 - Real.cos (p 2) * v 1

private def slopeDerivative (p : E) (v : E) : ℝ :=
  Real.cos (p 2) * v 0 + Real.sin (p 2) * v 1

private def potentialDerivative (p : E) : E →L[ℝ] ℝ :=
  Real.sin (p 2) • coordinate 0 - Real.cos (p 2) • coordinate 1 +
    (p 0 * Real.cos (p 2) + p 1 * Real.sin (p 2)) • coordinate 2

private lemma axis_apply (i j : Fin 3) : axis i j = if j = i then 1 else 0 := by
  simp [axis, EuclideanSpace.basisFun_apply]

private lemma smooth_witness : ContDiff ℝ ∞ witness := by
  apply contDiff_piLp'
  intro a
  fin_cases a
  · change ContDiff ℝ ∞ (fun p : E => coordinate 2 p)
    exact (coordinate 2).contDiff
  · change ContDiff ℝ ∞ (fun p : E =>
      coordinate 0 p * Real.sin (coordinate 2 p) -
        coordinate 1 p * Real.cos (coordinate 2 p))
    fun_prop
  · change ContDiff ℝ ∞ (fun _ : E => (0 : ℝ))
    exact contDiff_const

private lemma hasFDerivAt_potential (p : E) :
    HasFDerivAt potential (potentialDerivative p) p := by
  have h0 := (coordinate 0).hasFDerivAt (x := p)
  have h1 := (coordinate 1).hasFDerivAt (x := p)
  have h2 := (coordinate 2).hasFDerivAt (x := p)
  refine ((h0.mul h2.sin).sub (h1.mul h2.cos)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [potentialDerivative, coordinate]
  ring

private lemma witness_derivative (p v : E) :
    fderiv ℝ witness p v = v 2 • axis 0 + (potentialDerivative p v) • axis 1 := by
  ext a
  have hd := (smooth_witness.differentiable (by simp) p).hasFDerivAt
  have ha := (coordinate a).hasFDerivAt.comp p hd
  have hvalue := congrArg (fun L : E →L[ℝ] ℝ => L v) ha.fderiv
  change fderiv ℝ (fun q => witness q a) p v = (fderiv ℝ witness p v) a at hvalue
  rw [← hvalue]
  fin_cases a
  · change (fderiv ℝ (fun q : E => q 2) p) v = _
    rw [show fderiv ℝ (fun q : E => q 2) p = coordinate 2 from
      (coordinate 2).hasFDerivAt.fderiv]
    simp [coordinate, axis_apply]
  · change (fderiv ℝ potential p) v = _
    rw [(hasFDerivAt_potential p).fderiv]
    simp [axis_apply]
  · change (fderiv ℝ (fun _ : E => (0 : ℝ)) p) v = _
    simp [axis_apply]

private lemma potentialDerivative_apply (p v : E) :
    potentialDerivative p v =
      slope p v + (p 0 * Real.cos (p 2) + p 1 * Real.sin (p 2)) * v 2 := by
  simp [potentialDerivative, slope, coordinate]

private lemma hasFDerivAt_slope (p v : E) :
    HasFDerivAt (fun q => slope q v) (slopeDerivative p v • coordinate 2) p := by
  have h2 := (coordinate 2).hasFDerivAt (x := p)
  refine ((h2.sin.mul_const (v 0)).sub (h2.cos.mul_const (v 1))).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  simp [slopeDerivative, coordinate]
  ring

private lemma wedgeAt_witness (p : E) (i j : Fin 3) :
    wedgeAt witness p i j =
      (axis i 2 * slope p (axis j) - axis j 2 * slope p (axis i)) • omega := by
  apply wedgeBasis.repr.injective
  ext s
  let a := Set.powersetCard.ofFinEmbEquiv.symm s (0 : Fin 2)
  let b := Set.powersetCard.ofFinEmbEquiv.symm s (1 : Fin 2)
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  unfold wedgeBasis
  simp only [wedgeAt, omega, exteriorPower.map_apply_ιMulti,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    Matrix.det_fin_two, Matrix.of_apply, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Module.Basis.coord_apply, EuclideanSpace.basisFun_toBasis]
  change (fderiv ℝ witness p (axis i)) a * (fderiv ℝ witness p (axis j)) b -
      (fderiv ℝ witness p (axis i)) b * (fderiv ℝ witness p (axis j)) a =
    _ * (axis 0 a * axis 1 b - axis 0 b * axis 1 a)
  simp only [witness_derivative, potentialDerivative_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

private lemma flatDelta_witness (p : E) (j : Fin 3) :
    flatDelta witness p j = slopeDerivative p (axis j) • omega := by
  unfold flatDelta
  have hcomponent (s) (i : Fin 3) :
      (fderiv ℝ (fun q => wedgeBasis.coord s (wedgeAt witness q i j)) p) (axis i) =
        wedgeBasis.coord s omega *
          (axis i 2 * slopeDerivative p (axis j) - axis j 2 * slopeDerivative p (axis i)) *
          axis i 2 := by
    have hf : (fun q => wedgeBasis.coord s (wedgeAt witness q i j)) =
        fun q => wedgeBasis.coord s omega *
          (axis i 2 * slope q (axis j) - axis j 2 * slope q (axis i)) := by
      funext q
      rw [wedgeAt_witness, map_smul]
      exact mul_comm _ _
    rw [hf]
    have h := (((hasFDerivAt_slope p (axis j)).const_mul (axis i 2)).sub
      ((hasFDerivAt_slope p (axis i)).const_mul (axis j 2))).const_mul
      (wedgeBasis.coord s omega)
    have hvalue := congrArg (fun L : E →L[ℝ] ℝ => L (axis i)) h.fderiv
    change (fderiv ℝ (fun q => wedgeBasis.coord s omega *
      (axis i 2 * slope q (axis j) - axis j 2 * slope q (axis i))) p) (axis i) = _ at hvalue
    rw [hvalue]
    simp [coordinate]
    ring
  simp_rw [hcomponent]
  have hz : slopeDerivative p (axis 2) = 0 := by simp [slopeDerivative, axis_apply]
  simp only [Fin.sum_univ_three]
  have h0 : axis 0 2 = 0 := by simp [axis_apply, show (2 : Fin 3) ≠ 0 by decide]
  have h1 : axis 1 2 = 0 := by simp [axis_apply, show (2 : Fin 3) ≠ 1 by decide]
  have h2 : axis 2 2 = 1 := by simp [axis_apply]
  simp only [h0, h1, h2, hz, mul_zero, zero_add, one_mul, sub_zero, mul_one]
  trans ∑ s, slopeDerivative p (axis j) • (wedgeBasis.coord s omega • wedgeBasis s)
  · apply Finset.sum_congr rfl
    intro s _
    rw [smul_smul, mul_comm]
  · rw [← Finset.smul_sum]
    rw [show (∑ s, wedgeBasis.coord s omega • wedgeBasis s) = omega from
      wedgeBasis.sum_repr omega]

private lemma omega_ne : omega ≠ 0 := by
  let projection : Two →ₗ[ℝ] ℝ := exteriorPower.pairingDual ℝ E 2
    (exteriorPower.ιMulti ℝ 2 ![(coordinate 0).toLinearMap, (coordinate 1).toLinearMap])
  have hp : projection omega = 1 := by
    simp [projection, omega, Matrix.det_fin_two, coordinate, axis_apply]
  intro h
  rw [h, map_zero] at hp
  norm_num at hp

theorem flat_counterexample : Target := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨witness, smooth_witness, ?_, ?_⟩
  · intro p
    have hd0 : fderiv ℝ witness p (axis 0) = Real.sin (p 2) • axis 1 := by
      simp [witness_derivative, potentialDerivative_apply, slope, axis_apply, h10, h20]
    have hd1 : fderiv ℝ witness p (axis 1) = (-Real.cos (p 2)) • axis 1 := by
      simp [witness_derivative, potentialDerivative_apply, slope, axis_apply, h10.symm, h21]
    have hc0 : flatDelta witness p 0 = Real.cos (p 2) • omega := by
      simp [flatDelta_witness, slopeDerivative, axis_apply, h10]
    have hc1 : flatDelta witness p 1 = Real.sin (p 2) • omega := by
      simp [flatDelta_witness, slopeDerivative, axis_apply, h10.symm]
    have hc2 : flatDelta witness p 2 = 0 := by
      simp [flatDelta_witness, slopeDerivative, axis_apply, h20.symm, h21.symm]
    simp only [flatTrace, Fin.sum_univ_three, hd0, hd1, hc0, hc1, hc2,
      TensorProduct.tmul_zero, add_zero, TensorProduct.smul_tmul_smul, ← add_smul]
    have hcancel : Real.sin (p 2) * Real.cos (p 2) +
        (-Real.cos (p 2)) * Real.sin (p 2) = 0 := by ring
    rw [hcancel, zero_smul]
  · intro p
    by_cases hc : Real.cos (p 2) = 0
    · refine ⟨1, ?_⟩
      rw [flatDelta_witness]
      have hs : Real.sin (p 2) ≠ 0 := by
        intro h
        have hid := Real.sin_sq_add_cos_sq (p 2)
        rw [h, hc] at hid
        norm_num at hid
      exact smul_ne_zero (by simpa [slopeDerivative, axis_apply, h10.symm] using hs) omega_ne
    · refine ⟨0, ?_⟩
      rw [flatDelta_witness]
      exact smul_ne_zero (by simpa [slopeDerivative, axis_apply, h10] using hc) omega_ne

end

end OMA.Mo272355

theorem OMA.solution : type_of% @OMA.S_mo_272355.main := by
  exact OMA.Mo272355.flat_counterexample
