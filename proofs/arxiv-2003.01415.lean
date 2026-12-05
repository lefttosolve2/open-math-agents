import OMAStatements.S_arxiv_2003_01415

open Set MeasureTheory OMA.S_arxiv_2003_01415

namespace OMA.X_arxiv_2003_01415

private theorem softBound {X : Type*} [MeasurableSpace X] (c : X × X → ℝ) (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (A M : ℝ)
    (hc : ∀ x, 0 ≤ c x ∧ c x ≤ M) (hf : ∀ y, |f y| ≤ A) (x : X)
    (hm : Measurable (fun y => f y-c (x,y))) : |softTransform c μ f x| ≤ A+M := by
  have hM := (hc (x,x)).1.trans (hc (x,x)).2
  let g := fun y => Real.exp (f y-c (x,y))
  have hlow (y : X) : Real.exp (-(A+M)) ≤ g y := by
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp (hf y)).1,(hc (x,y)).2]
  have hup (y : X) : g y ≤ Real.exp A := by
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp (hf y)).2,(hc (x,y)).1]
  have hi : Integrable g μ := Integrable.of_bound hm.exp.aestronglyMeasurable (Real.exp A)
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
      exact hup y)
  have hL : Real.exp (-(A+M)) ≤ ∫ y, g y ∂μ := by
    simpa using (integral_mono (integrable_const _) hi hlow)
  have hU : (∫ y,g y ∂μ) ≤ Real.exp A := by
    simpa using (integral_mono hi (integrable_const _) hup)
  have hp : 0 < ∫ y,g y ∂μ := (Real.exp_pos _).trans_le hL
  have hlogL := Real.log_le_log (Real.exp_pos _) hL
  have hlogU := Real.log_le_log hp hU
  rw [Real.log_exp] at hlogL hlogU
  apply abs_le.mpr
  change -(A+M) ≤ -Real.log (∫ y,g y ∂μ) ∧ -Real.log (∫ y,g y ∂μ) ≤ A+M
  exact ⟨by linarith,by linarith⟩

end OMA.X_arxiv_2003_01415

open OMA.X_arxiv_2003_01415 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_01415.main := by
  intro X _ _ _ _ c hc μ ν _ _ f x
  let M := sSup (range c)
  have hcb (z : X × X) : 0 ≤ c z ∧ c z ≤ M :=
    ⟨hc z,le_csSup ((isCompact_range c.continuous).bddAbove) (mem_range_self _)⟩
  have hmf (z : X) : Measurable (fun y => f y - c (z,y)) := by fun_prop
  have hb (y : X) : |softTransform c μ f y| ≤ ‖f‖ + M :=
    softBound c μ f ‖f‖ M hcb (fun y => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y)
      y (hmf y)
  have hg : Measurable (fun z : X×X => Real.exp (f z.2 - c z)) := by fun_prop
  have hsm : Measurable (softTransform c μ f) :=
    ((hg.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.log).neg
  have he := softBound c ν (softTransform c μ f) (‖f‖+M) M hcb hb x
    (hsm.sub (by fun_prop))
  linarith
