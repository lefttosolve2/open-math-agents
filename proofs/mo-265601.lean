import OMAStatements.S_mo_265601

/- Crux
For every g : ℝ × ℝ → ℂ and w : ℝ → ℂ, if g is C¹ over ℝ with compact
support and w is continuous, then ∫ p, w p.1 * fderiv ℝ g p (0, 1) = 0
with respect to volume on ℝ × ℝ.
-/

open MeasureTheory
open scoped ContDiff

private theorem integral_weighted_vertical_derivative
    {g : ℝ × ℝ → ℂ} {w : ℝ → ℂ}
    (hg : ContDiff ℝ 1 g) (hgcs : HasCompactSupport g) (hw : Continuous w) :
    ∫ p, w p.1 * fderiv ℝ g p (0, 1) = 0 := by
  have hc : Continuous (fun p => fderiv ℝ g p (0, 1)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs : HasCompactSupport (fun p => fderiv ℝ g p (0, 1)) :=
    hgcs.fderiv_apply (𝕜 := ℝ) (0, 1)
  have hint : Integrable (fun p => w p.1 * fderiv ℝ g p (0, 1)) :=
    ((hw.comp continuous_fst).mul hc).integrable_of_hasCompactSupport hs.mul_left
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  have hslice (x : ℝ) : (∫ y, fderiv ℝ g (x, y) (0, 1)) = 0 := by
    have hclosed : Topology.IsClosedEmbedding (Prod.mk x : ℝ → ℝ × ℝ) := by
      refine ⟨isEmbedding_prodMkRight x, ?_⟩
      have hr : Set.range (Prod.mk x : ℝ → ℝ × ℝ) = {x} ×ˢ Set.univ := by
        simp [Set.singleton_prod]
      rw [hr]
      exact isClosed_singleton.prod isClosed_univ
    have hline : Continuous (Prod.mk x : ℝ → ℝ × ℝ) := hclosed.continuous
    apply integral_eq_zero_of_hasDerivAt_of_integrable
      (f := fun y => g (x, y))
    · intro y
      exact (hg.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    · exact (hc.comp hline).integrable_of_hasCompactSupport (hs.comp_isClosedEmbedding hclosed)
    · exact (hg.continuous.comp hline).integrable_of_hasCompactSupport
        (hgcs.comp_isClosedEmbedding hclosed)
  simp [integral_const_mul, hslice]

open OMA.S_mo_265601 (D)

private def fields : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![Complex.I, 1]]

private theorem fderiv_field {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (a : Fin 2 → ℂ) (p e : ℝ × ℝ) :
    fderiv ℝ (D a φ) p e =
      a 0 * fderiv ℝ (fderiv ℝ φ) p e (1, 0) +
      a 1 * fderiv ℝ (fderiv ℝ φ) p e (0, 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiable_one p
  have hdir (v : ℝ × ℝ) : DifferentiableAt ℝ (fun q => fderiv ℝ φ q v) p :=
    hd.clm_apply (differentiableAt_const v)
  have hdir' (v : ℝ × ℝ) :
      fderiv ℝ (fun q => fderiv ℝ φ q v) p = (fderiv ℝ (fderiv ℝ φ) p).flip v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  unfold D
  rw [fderiv_fun_add ((hdir (1, 0)).const_mul (a 0)) ((hdir (0, 1)).const_mul (a 1)),
    fderiv_const_mul (hdir (1, 0)), fderiv_const_mul (hdir (0, 1)),
    hdir', hdir']
  rfl

private theorem sum_squares_factor {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (p : ℝ × ℝ) :
    ∑ i, D (fields i) (D (fields i) φ) p =
      fderiv ℝ (D ![2 * Complex.I, 1] φ) p (0, 1) := by
  rw [Fin.sum_univ_two]
  change
    (1 * fderiv ℝ (D (fields 0) φ) p (1, 0) + 0 * fderiv ℝ (D (fields 0) φ) p (0, 1)) +
    (Complex.I * fderiv ℝ (D (fields 1) φ) p (1, 0) +
      1 * fderiv ℝ (D (fields 1) φ) p (0, 1)) = _
  simp only [fderiv_field hφ, fields, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    zero_mul, add_zero]
  have hs := (hφ.contDiffAt (x := p)).isSymmSndFDerivAt
    (by simp : minSmoothness ℝ 2 ≤ 2)
  rw [hs.eq (1, 0) (0, 1), mul_add, ← mul_assoc, Complex.I_mul_I]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_265601.main := by
  refine ⟨fields, ?_, ?_, ?_⟩
  · apply top_unique
    intro z _
    have h0 : fields 0 ∈ Submodule.span ℂ (Set.range fields) :=
      Submodule.subset_span (Set.mem_range_self 0)
    have h1 : fields 1 ∈ Submodule.span ℂ (Set.range fields) :=
      Submodule.subset_span (Set.mem_range_self 1)
    have hz : z = (z 0 - Complex.I * z 1) • fields 0 + z 1 • fields 1 := by
      funext j
      fin_cases j <;> simp [fields] <;> ring
    rw [hz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  · exact ⟨1, 1, by simp [fields, Fin.sum_univ_two]⟩
  let u (p : ℝ × ℝ) : ℂ := (↑|p.1| : ℂ)
  have hu : Continuous u := Complex.continuous_ofReal.comp continuous_fst.abs
  refine ⟨u, hu, ?_, ?_⟩
  · intro φ hφ hφcs
    have hφ2 : ContDiff ℝ 2 φ := contDiff_infty.mp hφ 2
    simp_rw [sum_squares_factor hφ2]
    have hd := hφ2.fderiv_right (m := 1) le_rfl
    have hg : ContDiff ℝ 1 (D ![2 * Complex.I, 1] φ) :=
      (contDiff_const.mul (hd.clm_apply contDiff_const)).add
        (contDiff_const.mul (hd.clm_apply contDiff_const))
    have hgs : HasCompactSupport (D ![2 * Complex.I, 1] φ) :=
      ((hφcs.fderiv_apply (𝕜 := ℝ) (1, 0)).mul_left).add
        ((hφcs.fderiv_apply (𝕜 := ℝ) (0, 1)).mul_left)
    exact integral_weighted_vertical_derivative hg hgs
      (Complex.continuous_ofReal.comp continuous_abs)
  · rintro ⟨v, hv, hev⟩
    have heq := Measure.eq_of_ae_eq hev hu hv.continuous
    have hd : Differentiable ℝ (fun x : ℝ => (v (x, 0)).re) :=
      Complex.reCLM.differentiable.comp
        ((hv.differentiable (by simp)).comp
          (differentiable_id.prodMk (differentiable_const 0)))
    have habs : (abs : ℝ → ℝ) = fun x : ℝ => (v (x, 0)).re := by
      funext x
      rw [← heq]
      simp [u]
    apply not_differentiableAt_abs_zero
    rw [habs]
    exact hd 0
