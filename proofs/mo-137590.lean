import OMAStatements.S_mo_137590

open MeasureTheory
open scoped Interval Matrix Matrix.Norms.Elementwise

theorem OMA.solution : type_of% @OMA.S_mo_137590.main := by
  intro p q u hu horth
  have hJsq : OMA.S_mo_137590.J p q * OMA.S_mo_137590.J p q = 1 := by
    ext i j
    simp only [OMA.S_mo_137590.J, Matrix.diagonal_mul_diagonal, Matrix.one_apply,
      Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      split_ifs <;> norm_num
    · simp [h]
  have hinv : ∀ s, (u s)⁻¹ =
      OMA.S_mo_137590.J p q * (u s)ᵀ * OMA.S_mo_137590.J p q := by
    intro s
    apply Matrix.inv_eq_left_inv
    calc
      OMA.S_mo_137590.J p q * (u s)ᵀ * OMA.S_mo_137590.J p q * u s
        = OMA.S_mo_137590.J p q * ((u s)ᵀ * OMA.S_mo_137590.J p q * u s) := by
            simp only [Matrix.mul_assoc]
      _ = OMA.S_mo_137590.J p q * OMA.S_mo_137590.J p q := by rw [(horth s).1]
      _ = 1 := hJsq
  have hmul_cont : ∀ {f g : OMA.S_mo_137590.V → OMA.S_mo_137590.M (p + q)},
      Continuous f → Continuous g → Continuous (fun s => f s * g s) := by
    intro f g hf hg
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.mul_apply]
    exact continuous_finset_sum _ fun k _ =>
      ((continuous_apply k).comp ((continuous_apply i).comp hf)).mul
        ((continuous_apply j).comp ((continuous_apply k).comp hg))
  have htrace_cont : Continuous (Matrix.trace : OMA.S_mo_137590.M (p + q) → ℝ) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
  have huT_cont : Continuous (fun s => (u s)ᵀ) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).comp ((continuous_apply j).comp hu.continuous)
  have hinv_cont : Continuous (fun s => (u s)⁻¹) := by
    have hEq : (fun s => (u s)⁻¹) =
        fun s => OMA.S_mo_137590.J p q * (u s)ᵀ * OMA.S_mo_137590.J p q := funext hinv
    rw [hEq]
    exact hmul_cont (hmul_cont continuous_const huT_cont) continuous_const
  have hfderiv_cont : ∀ v : OMA.S_mo_137590.V,
      Continuous (fun s => fderiv ℝ u s v) := by
    intro v
    exact (ContinuousLinearMap.apply ℝ (OMA.S_mo_137590.M (p + q)) v).continuous.comp
      (hu.continuous_fderiv (by simp))
  have hA_cont : ∀ v : OMA.S_mo_137590.V,
      Continuous (fun s => (u s)⁻¹ * fderiv ℝ u s v) := fun v =>
    hmul_cont hinv_cont (hfderiv_cont v)
  have hcoeff_cont : Continuous (OMA.S_mo_137590.coeff u) := by
    unfold OMA.S_mo_137590.coeff
    have ha := hA_cont (1, 0, 0)
    have hb := hA_cont (0, 1, 0)
    have hc := hA_cont (0, 0, 1)
    exact htrace_cont.comp
      ((((((hmul_cont (hmul_cont ha hb) hc).add (hmul_cont (hmul_cont hb hc) ha)).add
        (hmul_cont (hmul_cont hc ha) hb)).sub (hmul_cont (hmul_cont ha hc) hb)).sub
        (hmul_cont (hmul_cont hb ha) hc)).sub (hmul_cont (hmul_cont hc hb) ha))
  refine ⟨?_, ?_, ?_⟩
  · have hpair : Continuous (Function.uncurry fun (s : OMA.S_mo_137590.V) (r : ℝ) =>
        OMA.S_mo_137590.coeff u (r, s.2)) :=
      hcoeff_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := (0 : ℝ)) hpair continuous_fst
  · intro t z
    have hrz : Continuous (fun r : ℝ => OMA.S_mo_137590.coeff u (r, z)) :=
      hcoeff_cont.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_hasDerivAt_right
      (hrz.intervalIntegrable 0 t)
      (hrz.stronglyMeasurableAtFilter volume (nhds t))
      hrz.continuousAt
  · simp [OMA.S_mo_137590.F, OMA.S_mo_137590.H]
