import OMAStatements.S_mo_421001
import Mathlib

open Filter Topology MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_421001.main := by
  intro C T a hC ha
  -- A has derivative a t at t
  have hA : ∀ t, HasDerivAt (OMA.S_mo_421001.A a) (a t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
      (ha.stronglyMeasurableAtFilter volume (𝓝 t)) ha.continuousAt
  have hAc : Continuous (OMA.S_mo_421001.A a) :=
    continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  -- g s = exp (C * A s) is continuous with derivative g t * (C * a t)
  have hg : Continuous (fun s => Real.exp (C * OMA.S_mo_421001.A a s)) :=
    Real.continuous_exp.comp (continuous_const.mul hAc)
  have hg' : ∀ t, HasDerivAt (fun s => Real.exp (C * OMA.S_mo_421001.A a s))
      (Real.exp (C * OMA.S_mo_421001.A a t) * (C * a t)) t := fun t =>
    ((hA t).const_mul C).exp
  -- F has derivative -(g t) at t
  have hF : ∀ t, HasDerivAt (OMA.S_mo_421001.F C T a)
      (-Real.exp (C * OMA.S_mo_421001.A a t)) t := fun t =>
    intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable t T)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt
  have hFpos : ∀ t, t < T → 0 < OMA.S_mo_421001.F C T a t := fun t htT =>
    intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable t T)
      (fun x _ => Real.exp_pos _) htT
  refine ⟨fun t htT => ?_, ?_⟩
  · have hFt := hFpos t htT
    have hFne : OMA.S_mo_421001.F C T a t ≠ 0 := ne_of_gt hFt
    have hCne : C ≠ 0 := ne_of_gt hC
    have hne : C * OMA.S_mo_421001.F C T a t ≠ 0 := mul_ne_zero hCne hFne
    have h : HasDerivAt (OMA.S_mo_421001.X C T a) _ t :=
      (hg' t).fun_div ((hF t).const_mul C) hne
    refine h.congr_deriv ?_
    simp only [OMA.S_mo_421001.X]
    field_simp
    ring
  · have hFc : Continuous (OMA.S_mo_421001.F C T a) :=
      continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
    have hFT : OMA.S_mo_421001.F C T a T = 0 := intervalIntegral.integral_same
    have h0 : Tendsto (fun t => C * OMA.S_mo_421001.F C T a t) (𝓝[<] T) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun t => C * OMA.S_mo_421001.F C T a t) (𝓝 T)
            (𝓝 (C * OMA.S_mo_421001.F C T a T)) :=
          (continuous_const.mul hFc).tendsto T
        rw [hFT, mul_zero] at h1
        exact tendsto_nhdsWithin_of_tendsto_nhds h1
      · exact eventually_mem_nhdsWithin.mono fun t ht => mul_pos hC (hFpos t ht)
    have hinv : Tendsto (fun t => (C * OMA.S_mo_421001.F C T a t)⁻¹) (𝓝[<] T) atTop :=
      tendsto_inv_nhdsGT_zero.comp h0
    have hgT : Tendsto (fun s => Real.exp (C * OMA.S_mo_421001.A a s)) (𝓝[<] T)
        (𝓝 (Real.exp (C * OMA.S_mo_421001.A a T))) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hg.tendsto T)
    have hmul := Filter.Tendsto.pos_mul_atTop (Real.exp_pos _) hgT hinv
    refine hmul.congr fun t => ?_
    simp only [OMA.S_mo_421001.X]
    exact (div_eq_mul_inv _ _).symm
