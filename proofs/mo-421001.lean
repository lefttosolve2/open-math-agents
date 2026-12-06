import OMAStatements.S_mo_421001
import Mathlib

open MeasureTheory Filter Topology in
open OMA.S_mo_421001 in
theorem OMA.solution : type_of% @OMA.S_mo_421001.main := by
  intro C T a hC ha
  have hA : ∀ t, HasDerivAt (A a) (a t) t := fun t =>
    (ha.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hAc : Continuous (A a) :=
    continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have hg : Continuous (fun s => Real.exp (C * A a s)) :=
    Real.continuous_exp.comp (continuous_const.mul hAc)
  have hFeq : F C T a = fun t => -∫ s in T..t, Real.exp (C * A a s) := by
    funext t; unfold F; rw [intervalIntegral.integral_symm]
  have hF : ∀ t, HasDerivAt (F C T a) (-Real.exp (C * A a t)) t := by
    intro t
    rw [hFeq]
    exact ((hg.integral_hasStrictDerivAt T t).hasDerivAt).neg
  have hFc : Continuous (F C T a) :=
    continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have hFpos : ∀ t, t < T → 0 < F C T a t := by
    intro t ht
    unfold F
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable _ _)
      (fun x _ => Real.exp_pos _) ht
  have hFT : F C T a T = 0 := by unfold F; simp
  constructor
  · intro t ht
    have hE : HasDerivAt (fun t => Real.exp (C * A a t))
        (Real.exp (C * A a t) * (C * a t)) t := ((hA t).const_mul C).exp
    have hne : C * F C T a t ≠ 0 := (mul_pos hC (hFpos t ht)).ne'
    have hD := hE.div ((hF t).const_mul C) hne
    have hD' : HasDerivAt (X C T a) _ t := hD
    convert hD' using 1
    have hne2 : F C T a t ≠ 0 := (hFpos t ht).ne'
    have hC' : C ≠ 0 := hC.ne'
    simp only [X]
    field_simp
    ring
  · have h1 : Tendsto (fun t => C * F C T a t) (𝓝[<] T) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have : Tendsto (fun t => C * F C T a t) (𝓝 T) (𝓝 (C * F C T a T)) :=
          (continuous_const.mul hFc).continuousAt
        rw [hFT, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht => mul_pos hC (hFpos t ht)
    have h2 : Tendsto (fun t => (C * F C T a t)⁻¹) (𝓝[<] T) atTop :=
      h1.inv_tendsto_nhdsGT_zero
    have h3 : Tendsto (fun t => Real.exp (C * A a t)) (𝓝[<] T) (𝓝 (Real.exp (C * A a T))) :=
      (hg.continuousAt (x := T)).tendsto.mono_left nhdsWithin_le_nhds
    have h4 := Filter.Tendsto.pos_mul_atTop (Real.exp_pos _) h3 h2
    have hX : X C T a = fun t => Real.exp (C * A a t) * (C * F C T a t)⁻¹ := by
      funext s; unfold X; rw [div_eq_mul_inv]
    rw [hX]
    exact h4
