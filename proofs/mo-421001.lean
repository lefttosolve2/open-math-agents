import OMAStatements.S_mo_421001
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace OMA.P_mo_421001

open OMA.S_mo_421001 MeasureTheory Filter Topology

theorem solution :
    ∀ (C T : ℝ) (a : ℝ → ℝ), 0 < C → Continuous a →
      (∀ t : ℝ, t < T → HasDerivAt (X C T a) (C * X C T a t * (a t + X C T a t)) t) ∧
      Tendsto (X C T a) (𝓝[<] T) atTop := by
  intro C T a hC ha
  have hA_deriv : ∀ t : ℝ, HasDerivAt (A a) (a t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (ha.intervalIntegrable 0 t)
      (ha.stronglyMeasurableAtFilter volume (𝓝 t))
      ha.continuousAt
  have hA_cont : Continuous (A a) := continuous_iff_continuousAt.mpr fun t =>
    (hA_deriv t).continuousAt
  let g : ℝ → ℝ := fun s => Real.exp (C * A a s)
  have hg_cont : Continuous g := Real.continuous_exp.comp (continuous_const.mul hA_cont)
  have hg_pos : ∀ s, 0 < g s := fun s => Real.exp_pos _
  have hF_deriv : ∀ t : ℝ, HasDerivAt (F C T a) (-g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_left
      (hg_cont.intervalIntegrable t T)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hg_cont.continuousAt
  have hF_cont : Continuous (F C T a) := continuous_iff_continuousAt.mpr fun t =>
    (hF_deriv t).continuousAt
  have hF_pos : ∀ t : ℝ, t < T → 0 < F C T a t := fun t ht =>
    intervalIntegral.integral_pos ht hg_cont.continuousOn
      (fun s _ => (hg_pos s).le) ⟨t, Set.left_mem_Icc.mpr ht.le, hg_pos t⟩
  constructor
  · intro t ht
    have hnum : HasDerivAt g (g t * (C * a t)) t := by
      have := ((hA_deriv t).const_mul C).exp
      simpa [g] using this
    have hden : HasDerivAt (fun s => C * F C T a s) (C * (-g t)) t :=
      (hF_deriv t).const_mul C
    have hCF_pos : 0 < C * F C T a t := mul_pos hC (hF_pos t ht)
    have hCF_ne : C * F C T a t ≠ 0 := hCF_pos.ne'
    have hX : HasDerivAt (X C T a)
        ((g t * (C * a t) * (C * F C T a t) - g t * (C * (-g t))) / (C * F C T a t) ^ 2) t :=
      hnum.div hden hCF_ne
    convert hX using 1
    unfold X
    dsimp only [g]
    field_simp [hC.ne', (hF_pos t ht).ne']
    ring
  · have hCF_tend : Tendsto (fun t => C * F C T a t) (𝓝[<] T) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h0 : C * F C T a T = 0 := by simp [F]
        rw [← h0]
        exact (continuous_const.mul hF_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hC (hF_pos t ht)
    have hinv : Tendsto (fun t => (C * F C T a t)⁻¹) (𝓝[<] T) atTop :=
      tendsto_inv_nhdsGT_zero.comp hCF_tend
    have hgT : Tendsto g (𝓝[<] T) (𝓝 (g T)) :=
      hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun t => g t * (C * F C T a t)⁻¹) (𝓝[<] T) atTop :=
      Filter.Tendsto.pos_mul_atTop (hg_pos T) hgT hinv
    have hXeq : X C T a = fun t => g t * (C * F C T a t)⁻¹ := funext fun t => by
      unfold X; exact div_eq_mul_inv _ _
    rwa [hXeq]

end OMA.P_mo_421001

theorem OMA.solution : type_of% @OMA.S_mo_421001.main := OMA.P_mo_421001.solution
