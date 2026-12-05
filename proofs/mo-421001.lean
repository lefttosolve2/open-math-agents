import OMAStatements.S_mo_421001
import Mathlib
open OMA.S_mo_421001
open MeasureTheory Filter Topology
namespace OMAAux_S_mo_421001
open Filter Topology
theorem main_aux :
    ∀ (C T : ℝ) (a : ℝ → ℝ), 0 < C → Continuous a →
      (∀ t : ℝ, t < T → HasDerivAt (X C T a) (C * X C T a t * (a t + X C T a t)) t) ∧
      Tendsto (X C T a) (𝓝[<] T) atTop  := by
  intro C T a hC ha
  have hA : ∀ t, HasDerivAt (A a) (a t) t := by
    intro t
    exact ha.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have hAc : Continuous (A a) := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  set g : ℝ → ℝ := fun s => Real.exp (C * A a s) with hg
  have hgc : Continuous g := Real.continuous_exp.comp (continuous_const.mul hAc)
  have hgpos : ∀ s, 0 < g s := fun s => Real.exp_pos _
  have hF : ∀ t, HasDerivAt (F C T a) (-g t) t := by
    intro t
    have e : F C T a = fun u => ∫ s in u..T, g s := rfl
    rw [e]
    exact intervalIntegral.integral_hasDerivAt_left (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  have hFpos : ∀ t, t < T → 0 < F C T a t := by
    intro t ht
    exact intervalIntegral.intervalIntegral_pos_of_pos (hgc.intervalIntegrable _ _) hgpos ht
  constructor
  · intro t ht
    have hF0 := (hFpos t ht).ne'
    have h1 : HasDerivAt (fun s => Real.exp (C * A a s)) (Real.exp (C * A a t) * (C * a t)) t :=
      ((hA t).const_mul C).exp
    have h2 : HasDerivAt (fun s => C * F C T a s) (C * (-g t)) t := (hF t).const_mul C
    have h3 := h1.fun_div h2 (mul_ne_zero hC.ne' hF0)
    refine h3.congr_deriv ?_
    simp only [X, hg]
    have hC' := hC.ne'
    field_simp
    ring
  · have h1 : Tendsto (fun t => C * F C T a t) (𝓝[<] T) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (F C T a) (𝓝 T) (𝓝 (F C T a T)) := (hF T).continuousAt
        have e : F C T a T = 0 := intervalIntegral.integral_same
        rw [e] at this
        have := (this.const_mul C).mono_left (nhdsWithin_le_nhds (s := Set.Iio T))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hC (hFpos t ht)
    have h2 : Tendsto (fun t => (C * F C T a t)⁻¹) (𝓝[<] T) atTop := h1.inv_tendsto_nhdsGT_zero
    have h3 : Tendsto g (𝓝[<] T) (𝓝 (g T)) := (hgc.tendsto T).mono_left nhdsWithin_le_nhds
    have h4 := h3.pos_mul_atTop (hgpos T) h2
    refine h4.congr fun t => ?_
    simp only [X, hg, div_eq_mul_inv]
end OMAAux_S_mo_421001

theorem OMA.solution : type_of% @OMA.S_mo_421001.main := by exact @OMAAux_S_mo_421001.main_aux
