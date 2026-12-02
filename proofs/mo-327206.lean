import OMAStatements.S_mo_327206
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_327206.main := by
  intro X _ μ _ S f hfS hS hf
  have hfL : MemLp (fun x => (f x : ℝ)) 2 μ := Lp.memLp f
  have hcL : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  have hhL : MemLp (fun x => 2 * f x - 1) 2 μ := (hfL.const_mul 2).sub hcL
  refine ⟨fun x => 2 * f x - 1, hhL.integrable (by norm_num), ?_⟩
  intro g hgS hgf
  have hgL : MemLp (fun x => (g x : ℝ)) 2 μ := Lp.memLp g
  have i1 : Integrable (fun x => g x * (2 * f x - 1)) μ :=
    MemLp.integrable_mul (p := 2) (q := 2) hgL hhL
  have i2 : Integrable (fun x => f x * (2 * f x - 1)) μ :=
    MemLp.integrable_mul (p := 2) (q := 2) hfL hhL
  have key : (fun x => f x * (2 * f x - 1) - g x * (2 * f x - 1)) =ᵐ[μ]
      fun x => |f x - g x| := by
    filter_upwards [hf, hS g hgS] with x hx hgx
    obtain ⟨h0, h1⟩ := hgx
    rcases hx with hx | hx
    · rw [hx, abs_of_nonpos (by linarith)]; ring
    · rw [hx, abs_of_nonneg (by linarith)]; ring
  have hdiff : ∫ x, f x * (2 * f x - 1) ∂μ - ∫ x, g x * (2 * f x - 1) ∂μ
      = ∫ x, |f x - g x| ∂μ := by
    rw [← integral_sub i2 i1]
    exact integral_congr_ae key
  have hnn : 0 ≤ ∫ x, |f x - g x| ∂μ := integral_nonneg (fun x => abs_nonneg _)
  have hne : ∫ x, |f x - g x| ∂μ ≠ 0 := by
    intro h0
    have hint : Integrable (fun x => |f x - g x|) μ := (i2.sub i1).congr key
    rw [integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) hint] at h0
    apply hgf
    apply Lp.ext
    filter_upwards [h0] with x hx
    have : f x - g x = 0 := abs_eq_zero.mp hx
    linarith
  have : 0 < ∫ x, |f x - g x| ∂μ := lt_of_le_of_ne hnn (Ne.symm hne)
  linarith
