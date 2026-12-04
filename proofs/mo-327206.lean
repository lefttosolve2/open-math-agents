import OMAStatements.S_mo_327206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_327206.main := by
  intro X _ μ _ S f _ hS hf01
  let h : X → ℝ := fun x => 2 * f x - 1
  have hf_int : MeasureTheory.Integrable f μ :=
    (MeasureTheory.Lp.memLp f).integrable one_le_two
  have hh_int : MeasureTheory.Integrable h μ :=
    (hf_int.const_mul 2).sub (MeasureTheory.integrable_const 1)
  refine ⟨h, hh_int, fun g hgS hgf => ?_⟩
  have hg_mem : MeasureTheory.MemLp g 2 μ := MeasureTheory.Lp.memLp g
  have hf_mem : MeasureTheory.MemLp f 2 μ := MeasureTheory.Lp.memLp f
  have hh_mem : MeasureTheory.MemLp h 2 μ :=
    (hf_mem.const_mul 2).sub (MeasureTheory.memLp_const 1)
  have hgh_int : MeasureTheory.Integrable (fun x => g x * h x) μ :=
    hg_mem.integrable_mul hh_mem
  have hfh_int : MeasureTheory.Integrable (fun x => f x * h x) μ :=
    hf_mem.integrable_mul hh_mem
  have hdiff_int : MeasureTheory.Integrable (fun x => (f x - g x) * h x) μ := by
    have : (fun x => (f x - g x) * h x) = fun x => f x * h x - g x * h x := by
      ext x; ring
    rw [this]
    exact hfh_int.sub hgh_int
  have hnn : ∀ᵐ x ∂μ, 0 ≤ (f x - g x) * h x := by
    filter_upwards [hf01, hS g hgS] with x hfx hgx
    rcases hfx with h0 | h1
    · simp only [h, h0]
      nlinarith [hgx.1, hgx.2]
    · simp only [h, h1]
      nlinarith [hgx.1, hgx.2]
  have hsub_pos : 0 < ∫ x, (f x - g x) * h x ∂μ := by
    have hge : 0 ≤ ∫ x, (f x - g x) * h x ∂μ := MeasureTheory.integral_nonneg_of_ae hnn
    refine lt_of_le_of_ne hge fun heq => hgf ?_
    have hae0 : (fun x => (f x - g x) * h x) =ᵐ[μ] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn hdiff_int).mp heq.symm
    apply MeasureTheory.Lp.ext
    filter_upwards [hae0, hf01, hS g hgS] with x hx hfx hgx
    simp only [Pi.zero_apply] at hx
    rcases hfx with h0 | h1
    · simp only [h, h0] at hx
      linarith
    · simp only [h, h1] at hx
      linarith
  have hlin : ∫ x, (f x - g x) * h x ∂μ = (∫ x, f x * h x ∂μ) - ∫ x, g x * h x ∂μ := by
    have : (fun x => (f x - g x) * h x) = fun x => f x * h x - g x * h x := by
      ext x; ring
    rw [this, MeasureTheory.integral_sub hfh_int hgh_int]
  linarith
