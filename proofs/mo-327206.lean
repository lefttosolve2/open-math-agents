import OMAStatements.S_mo_327206

open Filter MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_327206.main := by
  intro X _ μ _ S f hf hS hb
  let h (x : X) := 2 * f x - 1
  have hmeas : AEStronglyMeasurable h μ :=
    (Lp.aestronglyMeasurable f).const_mul 2 |>.sub aestronglyMeasurable_const
  have hbound : ∀ᵐ x ∂μ, ‖h x‖ ≤ 1 := by
    filter_upwards [hb] with x hx
    rcases hx with hx | hx <;> norm_num [h, hx]
  have hi : Integrable h μ := (MemLp.of_bound hmeas 1 hbound : MemLp h 1 μ).integrable le_rfl
  have hprod (g) (hg : g ∈ S) : Integrable (fun x => g x * h x) μ := by
    refine (MemLp.of_bound (p := 1) ((Lp.aestronglyMeasurable g).mul hmeas) 1 ?_).integrable le_rfl
    filter_upwards [hS g hg, hbound] with x hx hh
    change ‖g x * h x‖ ≤ 1
    rw [norm_mul, Real.norm_of_nonneg hx.1]
    exact mul_le_one₀ hx.2 (norm_nonneg _) hh
  refine ⟨h, hi, fun g hg hne => ?_⟩
  let D (x : X) := f x * h x - g x * h x
  have hD : Integrable D μ := (hprod f hf).sub (hprod g hg)
  have hnon : 0 ≤ᵐ[μ] D := by
    filter_upwards [hb, hS g hg] with x hx hgx
    change 0 ≤ D x
    rcases hx with hx | hx <;> simp [D, h, hx] <;> linarith [hgx.1, hgx.2]
  have hzero : ¬ (∀ᵐ x ∂μ, D x = 0) := by
    intro hh
    apply hne
    apply Lp.ext
    filter_upwards [hh, hb] with x hx hf'
    rcases hf' with hf' | hf' <;> simp [D, h, hf'] at hx ⊢ <;> linarith
  have hp : 0 < ∫ x, D x ∂μ := lt_of_le_of_ne (integral_nonneg_of_ae hnon) (by
    intro hz
    exact hzero ((integral_eq_zero_iff_of_nonneg_ae hnon hD).mp hz.symm))
  rw [show (∫ x, D x ∂μ) = (∫ x, f x * h x ∂μ) - ∫ x, g x * h x ∂μ from
    integral_sub (hprod f hf) (hprod g hg)] at hp
  linarith
