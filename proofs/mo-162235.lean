import OMAStatements.S_mo_162235

open MeasureTheory

 theorem OMA.solution : type_of% @OMA.S_mo_162235.main := by
  intro α _ μ _ f g K hf hg hK hsym
  have hprod : Measurable (fun z : α × α => f z.1 * (K z * g z.2)) :=
    (hf.comp measurable_fst).mul (hK.mul (hg.comp measurable_snd))
  calc
    _ = ∫⁻ x, ∫⁻ y, f x * (K (x,y) * g y) ∂μ ∂μ := by
      apply lintegral_congr
      intro x
      have hm : Measurable (fun y => K (x,y) * g y) := by fun_prop
      exact (lintegral_const_mul (f x) hm).symm
    _ = ∫⁻ y, ∫⁻ x, f x * (K (x,y) * g y) ∂μ ∂μ :=
      lintegral_lintegral_swap hprod.aemeasurable
    _ = ∫⁻ y, g y * (∫⁻ x, K (y,x) * f x ∂μ) ∂μ := by
      apply lintegral_congr
      intro y
      have hm : Measurable (fun x => K (y,x) * f x) := by fun_prop
      rw [← lintegral_const_mul (g y) hm]
      apply lintegral_congr
      intro x
      rw [hsym x y]
      ac_rfl