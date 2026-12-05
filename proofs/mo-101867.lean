import OMAStatements.S_mo_101867

namespace OMA.P_mo_101867

open OMA.S_mo_101867 MeasureTheory

theorem solution : type_of% @OMA.S_mo_101867.main := by
  intro X A _ μ _ L hInt hInt2 hNonneg hex hConst a
  have hCS : ∀ b, (∫ x, L b x ∂μ) ^ 2 ≤ ∫ x, L b x ^ 2 ∂μ := by
    intro b
    set m := ∫ x, L b x ∂μ
    have hnonneg : 0 ≤ ∫ x, (L b x - m) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg _
    have hexpand : (fun x => (L b x - m) ^ 2) =
        fun x => L b x ^ 2 - (2 * m) * L b x + m ^ 2 := by
      ext x; ring
    rw [hexpand] at hnonneg
    have h1 : Integrable (fun x => L b x ^ 2 - (2 * m) * L b x) μ :=
      (hInt2 b).sub ((hInt b).const_mul _)
    rw [integral_add h1 (integrable_const _), integral_sub (hInt2 b) ((hInt b).const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hnonneg
    nlinarith
  have hInt_nonneg : ∀ b, 0 ≤ ∫ x, L b x ∂μ := fun b =>
    integral_nonneg_of_ae (hNonneg b)
  have hEq_of_min : ∀ b, (∀ d, (∫ x, L b x ∂μ) ≤ ∫ x, L d x ∂μ) →
      (∫ x, L b x ^ 2 ∂μ) = (∫ x, L b x ∂μ) ^ 2 := by
    intro b hb
    obtain ⟨c, hc⟩ := hConst b hb
    have h1 : (∫ x, L b x ∂μ) = c := by
      rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
    have h2 : (∫ x, L b x ^ 2 ∂μ) = c ^ 2 := by
      have hc2 : (fun x => L b x ^ 2) =ᵐ[μ] fun _ => c ^ 2 :=
        hc.mono fun x hx => by simp [hx]
      rw [integral_congr_ae hc2, integral_const, probReal_univ, one_smul]
    rw [h1, h2]
  constructor
  · intro ha b
    rw [hEq_of_min a ha]
    have hle : (∫ x, L a x ∂μ) ^ 2 ≤ (∫ x, L b x ∂μ) ^ 2 := by
      nlinarith [ha b, hInt_nonneg a, hInt_nonneg b]
    exact hle.trans (hCS b)
  · intro ha b
    obtain ⟨a₀, ha₀⟩ := hex
    have hle2 : (∫ x, L a x ∂μ) ^ 2 ≤ (∫ x, L a₀ x ∂μ) ^ 2 := by
      calc (∫ x, L a x ∂μ) ^ 2 ≤ ∫ x, L a x ^ 2 ∂μ := hCS a
        _ ≤ ∫ x, L a₀ x ^ 2 ∂μ := ha a₀
        _ = (∫ x, L a₀ x ∂μ) ^ 2 := hEq_of_min a₀ ha₀
    have hle1 : (∫ x, L a x ∂μ) ≤ ∫ x, L a₀ x ∂μ := by
      nlinarith [hInt_nonneg a, hInt_nonneg a₀]
    exact hle1.trans (ha₀ b)

end OMA.P_mo_101867

theorem OMA.solution : type_of% @OMA.S_mo_101867.main :=
  OMA.P_mo_101867.solution
