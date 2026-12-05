import OMAStatements.S_mo_101867
open OMA.S_mo_101867
open MeasureTheory
namespace OMAAux_S_mo_101867

theorem main_aux :
    ∀ {X A : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (L : A → X → ℝ),
      (∀ a, Integrable (L a) μ) →
      (∀ a, Integrable (fun x => L a x ^ 2) μ) →
      (∀ a, ∀ᵐ x ∂μ, 0 ≤ L a x) →
      (∃ a, ∀ b, (∫ x, L a x ∂μ) ≤ ∫ x, L b x ∂μ) →
      (∀ a, (∀ b, (∫ x, L a x ∂μ) ≤ ∫ x, L b x ∂μ) →
        ∃ c, L a =ᵐ[μ] fun _ => c) →
      ∀ a, (∀ b, (∫ x, L a x ∂μ) ≤ ∫ x, L b x ∂μ) ↔
        (∀ b, (∫ x, L a x ^ 2 ∂μ) ≤ ∫ x, L b x ^ 2 ∂μ)  := by
  intro X A _ μ _ L hI hI2 hpos ⟨a0, h0⟩ hconst a
  have jensen : ∀ b, (∫ x, L b x ∂μ) ^ 2 ≤ ∫ x, L b x ^ 2 ∂μ := by
    intro b
    obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, L b x ∂μ := ⟨_, rfl⟩
    have h1 : 0 ≤ ∫ x, (L b x ^ 2 - 2 * m * L b x + m ^ 2) ∂μ :=
      integral_nonneg (fun x => by show (0:ℝ) ≤ L b x ^ 2 - 2 * m * L b x + m ^ 2; nlinarith [sq_nonneg (L b x - m)])
    have h2 : Integrable (fun x => L b x ^ 2 - 2 * m * L b x) μ := (hI2 b).sub ((hI b).const_mul _)
    rw [integral_add h2 (integrable_const _), integral_sub (hI2 b) ((hI b).const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, ← hm] at h1
    rw [← hm]
    nlinarith
  have hnn : ∀ b, 0 ≤ ∫ x, L b x ∂μ := fun b => integral_nonneg_of_ae (hpos b)
  have hmin2 : ∀ b, (∀ c, (∫ x, L b x ∂μ) ≤ ∫ x, L c x ∂μ) →
      ∫ x, L b x ^ 2 ∂μ = (∫ x, L b x ∂μ) ^ 2 := by
    intro b hb
    obtain ⟨c, hc⟩ := hconst b hb
    have h1 : ∫ x, L b x ∂μ = c := by
      rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
    have h2 : ∫ x, L b x ^ 2 ∂μ = c ^ 2 := by
      have : (fun x => L b x ^ 2) =ᵐ[μ] fun _ => c ^ 2 := by
        filter_upwards [hc] with x hx
        rw [hx]
      rw [integral_congr_ae this, integral_const, probReal_univ, one_smul]
    rw [h1, h2]
  have hlow : ∀ b, (∫ x, L a0 x ^ 2 ∂μ) ≤ ∫ x, L b x ^ 2 ∂μ := by
    intro b
    rw [hmin2 a0 h0]
    exact (pow_le_pow_left₀ (hnn a0) (h0 b) 2).trans (jensen b)
  constructor
  · intro ha b
    have e : ∫ x, L a x ∂μ = ∫ x, L a0 x ∂μ := le_antisymm (ha a0) (h0 a)
    rw [hmin2 a ha, e, ← hmin2 a0 h0]
    exact hlow b
  · intro h b
    have h1 : (∫ x, L a x ∂μ) ^ 2 ≤ (∫ x, L a0 x ∂μ) ^ 2 :=
      (jensen a).trans ((h a0).trans_eq (hmin2 a0 h0))
    have h2 : ∫ x, L a x ∂μ ≤ ∫ x, L a0 x ∂μ :=
      le_of_pow_le_pow_left₀ two_ne_zero (hnn a0) h1
    exact h2.trans (h0 b)
end OMAAux_S_mo_101867

theorem OMA.solution : type_of% @OMA.S_mo_101867.main := by exact @OMAAux_S_mo_101867.main_aux
