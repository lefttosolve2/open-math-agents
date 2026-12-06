import OMAStatements.S_mo_101867

namespace OMA.S_mo_101867

open MeasureTheory

private lemma sq_integral_le_integral_sq {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (g : X → ℝ) (hg1 : Integrable g μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  set m : ℝ := ∫ x, g x ∂μ
  have h0 : 0 ≤ ∫ x, (g x - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hfun : (fun x => (g x - m) ^ 2) = fun x => g x ^ 2 - 2 * m * g x + m ^ 2 := by
    ext x
    ring
  have hint_lin : Integrable (fun x => g x ^ 2 - 2 * m * g x) μ :=
    hg2.sub (hg1.const_mul (2 * m))
  have hint_const : Integrable (fun _ : X => m ^ 2) μ := integrable_const _
  rw [hfun, integral_add hint_lin hint_const, integral_sub hg2 (hg1.const_mul (2 * m)),
    integral_const_mul, integral_const] at h0
  simp only [smul_eq_mul, probReal_univ, one_mul] at h0
  have hm : (∫ a, g a ∂μ) = m := rfl
  rw [hm] at h0
  linarith

private lemma integral_sq_of_ae_const {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (g : X → ℝ) {c : ℝ} (hc : g =ᵐ[μ] fun _ => c) :
    ∫ x, g x ^ 2 ∂μ = (∫ x, g x ∂μ) ^ 2 := by
  have h1 : ∫ x, g x ∂μ = ∫ _ : X, c ∂μ := integral_congr_ae hc
  have h2 : ∫ x, g x ^ 2 ∂μ = ∫ _ : X, c ^ 2 ∂μ :=
    integral_congr_ae (hc.mono fun x hx => by simp [hx])
  rw [h1, h2, integral_const, integral_const]
  simp

private lemma sol :
    ∀ {X A : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (L : A → X → ℝ),
      (∀ a, Integrable (L a) μ) →
      (∀ a, Integrable (fun x => L a x ^ 2) μ) →
      (∀ a, ∀ᵐ x ∂μ, 0 ≤ L a x) →
      (∃ a, ∀ b, (∫ x, L a x ∂μ) ≤ ∫ x, L b x ∂μ) →
      (∀ a, (∀ b, (∫ x, L a x ∂μ) ≤ ∫ x, L b x ∂μ) →
        ∃ c, L a =ᵐ[μ] fun _ => c) →
      ∀ a, (∀ b, (∫ x, L a x ∂μ) ≤ ∫ x, L b x ∂μ) ↔
        (∀ b, (∫ x, L a x ^ 2 ∂μ) ≤ ∫ x, L b x ^ 2 ∂μ) := by
  intro X A _ μ _ L h1 h2 hnn hatt hconst a
  constructor
  · intro ha b
    rcases hconst a ha with ⟨c, hc⟩
    have ha_eq : ∫ x, L a x ^ 2 ∂μ = (∫ x, L a x ∂μ) ^ 2 :=
      integral_sq_of_ae_const μ (L a) hc
    have hb_le : (∫ x, L b x ∂μ) ^ 2 ≤ ∫ x, L b x ^ 2 ∂μ :=
      sq_integral_le_integral_sq μ (L b) (h1 b) (h2 b)
    have ha_nn : 0 ≤ ∫ x, L a x ∂μ := integral_nonneg_of_ae (hnn a)
    have hab : ∫ x, L a x ∂μ ≤ ∫ x, L b x ∂μ := ha b
    nlinarith
  · intro ha b
    rcases hatt with ⟨a₀, ha₀⟩
    rcases hconst a₀ ha₀ with ⟨c₀, hc₀⟩
    have ha₀_eq : ∫ x, L a₀ x ^ 2 ∂μ = (∫ x, L a₀ x ∂μ) ^ 2 :=
      integral_sq_of_ae_const μ (L a₀) hc₀
    have ha_le : (∫ x, L a x ∂μ) ^ 2 ≤ ∫ x, L a x ^ 2 ∂μ :=
      sq_integral_le_integral_sq μ (L a) (h1 a) (h2 a)
    have hsq_le : (∫ x, L a x ∂μ) ^ 2 ≤ (∫ x, L a₀ x ∂μ) ^ 2 :=
      le_trans ha_le ((ha a₀).trans_eq ha₀_eq)
    have ha_nn : 0 ≤ ∫ x, L a x ∂μ := integral_nonneg_of_ae (hnn a)
    have ha₀_nn : 0 ≤ ∫ x, L a₀ x ∂μ := integral_nonneg_of_ae (hnn a₀)
    have ha_le_a₀ : ∫ x, L a x ∂μ ≤ ∫ x, L a₀ x ∂μ := by nlinarith
    exact le_trans ha_le_a₀ (ha₀ b)

end OMA.S_mo_101867

theorem OMA.solution : type_of% @OMA.S_mo_101867.main := OMA.S_mo_101867.sol
