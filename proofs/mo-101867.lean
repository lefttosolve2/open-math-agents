import OMAStatements.S_mo_101867

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_101867.main := by
  intro X A _ μ _ L hInt hInt2 hNonneg hMin hConst a
  have hcs : ∀ b : A, (∫ x, L b x ∂μ) ^ 2 ≤ ∫ x, L b x ^ 2 ∂μ := fun b => by
    set m : ℝ := ∫ x, L b x ∂μ
    have h0 : 0 ≤ ∫ x, (L b x - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (L b x - m) ^ 2) = fun x => (L b x ^ 2 - (2 * m) * L b x) + m ^ 2 := by
      ext x; ring
    have hint_sub : Integrable (fun x => L b x ^ 2 - (2 * m) * L b x) μ :=
      (hInt2 b).sub ((hInt b).const_mul (2 * m))
    rw [hexp, integral_add hint_sub (integrable_const (m ^ 2)),
      integral_sub (hInt2 b) ((hInt b).const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at h0
    linarith
  have hsq_of_min : ∀ c : A, (∀ b, (∫ x, L c x ∂μ) ≤ ∫ x, L b x ∂μ) →
      (∫ x, L c x ^ 2 ∂μ) = (∫ x, L c x ∂μ) ^ 2 := fun c hc => by
    obtain ⟨k, hk⟩ := hConst c hc
    have h1 : (∫ x, L c x ∂μ) = k := by
      rw [integral_congr_ae hk, integral_const, probReal_univ, one_smul]
    have hk2 : (fun x => L c x ^ 2) =ᵐ[μ] fun _ => k ^ 2 := hk.mono fun x hx => by
      dsimp only at hx ⊢; rw [hx]
    have h2 : (∫ x, L c x ^ 2 ∂μ) = k ^ 2 := by
      rw [integral_congr_ae hk2, integral_const, probReal_univ, one_smul]
    rw [h1, h2]
  obtain ⟨a₀, ha₀⟩ := hMin
  set m₀ : ℝ := ∫ x, L a₀ x ∂μ
  have hm₀ : 0 ≤ m₀ := integral_nonneg_of_ae (hNonneg a₀)
  have ha₀_sq : (∫ x, L a₀ x ^ 2 ∂μ) = m₀ ^ 2 := hsq_of_min a₀ ha₀
  have hlb : ∀ b : A, m₀ ^ 2 ≤ ∫ x, L b x ^ 2 ∂μ := fun b => by
    have h1 : m₀ ^ 2 ≤ (∫ x, L b x ∂μ) ^ 2 := pow_le_pow_left₀ hm₀ (ha₀ b) 2
    exact h1.trans (hcs b)
  constructor
  · intro ha b
    have heq : (∫ x, L a x ∂μ) = m₀ := le_antisymm (ha a₀) (ha₀ a)
    rw [hsq_of_min a ha, heq]
    exact hlb b
  · intro ha2 b
    have h1 : (∫ x, L a x ∂μ) ^ 2 ≤ m₀ ^ 2 :=
      (hcs a).trans ((ha2 a₀).trans ha₀_sq.le)
    have ha_ge : m₀ ≤ ∫ x, L a x ∂μ := ha₀ a
    have ha_eq : (∫ x, L a x ∂μ) = m₀ := by nlinarith
    rw [ha_eq]
    exact ha₀ b
