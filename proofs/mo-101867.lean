import OMAStatements.S_mo_101867
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_101867.main := by
  intro X A _ μ _ L hint hsq hnn hmin hconst a
  have hjensen : ∀ b, (∫ x, L b x ∂μ) ^ 2 ≤ ∫ x, L b x ^ 2 ∂μ := by
    intro b
    have h0 : 0 ≤ ∫ x, (L b x - ∫ y, L b y ∂μ) ^ 2 ∂μ :=
      MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
    have e : ∫ x, (L b x - ∫ y, L b y ∂μ) ^ 2 ∂μ
        = (∫ x, L b x ^ 2 ∂μ) - (∫ x, L b x ∂μ) ^ 2 := by
      have e1 : ∀ x, (L b x - ∫ y, L b y ∂μ) ^ 2
          = L b x ^ 2 - 2 * (∫ y, L b y ∂μ) * L b x + (∫ y, L b y ∂μ) ^ 2 := fun x => by ring
      have i1 : MeasureTheory.Integrable (fun x => 2 * (∫ y, L b y ∂μ) * L b x) μ :=
        (hint b).const_mul _
      have i2 : MeasureTheory.Integrable
          (fun x => L b x ^ 2 - 2 * (∫ y, L b y ∂μ) * L b x) μ := (hsq b).sub i1
      have hc1 : ∫ _x : X, ((∫ y, L b y ∂μ) ^ 2) ∂μ = (∫ y, L b y ∂μ) ^ 2 := by simp
      have s1 : ∫ x, (L b x - ∫ y, L b y ∂μ) ^ 2 ∂μ
          = ∫ x, (L b x ^ 2 - 2 * (∫ y, L b y ∂μ) * L b x) + (∫ y, L b y ∂μ) ^ 2 ∂μ :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall e1)
      rw [s1, MeasureTheory.integral_add i2 (MeasureTheory.integrable_const _),
        MeasureTheory.integral_sub (hsq b) i1, MeasureTheory.integral_const_mul, hc1]
      ring
    rw [e] at h0
    linarith
  have hnn' : ∀ b, 0 ≤ ∫ x, L b x ∂μ := fun b => MeasureTheory.integral_nonneg_of_ae (hnn b)
  have hval : ∀ (b : A) (c : ℝ), L b =ᵐ[μ] (fun _ => c) →
      (∫ x, L b x ∂μ) = c ∧ (∫ x, L b x ^ 2 ∂μ) = c ^ 2 := by
    intro b c hc
    constructor
    · rw [MeasureTheory.integral_congr_ae hc]
      simp
    · have h2 : (fun x => L b x ^ 2) =ᵐ[μ] fun _ => c ^ 2 :=
        hc.mono (fun x hx => by
          show L b x ^ 2 = c ^ 2
          rw [hx])
      rw [MeasureTheory.integral_congr_ae h2]
      simp
  obtain ⟨a0, ha0⟩ := hmin
  obtain ⟨c, hc⟩ := hconst a0 ha0
  obtain ⟨hm, hm2⟩ := hval a0 c hc
  have hc0 : 0 ≤ c := hm ▸ hnn' a0
  constructor
  · intro ha b
    obtain ⟨c', hc'⟩ := hconst a ha
    obtain ⟨h1, h2⟩ := hval a c' hc'
    have h3 : (∫ x, L a x ∂μ) ≤ ∫ x, L b x ∂μ := ha b
    have h4 := hjensen b
    have h5 := hnn' a
    rw [h2, ← h1]
    exact (pow_le_pow_left₀ h5 h3 2).trans h4
  · intro ha b
    have h1 : ∫ x, L a x ^ 2 ∂μ ≤ c ^ 2 := hm2 ▸ ha a0
    have h2 := hjensen a
    have h3 : (∫ x, L a x ∂μ) ^ 2 ≤ c ^ 2 := h2.trans h1
    have h4 : ∫ x, L a x ∂μ ≤ c := (abs_le_of_sq_le_sq' h3 hc0).2
    have h5 : c ≤ ∫ x, L b x ∂μ := hm ▸ ha0 b
    linarith
