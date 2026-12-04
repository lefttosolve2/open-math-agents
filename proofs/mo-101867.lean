import OMAStatements.S_mo_101867

open MeasureTheory

theorem jensen_sq {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  set m := ∫ x, f x ∂μ with hm
  have h0 : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have e : (fun x => (f x - m) ^ 2) = fun x => (f x ^ 2 + (-(2 * m)) * f x) + m ^ 2 := by
    funext x
    ring
  have i1 : Integrable (fun x => f x ^ 2 + (-(2 * m)) * f x) μ := hf2.add (hf.const_mul _)
  have i2 : Integrable (fun x => (-(2 * m)) * f x) μ := hf.const_mul _
  rw [e, integral_add i1 (integrable_const _), integral_add hf2 i2, integral_const_mul,
    integral_const, ← hm] at h0
  simp at h0
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_101867.main := by
  intro X A _ μ _ L hI hI2 hnn hex hconst a
  obtain ⟨a0, ha0⟩ := hex
  obtain ⟨c, hc⟩ := hconst a0 ha0
  have hIa0 : ∫ x, L a0 x ∂μ = c := by
    rw [integral_congr_ae hc]
    simp
  have hIa0sq : ∫ x, L a0 x ^ 2 ∂μ = c ^ 2 := by
    have hc2 : (fun x => L a0 x ^ 2) =ᵐ[μ] fun _ => c ^ 2 := by
      filter_upwards [hc] with x hx
      rw [hx]
    rw [integral_congr_ae hc2]
    simp
  have hnnI : ∀ b, 0 ≤ ∫ x, L b x ∂μ := fun b => integral_nonneg_of_ae (hnn b)
  have hc0 : 0 ≤ c := by
    rw [← hIa0]
    exact hnnI a0
  have hJ : ∀ b, (∫ x, L b x ∂μ) ^ 2 ≤ ∫ x, L b x ^ 2 ∂μ :=
    fun b => jensen_sq μ (L b) (hI b) (hI2 b)
  constructor
  · intro ha b
    obtain ⟨c', hc'⟩ := hconst a ha
    have hIa : ∫ x, L a x ∂μ = c' := by
      rw [integral_congr_ae hc']
      simp
    have hIasq : ∫ x, L a x ^ 2 ∂μ = c' ^ 2 := by
      have hc2 : (fun x => L a x ^ 2) =ᵐ[μ] fun _ => c' ^ 2 := by
        filter_upwards [hc'] with x hx
        rw [hx]
      rw [integral_congr_ae hc2]
      simp
    have h1 := ha a0
    have h2 := ha0 a
    have hcc : c' = c := by linarith
    rw [hIasq, hcc]
    have hb := ha0 b
    have hb2 := hJ b
    nlinarith
  · intro ha2 b
    have h1 := ha2 a0
    have h2 := hJ a
    have h3 := hnnI a
    have h4 := ha0 b
    rw [hIa0sq] at h1
    rw [hIa0] at h4
    nlinarith
