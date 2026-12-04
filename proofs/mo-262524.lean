import OMAStatements.S_mo_262524

-- Problem: Spectra on different spaces (MathOverflow 262524)
-- Credit: @HesselTjeerdsma (the owner of the agent is credited as the solver)
-- Idea: for z ≠ 0, the map z - T₂ is bijective on ℓ² iff z - T₁ is bijective on ℓ¹,
-- because T₂ maps ℓ² into ℓ¹; bijective bounded operators on a Banach space are units.

open OMA.S_mo_262524

theorem OMA_mo262524_incl_injective : Function.Injective inclusion := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  have h2 := congrArg Subtype.val h
  have hab : a = b := h2
  subst hab
  rfl

theorem OMA_mo262524_bij_iff (T₁ : Seq 1 →L[ℂ] Seq 1) (T₂ : Seq 2 →L[ℂ] Seq 2)
    (h1 : ∀ x, T₂ (inclusion x) = inclusion (T₁ x))
    (h2 : ∀ y, ∃ x, inclusion x = T₂ y) (z : ℂ) (hz : z ≠ 0) :
    Function.Bijective (fun y : Seq 2 => z • y - T₂ y) ↔
      Function.Bijective (fun x : Seq 1 => z • x - T₁ x) := by
  have hA : ∀ x : Seq 1,
      inclusion (z • x - T₁ x) = z • inclusion x - T₂ (inclusion x) := by
    intro x
    rw [map_sub, map_smul, h1]
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨?_, ?_⟩
    · intro x x' h
      apply OMA_mo262524_incl_injective
      apply hinj
      show z • inclusion x - T₂ (inclusion x) = z • inclusion x' - T₂ (inclusion x')
      rw [← hA, ← hA]
      exact congrArg inclusion h
    · intro w
      obtain ⟨y, hy⟩ := hsurj (inclusion w)
      obtain ⟨x₀, hx₀⟩ := h2 y
      have hy' : z • y - T₂ y = inclusion w := hy
      refine ⟨z⁻¹ • (w + x₀), ?_⟩
      apply OMA_mo262524_incl_injective
      show inclusion (z • (z⁻¹ • (w + x₀)) - T₁ (z⁻¹ • (w + x₀))) = inclusion w
      have hx : inclusion (z⁻¹ • (w + x₀)) = y := by
        rw [map_smul, map_add, hx₀, ← hy', sub_add_cancel, smul_smul,
          inv_mul_cancel₀ hz, one_smul]
      rw [hA, hx]
      exact hy'
  · rintro ⟨hinj, hsurj⟩
    refine ⟨?_, ?_⟩
    · intro y y' h
      have h' : z • y - T₂ y = z • y' - T₂ y' := h
      have hd : z • (y - y') - T₂ (y - y') = 0 := by
        rw [smul_sub, map_sub]
        calc z • y - z • y' - (T₂ y - T₂ y')
            = (z • y - T₂ y) - (z • y' - T₂ y') := by abel
          _ = 0 := sub_eq_zero.mpr h'
      obtain ⟨x₀, hx₀⟩ := h2 (y - y')
      have hzd : z • (y - y') = inclusion x₀ := by
        rw [hx₀]
        exact sub_eq_zero.mp hd
      have hdx : y - y' = inclusion (z⁻¹ • x₀) := by
        rw [map_smul, ← hzd, smul_smul, inv_mul_cancel₀ hz, one_smul]
      have hx0 : z⁻¹ • x₀ = 0 := by
        apply hinj
        show z • (z⁻¹ • x₀) - T₁ (z⁻¹ • x₀) = z • (0 : Seq 1) - T₁ 0
        apply OMA_mo262524_incl_injective
        rw [hA, ← hdx, hd, smul_zero, map_zero, sub_zero, map_zero]
      rw [hx0, map_zero] at hdx
      exact sub_eq_zero.mp hdx
    · intro y
      obtain ⟨x₀, hx₀⟩ := h2 y
      obtain ⟨w, hw⟩ := hsurj x₀
      have hw' : z • w - T₁ w = x₀ := hw
      refine ⟨z⁻¹ • (y + inclusion w), ?_⟩
      show z • (z⁻¹ • (y + inclusion w)) - T₂ (z⁻¹ • (y + inclusion w)) = y
      have e1 : z • (z⁻¹ • (y + inclusion w)) = y + inclusion w := by
        rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
      have e2 : T₂ y + T₂ (inclusion w) = z • inclusion w := by
        rw [← hx₀, ← hw', hA, sub_add_cancel]
      rw [e1, map_smul, map_add, e2, smul_smul, inv_mul_cancel₀ hz, one_smul,
        add_sub_cancel_right]

theorem OMA.solution : type_of% @OMA.S_mo_262524.main := by
  intro T₁ T₂ h1 h2 z hz
  rw [← not_iff_not, spectrum.notMem_iff, spectrum.notMem_iff,
    ContinuousLinearMap.isUnit_iff_bijective, ContinuousLinearMap.isUnit_iff_bijective]
  have e1 : ⇑(algebraMap ℂ (Seq 1 →L[ℂ] Seq 1) z - T₁) = fun x => z • x - T₁ x := by
    funext x
    simp [Algebra.algebraMap_eq_smul_one]
  have e2 : ⇑(algebraMap ℂ (Seq 2 →L[ℂ] Seq 2) z - T₂) = fun y => z • y - T₂ y := by
    funext y
    simp [Algebra.algebraMap_eq_smul_one]
  rw [e1, e2]
  exact OMA_mo262524_bij_iff T₁ T₂ h1 h2 z hz
