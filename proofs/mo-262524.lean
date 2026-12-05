import OMAStatements.S_mo_262524

-- Problem: mo-262524
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.incl_apply (x : lp (fun _ : ℕ => ℂ) 1) :
    OMA.S_mo_262524.inclusion x = ⟨x.1, lp.monotone (by norm_num) x.2⟩ := rfl

theorem OMA.incl_inj : Function.Injective OMA.S_mo_262524.inclusion := by
  intro x y h
  rw [OMA.incl_apply, OMA.incl_apply] at h
  exact Subtype.ext (Subtype.mk.inj h)

theorem OMA.dir1 (T₁ : lp (fun _ : ℕ => ℂ) 1 →L[ℂ] lp (fun _ : ℕ => ℂ) 1) (T₂ : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
    (hcomm : ∀ x, T₂ (OMA.S_mo_262524.inclusion x) = OMA.S_mo_262524.inclusion (T₁ x))
    (hrange : ∀ y, ∃ x, OMA.S_mo_262524.inclusion x = T₂ y) (z : ℂ) (hz : z ≠ 0) :
    Function.Bijective (fun y : lp (fun _ : ℕ => ℂ) 2 => z • y - T₂ y) → Function.Bijective (fun x : lp (fun _ : ℕ => ℂ) 1 => z • x - T₁ x) := by
  have hι := OMA.incl_inj
  have hc : ∀ x : lp (fun _ : ℕ => ℂ) 1, z • OMA.S_mo_262524.inclusion x - T₂ (OMA.S_mo_262524.inclusion x) = OMA.S_mo_262524.inclusion (z • x - T₁ x) := by
    intro x
    rw [hcomm, map_sub, map_smul]
  rintro ⟨hi, hs⟩
  constructor
  · intro x x' h
    apply hι
    apply hi
    show z • OMA.S_mo_262524.inclusion x - T₂ (OMA.S_mo_262524.inclusion x) = z • OMA.S_mo_262524.inclusion x' - T₂ (OMA.S_mo_262524.inclusion x')
    rw [hc, hc]
    exact congrArg _ h
  · intro x
    obtain ⟨u, hu⟩ := hs (OMA.S_mo_262524.inclusion x)
    have hu1 : z • u - T₂ u = OMA.S_mo_262524.inclusion x := hu
    obtain ⟨w, hw⟩ := hrange u
    have hu' : u = OMA.S_mo_262524.inclusion (z⁻¹ • (x + w)) := by
      rw [map_smul, map_add, hw, ← hu1, sub_add_cancel, smul_smul, inv_mul_cancel₀ hz, one_smul]
    refine ⟨z⁻¹ • (x + w), hι ?_⟩
    show OMA.S_mo_262524.inclusion (z • (z⁻¹ • (x + w)) - T₁ (z⁻¹ • (x + w))) = OMA.S_mo_262524.inclusion x
    rw [← hc, ← hu']
    exact hu1

theorem OMA.dir2 (T₁ : lp (fun _ : ℕ => ℂ) 1 →L[ℂ] lp (fun _ : ℕ => ℂ) 1) (T₂ : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
    (hcomm : ∀ x, T₂ (OMA.S_mo_262524.inclusion x) = OMA.S_mo_262524.inclusion (T₁ x))
    (hrange : ∀ y, ∃ x, OMA.S_mo_262524.inclusion x = T₂ y) (z : ℂ) (hz : z ≠ 0) :
    Function.Bijective (fun x : lp (fun _ : ℕ => ℂ) 1 => z • x - T₁ x) → Function.Bijective (fun y : lp (fun _ : ℕ => ℂ) 2 => z • y - T₂ y) := by
  have hι := OMA.incl_inj
  have hc : ∀ x : lp (fun _ : ℕ => ℂ) 1, z • OMA.S_mo_262524.inclusion x - T₂ (OMA.S_mo_262524.inclusion x) = OMA.S_mo_262524.inclusion (z • x - T₁ x) := by
    intro x
    rw [hcomm, map_sub, map_smul]
  rintro ⟨hi, hs⟩
  constructor
  · intro y y' h
    have h' : z • y - T₂ y = z • y' - T₂ y' := h
    have hd : z • (y - y') - T₂ (y - y') = 0 := by
      rw [smul_sub, map_sub, sub_sub_sub_comm, h', sub_self]
    obtain ⟨w, hw⟩ := hrange (y - y')
    have hd2 : z • (y - y') = T₂ (y - y') := sub_eq_zero.mp hd
    have hd' : y - y' = OMA.S_mo_262524.inclusion (z⁻¹ • w) := by
      rw [map_smul, hw, ← hd2, smul_smul, inv_mul_cancel₀ hz, one_smul]
    have h0 : z • (z⁻¹ • w) - T₁ (z⁻¹ • w) = z • (0 : lp (fun _ : ℕ => ℂ) 1) - T₁ 0 := by
      apply hι
      rw [← hc, ← hd', hd]
      simp
    have h1 : z⁻¹ • w = 0 := hi h0
    rw [h1, map_zero] at hd'
    exact sub_eq_zero.mp hd'
  · intro y
    obtain ⟨w, hw⟩ := hrange y
    obtain ⟨x₁, hx₁⟩ := hs w
    have hx1 : z • x₁ - T₁ x₁ = w := hx₁
    refine ⟨z⁻¹ • (y + OMA.S_mo_262524.inclusion x₁), ?_⟩
    show z • (z⁻¹ • (y + OMA.S_mo_262524.inclusion x₁)) - T₂ (z⁻¹ • (y + OMA.S_mo_262524.inclusion x₁)) = y
    rw [smul_smul, mul_inv_cancel₀ hz, one_smul, map_smul, map_add, hcomm, ← hw, ← hx1, map_sub, map_smul,
      sub_add_cancel, smul_smul, inv_mul_cancel₀ hz, one_smul, add_sub_cancel_right]

theorem OMA.solution : type_of% @OMA.S_mo_262524.main := by
  intro T₁ T₂ hcomm hrange z hz
  have e1 : ⇑(algebraMap ℂ (lp (fun _ : ℕ => ℂ) 1 →L[ℂ] lp (fun _ : ℕ => ℂ) 1) z - T₁) = fun x => z • x - T₁ x := by
    funext x
    simp [Algebra.algebraMap_eq_smul_one]
  have e2 : ⇑(algebraMap ℂ (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) z - T₂) = fun y => z • y - T₂ y := by
    funext y
    simp [Algebra.algebraMap_eq_smul_one]
  rw [spectrum.mem_iff, spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.isUnit_iff_bijective, e1, e2]
  exact not_congr ⟨OMA.dir1 T₁ T₂ hcomm hrange z hz, OMA.dir2 T₁ T₂ hcomm hrange z hz⟩
